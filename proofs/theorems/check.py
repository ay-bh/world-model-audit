"""Compile the Lean proofs and compare each numbered result with its statement."""

import argparse, concurrent.futures as cf, json, os, pathlib, re, subprocess, sys, time

HERE = pathlib.Path(__file__).resolve().parent
MAIN = [f'Full.theorem{i}' for i in range(1, 8)]
APPENDIX = [f'Full.{n}' for n in 'proposition1 proposition2 theorem8 theorem9 theorem10 theorem11 proposition3 corollary1 '
            'proposition4 proposition5 lemma1 theorem12 theorem13 lemma2 theorem14 lemma3 lemma4 lemma5 lemma6 corollary2'.split()]

# Each entry pairs a statement file with its proof module, numbered results and extra checks.
SETS = [('Statements', 'Full.Example', MAIN, ['Full.design_exists']),
        ('AppendixStatements', 'Full.Appendix.All', APPENDIX, ['Full.base_exists'])]
AXIOMS = '[propext, Classical.choice, Quot.sound]'

# The Lean comparator expects these constants in both exports.
BUILTIN = ('Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd '
           'Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat '
           'List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam').split()
STYLE = ['unusedSectionVars', 'unusedVariables', 'unusedTactic', 'unnecessarySeqFocus', 'unusedSimpArgs', 'unnecessarySimpa',
         'style.haveILetI']
ap = argparse.ArgumentParser(); ap.add_argument('--jobs', type=int, default=4); jobs = ap.parse_args().jobs
root = pathlib.Path(os.environ.get('MATHLIB_ROOT', HERE.parent / 'vendor')).resolve()
out = pathlib.Path(os.environ.get('CHECK_DIR', HERE / '.check')).resolve()

def stop(text): print('FAILED:', text); sys.exit(1)
def sh(args, **kw): return subprocess.run([str(a) for a in args], stdin=subprocess.DEVNULL, capture_output=True, text=True, cwd=HERE, **kw)

version = sh(['lean', '--version']).stdout.strip(); print(version)
if 'version 4.37.1,' not in version: stop('the pinned toolchain is Lean 4.37.1')
bin_ = pathlib.Path(sh(['lean', '--print-prefix']).stdout.strip()) / 'bin'
lib = root / '.lake/build/lib/lean'
if not (lib / 'Mathlib/Topology/Sion.olean').is_file(): stop('set MATHLIB_ROOT to a prepared mathlib v4.37.1 checkout')
packages = pathlib.Path(os.environ.get('MATHLIB_PACKAGES', root / '.lake/packages'))
paths = [out, lib] + sorted(p for p in packages.glob('*/.lake/build/lib/lean') if p.is_dir())
env = dict(os.environ, LEAN_PATH=':'.join(map(str, paths)), LEAN_NUM_THREADS='2')

src = {'.'.join(p.relative_to(HERE).with_suffix('').parts): p for p in sorted((HERE / 'Full').rglob('*.lean'))}
text = {m: p.read_text() for m, p in src.items()}
for m, t in text.items():
    bad = re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|opaque)\b', t)
    if bad: stop(f'{m} contains {bad.group(0)}')
lines = {k: sum(t.count(chr(10)) for m, t in text.items() if m.startswith('Full.Appendix.') == k) for k in (False, True)}
print(f'sources: {len(src)} files, {lines[False]} lines for Theorems 1 to 7 and {lines[True]} for the appendices, no unproved steps')
if (out / 'Full').exists() and any((out / 'Full').iterdir()): stop(f'{out} is not empty. Remove it for a clean check')
(out / 'Full/Appendix').mkdir(parents=True, exist_ok=True)

need = {m: re.findall(r'^import (Full\.[\w.]+)', t, re.M) for m, t in text.items()}
flags = ['-DwarningAsError=true'] + [f'-Dlinter.{s}=false' for s in STYLE]
def olean(m): return out / (m.replace('.', '/') + '.olean')
def build(m): return m, sh(['lean', *flags, '-o', olean(m), src[m].relative_to(HERE)], env=env)
start, done, live = time.time(), set(), {}
with cf.ThreadPoolExecutor(jobs) as pool:
    while len(done) < len(src):
        for m in src:
            if len(live) < jobs and m not in done and m not in live and set(need[m]) <= done: live[m] = pool.submit(build, m)
        for f in cf.wait(live.values(), return_when=cf.FIRST_COMPLETED)[0]:
            m, r = f.result(); del live[m]; done.add(m)
            if r.returncode or not olean(m).is_file(): stop(f'{m}\n{r.stdout}{r.stderr}')
print(f'compiled: {len(done)} files, warnings as errors, {time.time() - start:.0f}s')

for locked, module, names, more in SETS:
    audit = out / f'Audit{locked}.lean'
    audit.write_text(f'import {module}\n' + ''.join(f'#print axioms {n}\n' for n in names + more))
    r = sh(['lean', audit], env=env); told = r.stdout.strip().splitlines(); print('\n'.join(told))
    if r.returncode or told != [f"'{n}' depends on axioms: {AXIOMS}" for n in names + more]: stop('unexpected axioms\n' + r.stderr)
    r = sh(['lean', '-o', out / f'{locked}.olean', f'{locked}.lean'], env=env)
    notes = [re.sub(r'^\S+ ', '', x) for x in (r.stdout + r.stderr).strip().splitlines()]
    if r.returncode or notes != ['warning: declaration uses `sorry`'] * len(names): stop(f'{locked}.lean\n' + r.stdout + r.stderr)

def replay(m): return m, sh([bin_ / 'leanchecker', m], env=env)
def export(module, names):
    path = out / f'{module}.export'
    with path.open('w') as f:
        r = subprocess.run([str(bin_ / 'leanexport'), module, '--', *names, *BUILTIN], env=env, stdin=subprocess.DEVNULL, stdout=f, stderr=subprocess.PIPE, text=True, cwd=HERE)
    if r.returncode or path.stat().st_size < 10**8: raise RuntimeError(f'export of {module}\n{r.stderr}')
    return path
def compare(locked, module, names, more):

    try: statements, proofs = export(locked, names), export(module, names + more)
    except RuntimeError as e: return False, str(e), None
    config = out / f'{locked}.json'
    config.write_text(json.dumps(dict(challenge_module=locked, solution_module=module, theorem_names=names, definition_names=[],
                                      permitted_axioms=['propext', 'Classical.choice', 'Quot.sound'])))
    # Both inputs are already exported, so the comparator has no build step to isolate.
    r = sh(['lake', 'comparator', '--config', config, '--challenge-from-export', statements, '--solution-from-export', proofs, '--inadvisably-no-sandbox'], env=env)
    told = r.stdout + r.stderr
    return r.returncode == 0 and 'Lean default kernel accepts the solution' in told and 'Your solution is okay!' in told, told, proofs
start = time.time()
with cf.ThreadPoolExecutor(jobs) as pool:
    pairs = [(x, pool.submit(compare, *x)) for x in SETS]
    for m, r in (f.result() for f in [pool.submit(replay, m) for m in src]):
        if r.returncode: stop(f'kernel replay of {m}\n{r.stdout}{r.stderr}')
    print(f'kernel replay of each file: {len(src)} accepted')
    for (locked, module, names, more), f in pairs:
        same, told, proofs = f.result()
        if not same: stop(f'comparison with {locked}.lean\n' + told)
        print(f'{locked}.lean: all {len(names)} statements match, and the {proofs.stat().st_size / 1e6:.0f} MB export of {module} with every dependency is accepted')
print(f'ALL {len(MAIN) + len(APPENDIX)} NUMBERED RESULTS CHECKED, {time.time() - start:.0f}s for the replays and the comparisons')
