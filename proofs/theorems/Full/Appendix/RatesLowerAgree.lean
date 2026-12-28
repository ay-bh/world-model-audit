import Full.Appendix.RatesLowerTiltRates

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def rl_hit : (T : Tree) → Aug (acts 1) T → ℝ
  | .leaf, _ => 0
  | .node true _ f, a => (if a.1 = a.2.1 (0 : Fin 1) then 1 else 0) + rl_hit (f a.1) a.2.2
  | .node false _ f, a => rl_hit (f a.1) a.2.2

theorem rl_hit_mem : ∀ (T : Tree) (a : Aug (acts 1) T), 0 ≤ rl_hit T a ∧ rl_hit T a ≤ visits true T (Aug.run T a)
  | .leaf, _ => ⟨le_rfl, by simp [rl_hit, visits]⟩
  | .node true k f, ⟨i, r, a⟩ => by
    have ih := rl_hit_mem (f i) a
    change 0 ≤ (if i = r (0 : Fin 1) then (1:ℝ) else 0) + rl_hit (f i) a ∧ (if i = r (0 : Fin 1) then (1:ℝ) else 0) + rl_hit (f i) a
      ≤ ((1 + visits true (f i) (Aug.run (f i) a) : ℕ) : ℝ)
    push_cast
    split_ifs <;> constructor <;> linarith [ih.1, ih.2]
  | .node false k f, ⟨i, r, a⟩ => by
    have ih := rl_hit_mem (f i) a
    change 0 ≤ rl_hit (f i) a ∧ rl_hit (f i) a ≤ ((0 + visits true (f i) (Aug.run (f i) a) : ℕ) : ℝ)
    rw [zero_add]; exact ih

theorem rl_hit_mean : ∀ (T : Tree) (p π q : Tab T), Rows false T p → Rows true T π → Rows false T q → ∀ g : Path T → ℝ,
    ∑ a : Aug (acts 1) T, augMass (acts 1) T p π q a * (rl_hit T a * g (Aug.run T a))
      = ∑ w, mass p π w * (along true rowHit T π π w * g w)
  | .leaf, _, _, _, _, _, _, g => by
    refine Finset.sum_congr rfl fun a _ => ?_
    change (1:ℝ) * (0 * _) = _ * (0 * _)
    ring
  | .node true k f, p, π, q, hp, hπ, hq, g => by
    have s : π.1 ∈ Simplex _ := hπ.1
    rw [sum_aug, sum_path]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ih := rl_hit_mean (f i) (p.2 i) (π.2 i) (q.2 i) (hp.2 i) (hπ.2 i) (hq.2 i) fun w => g ⟨i, w⟩
    have rn := augMass_run (e := acts 1) (f i) (p.2 i) (π.2 i) (q.2 i) (hp.2 i) (hπ.2 i) (hq.2 i) fun w => g ⟨i, w⟩

    have one : ∀ F : (Fin (acts 1 true) → Fin (k+1)) → ℝ, ∑ r, F r = ∑ j : Fin (k+1), F fun _ => j := fun F => by
      exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (k+1))).symm (fun j => F fun _ => j) F (fun j => rfl)).symm
    rw [one]
    have inner : ∀ j : Fin (k+1), ∑ a : Aug (acts 1) (f i), augMass (acts 1) (.node true k f) p π q ⟨i, (fun _ => j), a⟩ *
        (rl_hit (.node true k f) ⟨i, (fun _ => j), a⟩ * g (Aug.run (.node true k f) ⟨i, (fun _ => j), a⟩))
        = π.1 i * π.1 j * ((if i = j then 1 else 0) * ∑ w, mass (p.2 i) (π.2 i) w * g ⟨i, w⟩ +
          ∑ w, mass (p.2 i) (π.2 i) w * (along true rowHit (f i) (π.2 i) (π.2 i) w * g ⟨i, w⟩)) := fun j => by
      rw [← ih, ← rn, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have pr : ∏ _j : Fin (acts 1 true), π.1 j = π.1 j := by
        change ∏ _j : Fin 1, π.1 j = π.1 j
        simp
      change (π.1 i * (∏ _j : Fin (acts 1 true), π.1 j) * augMass (acts 1) (f i) (p.2 i) (π.2 i) (q.2 i) a) *
        (((if i = j then 1 else 0) + rl_hit (f i) a) * g ⟨i, Aug.run (f i) a⟩) = _
      rw [pr]; ring
    refine (Finset.sum_congr rfl fun j _ => inner j).trans ?_
    set A := ∑ w, mass (p.2 i) (π.2 i) w * g ⟨i, w⟩
    set B := ∑ w, mass (p.2 i) (π.2 i) w * (along true rowHit (f i) (π.2 i) (π.2 i) w * g ⟨i, w⟩)
    have lhs : ∑ j, π.1 i * π.1 j * ((if i = j then 1 else 0) * A + B) = π.1 i * (π.1 i * A + B) := by
      have e : ∀ j, π.1 i * π.1 j * ((if i = j then 1 else 0) * A + B) = (if i = j then π.1 i * π.1 j * A else 0) + π.1 j * (π.1 i * B) := fun j => by
        split_ifs <;> ring
      simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_mul, s.2]
      simp; ring
    rw [lhs]
    have rhs : ∑ w : Path (f i), mass p π (⟨i, w⟩ : Path (.node true k f)) * (along true rowHit (.node true k f) π π ⟨i, w⟩ * g ⟨i, w⟩)
        = π.1 i * (π.1 i * A + B) := by
      rw [Finset.mul_sum (a := π.1 i) (s := Finset.univ), ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mass_node]
      change π.1 i * _ * ((π.1 i + along true rowHit (f i) (π.2 i) (π.2 i) w) * _) = _
      ring
    exact rhs.symm
  | .node false k f, p, π, q, hp, hπ, hq, g => by
    rw [sum_aug, sum_path]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ih := rl_hit_mean (f i) (p.2 i) (π.2 i) (q.2 i) (hp.2 i) (hπ.2 i) (hq.2 i) fun w => g ⟨i, w⟩
    have u : ∀ F : (Fin (acts 1 false) → Fin (k+1)) → ℝ, ∑ r, F r = F fun j => absurd j.2 (Nat.not_lt_zero _) := fun F => by
      have : Subsingleton (Fin (acts 1 false) → Fin (k+1)) := ⟨fun a b => funext fun j => absurd j.2 (Nat.not_lt_zero _)⟩
      exact Fintype.sum_subsingleton _ _
    have o : ∀ F : Fin (acts 1 false) → ℝ, ∏ j, F j = 1 := fun F => Finset.prod_eq_one fun j _ => absurd j.2 (Nat.not_lt_zero _)
    rw [u]
    have e : ∑ w : Path (f i), mass p π (⟨i, w⟩ : Path (.node false k f)) * (along true rowHit (.node false k f) π π ⟨i, w⟩ * g ⟨i, w⟩)
        = p.1 i * ∑ w, mass (p.2 i) (π.2 i) w * (along true rowHit (f i) (π.2 i) (π.2 i) w * g ⟨i, w⟩) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mass_node]
      change p.1 i * _ * ((0 + along true rowHit (f i) (π.2 i) (π.2 i) w) * _) = _
      ring
    rw [e, ← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change p.1 i * (∏ j, _) * augMass (acts 1) (f i) (p.2 i) (π.2 i) (q.2 i) a * (rl_hit (f i) a * g ⟨i, Aug.run (f i) a⟩) = _
    rw [o]; ring

theorem rl_process {A Y : Type*} [Fintype A] [Fintype Y] {x z : A → ℝ} {K : A → Y → ℝ} (hz : ∀ a, 0 < z a) (K0 : ∀ a y, 0 ≤ K a y)
    (K1 : ∀ a, ∑ y, K a y = 1) : ∑ y, (∑ a, x a * K a y) ^ 2 / ∑ a, z a * K a y ≤ ∑ a, x a ^ 2 / z a := by
  have each : ∀ y, (∑ a, x a * K a y) ^ 2 / ∑ a, z a * K a y ≤ ∑ a, x a ^ 2 / z a * K a y := fun y => by
    have n1 : 0 ≤ ∑ a, z a * K a y := Finset.sum_nonneg fun a _ => mul_nonneg (hz a).le (K0 a y)
    have n2 : 0 ≤ ∑ a, x a ^ 2 / z a * K a y := Finset.sum_nonneg fun a _ => mul_nonneg (div_nonneg (sq_nonneg _) (hz a).le) (K0 a y)
    refine div_le_of_le_mul₀ n1 n2 ?_
    rw [mul_comm]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ => mul_nonneg (hz a).le (K0 a y))
      (fun a _ => mul_nonneg (div_nonneg (sq_nonneg _) (hz a).le) (K0 a y)) fun a _ => le_of_eq ?_
    have := (hz a).ne'
    field_simp
  refine (Finset.sum_le_sum fun y _ => each y).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, K1, mul_one]

def rl_K (H : ℕ) (T : Tree) (a : Aug (acts 1) T) (y : Path T × Bool) : ℝ :=
  (if Aug.run T a = y.1 then 1 else 0) * coin (rl_hit T a / H) y.2

theorem rl_coin_mem {r : ℝ} (h : r ∈ Set.Icc (0:ℝ) 1) (b : Bool) : 0 ≤ coin r b := by
  cases b
  · change 0 ≤ 1 - r; linarith [h.2]
  · exact h.1

theorem rl_K_nonneg {H : ℕ} {T : Tree} (hH : 1 ≤ H) (hv : ∀ w, visits true T w ≤ H) (a : Aug (acts 1) T) (y : Path T × Bool) :
    0 ≤ rl_K H T a y := by
  have H0 : (0:ℝ) < H := by exact_mod_cast hH
  have h := rl_hit_mem T a
  have h2 : (visits true T (Aug.run T a) : ℝ) ≤ H := by exact_mod_cast hv _
  refine mul_nonneg (by split_ifs <;> norm_num) (rl_coin_mem ⟨div_nonneg h.1 H0.le, ?_⟩ _)
  rw [div_le_one H0]; exact h.2.trans h2

theorem rl_K_sum (H : ℕ) (T : Tree) (a : Aug (acts 1) T) : ∑ y, rl_K H T a y = 1 := by
  rw [Fintype.sum_prod_type]
  have e : ∀ w, ∑ b, rl_K H T a (w, b) = if Aug.run T a = w then 1 else 0 := fun w => by
    rw [Fintype.sum_bool]
    change (if Aug.run T a = w then 1 else 0) * (rl_hit T a / H) + (if Aug.run T a = w then 1 else 0) * (1 - rl_hit T a / H) = _
    ring
  simp_rw [e]; simp

theorem rl_K_law (H : ℕ) (T : Tree) {p π q : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (hq : Rows false T q) (y : Path T × Bool) :
    mass p π y.1 * coin (along true rowHit T π π y.1 / H) y.2 = ∑ a, augMass (acts 1) T p π q a * rl_K H T a y := by
  obtain ⟨w, b⟩ := y
  have h1 := rl_hit_mean T p π q hp hπ hq fun w' => if w' = w then 1 else 0
  have h2 := augMass_run (e := acts 1) T p π q hp hπ hq fun w' => if w' = w then 1 else 0
  have r1 : ∑ w', mass p π w' * (along true rowHit T π π w' * if w' = w then 1 else 0) = mass p π w * along true rowHit T π π w := by simp
  have r2 : ∑ w', mass p π w' * (if w' = w then 1 else 0) = mass p π w := by simp
  rw [r1] at h1
  rw [r2] at h2
  cases b
  · change mass p π w * (1 - along true rowHit T π π w / H) = ∑ a, augMass (acts 1) T p π q a * ((if Aug.run T a = w then 1 else 0) * (1 - rl_hit T a / H))
    have e : ∀ a, augMass (acts 1) T p π q a * ((if Aug.run T a = w then 1 else 0) * (1 - rl_hit T a / H))
        = augMass (acts 1) T p π q a * (if Aug.run T a = w then 1 else 0) -
          augMass (acts 1) T p π q a * (rl_hit T a * if Aug.run T a = w then 1 else 0) / H := fun a => by ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, h1, h2]; ring
  · change mass p π w * (along true rowHit T π π w / H) = ∑ a, augMass (acts 1) T p π q a * ((if Aug.run T a = w then 1 else 0) * (rl_hit T a / H))
    have e : ∀ a, augMass (acts 1) T p π q a * ((if Aug.run T a = w then 1 else 0) * (rl_hit T a / H))
        = augMass (acts 1) T p π q a * (rl_hit T a * if Aug.run T a = w then 1 else 0) / H := fun a => by ring
    simp_rw [e]
    rw [← Finset.sum_div, h1]; ring

theorem rl_along_meas : ∀ (T : Tree) (w : Path T), Measurable fun π : Tab T => along true rowHit T π π w
  | .leaf, _ => measurable_const
  | .node true k f, ⟨i, w⟩ => by
    have ih := (rl_along_meas (f i) w).comp (meas_child (c := true) f i)
    exact ((measurable_pi_apply i).comp (meas_row (c := true) f)).add ih
  | .node false k f, ⟨i, w⟩ => by
    have ih := (rl_along_meas (f i) w).comp (meas_child (c := false) f i)
    exact measurable_const.add ih

theorem rl_agree_prob {T : Tree} {H : ℕ} (hH : 1 ≤ H) (hv : ∀ w, visits true T w ≤ H) (θ : World unitInterval T) :
    IsProbabilityMeasure (agreeLaw H θ.1.1 θ.2.1 θ.2.2) := by
  haveI := θ.1.2
  refine dens_prob θ.1.1 (fun y => ?_) (fun x y => ?_) fun x => ?_
  · refine (Rule.mass_meas _ _ y.1).mul ?_
    have m := ((rl_along_meas T y.1).comp θ.2.2.meas).div_const (H:ℝ)
    obtain ⟨w, b⟩ := y
    cases b
    · exact measurable_const.sub m
    · exact m
  · rw [rl_K_law H T (θ.2.1.rows x) (θ.2.2.rows x) (θ.2.1.rows x)]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (augMass_nonneg T _ _ _ (θ.2.1.rows x) (θ.2.2.rows x) (θ.2.1.rows x) a) (rl_K_nonneg hH hv a y)
  · simp_rw [rl_K_law H T (θ.2.1.rows x) (θ.2.2.rows x) (θ.2.1.rows x)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, rl_K_sum, mul_one]
    exact augMass_sum T (θ.2.1.rows x) (θ.2.2.rows x) (θ.2.1.rows x)

theorem rl_agree_tilt {T : Tree} {s : Start unitInterval} (hs : s = .generated unif ∨ s = .recorded)
    {q p : Dyn unitInterval T} {π : Pol unitInterval T} (hq : Homog q) (hp : Homog p) (hπ : Homog π) (posq : Pos q π) (posp : Pos p π)
    (nt : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    {α β : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) (hβ : 0 < β) (hβ' : β ≤ 1/4) (gap : B₀ s q unif p π < V s q unif p π)
    (H : ℕ) (hH : 1 ≤ H) (hv : ∀ w, visits true T w ≤ H) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * quart n ≤ short (fun θ : World unitInterval T => agreeLaw H θ.1.1 θ.2.1 θ.2.2)
      (fun θ => V s q θ.1.1 θ.2.1 θ.2.2) (⟨unif, inferInstance⟩, p, π) α β n := by
  obtain ⟨ε, q₀, p₀, π₀, fit, eq, ep, eπ, rq, rp, rπ, pp, nt', hV, ⟨X⟩⟩ := rl_setup hs hq hp hπ posq posp nt gap
  obtain ⟨t, δ₀, t0, t1, ht, d0, hd, best⟩ := X.consts fit.eps rq rp rπ nt'
  obtain ⟨c, c0, hc⟩ := rl_numbers X.J0 d0
  have G0 := X.gain
  set G := ∑ w, fac false T q₀ w * X.U w * rl_ev (mass p₀ π₀) (mass q₀ π₀) w
  have b0 : 0 < Real.sqrt ((1+1 : ℕ):ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨c / Real.sqrt ((1+1 : ℕ):ℝ) * t * G, by positivity, fun n hn => ?_⟩
  obtain ⟨δ, hδ, dp, dd, s1, s2⟩ := hc n (1+1) hn (by norm_num)
  have pos := rl_aug_pos 1 T p₀ π₀ q₀ rp rπ (rl_pos_fac rp rπ pp).1 (rl_pos_fac rp rπ pp).2
  have rP := fun s => X.pt_rows t0.le ht s
  have rD := fun s => X.at_rows (δ := δ) t0.le t1 dp.le (by linarith) s
  let ζ : Tab T → Tab T → Path T × Bool → ℝ := fun p' π' y => mass p' π' y.1 * coin (along true rowHit T π' π' y.1 / H) y.2
  have rep : ∀ p' π', Rows false T p' → Rows true T π' → ∀ y, ζ p' π' y = ∑ a, augMass (acts 1) T p' π' q₀ a * rl_K H T a y :=
    fun p' π' h1 h2 y => rl_K_law H T h1 h2 rq y
  have key := rl_master fit eq ep eπ rp rπ hV X (fun θ : World unitInterval T => agreeLaw H θ.1.1 θ.2.1 θ.2.2)
    (fun θ => rl_agree_prob hH hv θ) ζ (fun θ => rfl)
    (fun p' π' h1 h2 y => by
      rw [rep _ _ h1 h2]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (augMass_nonneg T _ _ _ h1 h2 rq a) (rl_K_nonneg hH hv a y))
    (by
      simp_rw [rep _ _ rp rπ]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, rl_K_sum, mul_one]
      exact augMass_sum T rp rπ rq)
    (fun y hy p' π' h1 h2 => by
      rw [rep _ _ rp rπ] at hy
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (pos a).le (rl_K_nonneg hH hv a y)).1 hy
      rw [rep _ _ h1 h2]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [(mul_eq_zero.1 (h0 a ha)).resolve_left (pos a).ne', mul_zero])
    t0 t1 ht dp.le (by linarith) (best δ dp.le dd) (χ := (((1+1 : ℕ):ℝ) * (δ ^ 2 * X.J)) ^ 2) (by
      refine le_trans (le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (rl_process (x := fun a =>
        (rl_c ε t true * augMass (acts 1) T (X.pt t true) (X.at' t δ true) q₀ a +
          rl_c ε t false * augMass (acts 1) T (X.pt t false) (X.at' t δ false) q₀ a) / 2) pos (rl_K_nonneg hH hv) (rl_K_sum H T)))
        (X.chi_aug fit.eps t0.le t1 1 s1)
      rw [rep _ _ (rP true) (rD true), rep _ _ (rP false) (rD false), rep _ _ rp rπ]
      congr 2
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring) s2 hα.le hα' hβ.le hβ'
  refine le_trans (le_of_eq ?_) key
  rw [hδ]; ring

end Full
