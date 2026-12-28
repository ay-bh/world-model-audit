import Mathlib

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

section trajectories

inductive Tree : Type where
  | leaf : Tree
  | node (act : Bool) (k : ℕ) (next : Fin (k+1) → Tree) : Tree

def Path : Tree → Type
  | .leaf => Unit
  | .node _ k f => (i : Fin (k+1)) × Path (f i)

def Tab : Tree → Type
  | .leaf => Unit
  | .node _ k f => (Fin (k+1) → ℝ) × ((i : Fin (k+1)) → Tab (f i))

instance instFintypePath : (T : Tree) → Fintype (Path T)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node _ k f =>
    letI := fun i => instFintypePath (f i)
    inferInstanceAs (Fintype ((i : Fin (k+1)) × Path (f i)))

instance instDecEqPath : (T : Tree) → DecidableEq (Path T)
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .node _ k f =>
    letI := fun i => instDecEqPath (f i)
    inferInstanceAs (DecidableEq ((i : Fin (k+1)) × Path (f i)))

instance instNonemptyPath : (T : Tree) → Nonempty (Path T)
  | .leaf => ⟨()⟩
  | .node _ _ f => let ⟨w⟩ := instNonemptyPath (f 0); ⟨⟨0, w⟩⟩

instance (T : Tree) : MeasurableSpace (Path T) := ⊤
instance (T : Tree) : DiscreteMeasurableSpace (Path T) := ⟨fun _ => trivial⟩

instance instMeasTab : (T : Tree) → MeasurableSpace (Tab T)
  | .leaf => inferInstanceAs (MeasurableSpace Unit)
  | .node _ k f =>
    letI := fun i => instMeasTab (f i)
    inferInstanceAs (MeasurableSpace ((Fin (k+1) → ℝ) × ((i : Fin (k+1)) → Tab (f i))))

def Simplex (J : Type*) [Fintype J] : Set (J → ℝ) := {r | (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1}

def Rows (b : Bool) : (T : Tree) → Tab T → Prop
  | .leaf, _ => True
  | .node c _ f, t =>
    (if c = b then t.1 ∈ Simplex _ else t.1 = 0) ∧ ∀ i, Rows b (f i) (t.2 i)

def fac (b : Bool) : (T : Tree) → Tab T → Path T → ℝ
  | .leaf, _, _ => 1
  | .node c _ f, t, w => (if c = b then t.1 w.1 else 1) * fac b (f w.1) (t.2 w.1) w.2

def mass {T : Tree} (p π : Tab T) (w : Path T) : ℝ := fac false T p w * fac true T π w

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

structure Rule (b : Bool) (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) where
  tab : 𝒳 → Tab T
  meas : Measurable tab
  rows : ∀ x, Rows b T (tab x)

abbrev Dyn := Rule false

abbrev Pol := Rule true

def law (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : Measure (𝒳 × Path T) :=
  (μ.prod Measure.count).withDensity fun y =>
    ENNReal.ofReal (mass (p.tab y.1) (π.tab y.1) y.2)

def tv {α : Type*} [MeasurableSpace α] (P Q : Measure α) : ℝ :=
  ⨆ E : {E : Set α // MeasurableSet E}, |P.real E - Q.real E|

def ftv {Ω : Type*} [Fintype Ω] (z w : Ω → ℝ) : ℝ := ∑ i, max (z i - w i) 0

def dens {Ω : Type*} [MeasurableSpace Ω] (κ : Measure 𝒳) (z : 𝒳 → Ω → ℝ≥0∞) : Measure (𝒳 × Ω) :=
  (κ.prod Measure.count).withDensity fun y => z y.1 y.2

end trajectories

structure Audit (R A : Type) [MeasurableSpace R] [MeasurableSpace A] (n k : ℕ) where
  Seed : Type
  mSeed : MeasurableSpace Seed
  ζ : Measure Seed
  prob : IsProbabilityMeasure ζ

  ask : (j : ℕ) → j < k → Seed × (Fin n → R) × (Fin j → A) → Fin n
  ask_meas : ∀ j h, Measurable (ask j h)

  out : Seed × (Fin n → R) × (Fin k → A) → ℝ
  out_meas : Measurable out

attribute [instance] Audit.mSeed Audit.prob

namespace Audit
variable {R A : Type} [MeasurableSpace R] [MeasurableSpace A] {n k : ℕ}

def replies (𝒜 : Audit R A n k) (s : 𝒜.Seed) (w : Fin n → R) (a : Fin n → A) :
    (j : ℕ) → j ≤ k → (Fin j → A)
  | 0, _ => Fin.elim0
  | j+1, h =>
    let r := 𝒜.replies s w a j (Nat.le_of_succ_le h)
    Fin.snoc r (a (𝒜.ask j h (s, w, r)))

def run (𝒜 : Audit R A n k) (s : 𝒜.Seed) (w : Fin n → R) (a : Fin n → A) : ℝ :=
  𝒜.out (s, w, 𝒜.replies s w a k le_rfl)

def pr (𝒜 : Audit R A n k) (P : Measure R) (φ : R → A) (E : Set ℝ) : ℝ≥0∞ :=
  (𝒜.ζ.prod (Measure.pi fun _ : Fin n => P)) {y | 𝒜.run y.1 y.2 (fun i => φ (y.2 i)) ∈ E}

end Audit

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

inductive Start (𝒳 : Type) [MeasurableSpace 𝒳] where
  | generated (ν : Measure 𝒳)
  | recorded

def Start.law : Start 𝒳 → Measure 𝒳 → Measure 𝒳
  | .generated ν, _ => ν
  | .recorded, μ => μ

def V (s : Start 𝒳) (q : Dyn 𝒳 T) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : ℝ :=
  tv (law μ p π) (law (s.law μ) q π)

def R (s : Start 𝒳) (q : Dyn 𝒳 T) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : ℝ :=
  ⨅ ρ : Pol 𝒳 T, tv (law μ p π) (law (s.law μ) q ρ)

def Splits (q : Tab T) (z : Path T → ℝ) : Set ℝ :=
  {c | ∃ (m : ℕ) (l : Fin m → ℝ) (p π : Fin m → Tab T), l ∈ Simplex (Fin m) ∧
    (∀ j, Rows false T (p j)) ∧ (∀ j, Rows true T (π j)) ∧
    (∀ w, ∑ j, l j * mass (p j) (π j) w = z w) ∧
    c = ∑ j, l j * ftv (mass (p j) (π j)) (mass q (π j))}

def envelope (q : Tab T) (z : Path T → ℝ) : ℝ := sInf (Splits q z)

def C (q : Dyn 𝒳 T) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : ℝ :=
  ∫ x, envelope (q.tab x) (mass (p.tab x) (π.tab x)) ∂μ

def B₀ : Start 𝒳 → Dyn 𝒳 T → Measure 𝒳 → Dyn 𝒳 T → Pol 𝒳 T → ℝ
  | .generated ν, q, μ, p, π => R (.generated ν) q μ p π
  | .recorded, q, μ, p, π => C q μ p π

abbrev RunAudit (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) (n k : ℕ) :=
  Audit (𝒳 × Path T) (Tab T) n k

def RunAudit.pr {n k : ℕ} (𝒜 : RunAudit 𝒳 T n k) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T)
    (E : Set ℝ) : ℝ≥0∞ := Audit.pr 𝒜 (law μ p π) (fun y => π.tab y.1) E

def Honest {n k : ℕ} (s : Start 𝒳) (q : Dyn 𝒳 T) (α : ℝ) (𝒜 : RunAudit 𝒳 T n k) : Prop :=
  ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
    𝒜.pr μ p π {l | V s q μ p π < l} ≤ ENNReal.ofReal α

def HonestAt {n k : ℕ} (s : Start 𝒳) (q : Dyn 𝒳 T) (μ : Measure 𝒳) (α : ℝ)
    (𝒜 : RunAudit 𝒳 T n k) : Prop :=
  ∀ (p : Dyn 𝒳 T) (π : Pol 𝒳 T), 𝒜.pr μ p π {l | V s q μ p π < l} ≤ ENNReal.ofReal α

def Start.Atomless : Start 𝒳 → Measure 𝒳 → Prop
  | .generated ν, _ => IsProbabilityMeasure ν ∧ ∀ x, ν {x} = 0
  | .recorded, μ => ∀ x, μ {x} = 0

def Attains {S : Type} [MeasurableSpace S] (α : ℝ)
    (P : Measure 𝒳 → Dyn 𝒳 T → Pol 𝒳 T → Measure S)
    (W B : Measure 𝒳 → Dyn 𝒳 T → Pol 𝒳 T → ℝ) : Prop :=
  ∃ L : (n : ℕ) → (Fin n → S) → ℝ, (∀ n, Measurable (L n)) ∧
    ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
      (∀ n, (Measure.pi fun _ : Fin n => P μ p π) {w | W μ p π < L n w} ≤ ENNReal.ofReal α) ∧
      ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => P μ p π),
        Filter.Tendsto (fun n => L n fun i : Fin n => w i) Filter.atTop (nhds (B μ p π))

def pairLaw (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : Measure (𝒳 × Path T × Path T) :=
  dens μ fun x w => ENNReal.ofReal (mass (p.tab x) (π.tab x) w.1 * mass (p.tab x) (π.tab x) w.2)

def BudgetPower : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (s : Start 𝒳)
    (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (_ : s.Atomless μ) (p : Dyn 𝒳 T)
    (π : Pol 𝒳 T) (α : ℝ) (n k : ℕ) (𝒜 : RunAudit 𝒳 T n k) (_ : Honest s q α 𝒜)
    (r : ℝ) (_ : 0 < r) (_ : r < 1),
    ENNReal.ofReal (r ^ k) *
      𝒜.pr μ p π {l | B₀ s q μ p π + r * (V s q μ p π - B₀ s q μ p π) < l} ≤ ENNReal.ofReal α

def OrdinaryLimit : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (s : Start 𝒳)
    (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (_ : s.Atomless μ) (p : Dyn 𝒳 T)
    (π : Pol 𝒳 T) (α : ℝ) (n : ℕ) (𝒜 : RunAudit 𝒳 T n 0) (_ : Honest s q α 𝒜),
    𝒜.pr μ p π {l | B₀ s q μ p π < l} ≤ ENNReal.ofReal α

def OrdinaryAttained : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (s : Start 𝒳)
    (_ : ∀ ν, s = .generated ν → IsProbabilityMeasure ν) (q : Dyn 𝒳 T) (α : ℝ) (_ : 0 < α),
    Attains α law (V s q) (B₀ s q)

def PairsAttained : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (s : Start 𝒳)
    (_ : ∀ ν, s = .generated ν → IsProbabilityMeasure ν) (q : Dyn 𝒳 T) (α : ℝ) (_ : 0 < α),
    Attains α pairLaw (V s q) (V s q)

def LimitOrder : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (q : Dyn 𝒳 T)
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
    R .recorded q μ p π ≤ C q μ p π ∧ C q μ p π ≤ V .recorded q μ p π ∧
      C q μ p π ≤ 2 * R .recorded q μ p π - R .recorded q μ p π ^ 2

abbrev unif : Measure unitInterval := volume

def QuadraticSharp : Prop :=
  ∀ r ∈ Set.Icc (0:ℝ) 1, ∃ (T : Tree) (q p : Dyn unitInterval T) (π : Pol unitInterval T),
    R .recorded q unif p π = r ∧ C q unif p π = 2*r - r^2 ∧ V .recorded q unif p π = 2*r - r^2

abbrev reportTree (m : ℕ) (a : Fin (m+1) → ℕ) (b : (i : Fin (m+1)) → Fin (a i + 1) → ℕ) : Tree :=
  .node false m fun i => .node true (a i) fun j => .node false (b i j) fun _ => .leaf

def GapBound : Prop :=
  (∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (m : ℕ) (a : Fin (m+1) → ℕ)
    (b : (i : Fin (m+1)) → Fin (a i + 1) → ℕ) (q : Dyn 𝒳 (reportTree m a b))
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 (reportTree m a b))
    (π : Pol 𝒳 (reportTree m a b)),
    0 ≤ V .recorded q μ p π - C q μ p π ∧
      V .recorded q μ p π - C q μ p π ≤ m / (4 * (m + 1))) ∧
  (∀ m : ℕ, ∃ (q p : Dyn unitInterval (reportTree m (fun _ => 1) fun _ _ => 1))
    (π : Pol unitInterval (reportTree m (fun _ => 1) fun _ _ => 1)),
    V .recorded q unif p π - C q unif p π = m / (4 * (m + 1))) ∧
  (∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (q : Dyn 𝒳 T)
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
    V .recorded q μ p π - C q μ p π ≤ V .recorded q μ p π - R .recorded q μ p π ∧
      V .recorded q μ p π - R .recorded q μ p π ≤ 1/4) ∧
  (∀ c : ℝ, (∀ (T : Tree) (q p : Dyn unitInterval T) (π : Pol unitInterval T),
    V .recorded q unif p π - C q unif p π ≤ c) → 1/4 ≤ c)

def Dec : (S : Tree) → (Path S → ℕ) → Tree
  | .leaf, K => .node true (K () + 1) fun _ => .node false 1 fun _ => .leaf
  | .node c k f, K => .node c k fun i => Dec (f i) fun h => K ⟨i, h⟩

def reach : (S : Tree) → (K : Path S → ℕ) → Tab (Dec S K) → Tab (Dec S K) → Path S → ℝ
  | .leaf, _, _, _, _ => 1
  | .node c k f, K, p, π, ⟨i, h⟩ =>
    (if c then (show Tab (.node c k _) from π).1 i else (show Tab (.node c k _) from p).1 i) *
      reach (f i) (fun h => K ⟨i, h⟩) ((show Tab (.node c k _) from p).2 i) ((show Tab (.node c k _) from π).2 i) h

def succ : (S : Tree) → (K : Path S → ℕ) → Tab (Dec S K) → (h : Path S) → Fin (K h + 2) → ℝ
  | .leaf, _, p, (), a => ((show Tab (.node true _ _) from p).2 a).1 (1 : Fin 2)
  | .node c k f, K, p, ⟨i, h⟩, a => succ (f i) (fun h => K ⟨i, h⟩) ((show Tab (.node c k _) from p).2 i) h a

abbrev Advice (S : Tree) (K : Path S → ℕ) := (h : Path S) → Fin (K h + 2)

def regret {S : Tree} {K : Path S → ℕ} (d : Advice S K) (p : Tab (Dec S K)) (h : Path S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (succ S K p h) - succ S K p h (d h)

def lossAt {S : Tree} {K : Path S → ℕ} (d : Advice S K) (p π : Tab (Dec S K)) : ℝ :=
  ∑ h, reach S K p π h * regret d p h

def Loss {S : Tree} {K : Path S → ℕ} (d : 𝒳 → Advice S K) (μ : Measure 𝒳) (p : Dyn 𝒳 (Dec S K))
    (π : Pol 𝒳 (Dec S K)) : ℝ := ∫ x, lossAt (d x) (p.tab x) (π.tab x) ∂μ

open Classical in

def best' {S : Tree} {K : Path S → ℕ} (q : Tab (Dec S K)) : Advice S K := fun h =>
  (Finset.univ.filter fun a => ∀ b, succ S K q h b ≤ succ S K q h a).min' (by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (succ S K q h) Finset.univ_nonempty
    exact ⟨a, by simpa using fun b => ha b (Finset.mem_univ b)⟩)

def advice {S : Tree} {K : Path S → ℕ} (q : Dyn 𝒳 (Dec S K)) (x : 𝒳) : Advice S K := best' (q.tab x)

abbrev Target (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) := Measure 𝒳 → Dyn 𝒳 T → Pol 𝒳 T → ℝ

abbrev Class (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) := Measure 𝒳 → Dyn 𝒳 T → Pol 𝒳 T → Prop

def Class.all : Class 𝒳 T := fun _ _ _ => True

def HonestOn {n k : ℕ} (𝒢 : Class 𝒳 T) (W : Target 𝒳 T) (α : ℝ) (𝒜 : RunAudit 𝒳 T n k) : Prop :=
  ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T), 𝒢 μ p π →
    𝒜.pr μ p π {l | W μ p π < l} ≤ ENNReal.ofReal α

def shortfall (𝒢 : Class 𝒳 T) (W : Target 𝒳 T) (α β : ℝ) (n k : ℕ) (μ : Measure 𝒳) (p : Dyn 𝒳 T)
    (π : Pol 𝒳 T) : ℝ :=
  sInf {e | 0 ≤ e ∧ ∃ 𝒜 : RunAudit 𝒳 T n k, HonestOn 𝒢 W α 𝒜 ∧
    ENNReal.ofReal (1 - β) ≤ 𝒜.pr μ p π {l | W μ p π - e ≤ l}}

def rate (n k : ℕ) : ℝ := 1 / Real.sqrt n + 1 / k

structure Schedule (n k : ℕ) where
  bits : ℕ
  le : bits ≤ k
  run : Fin bits → Fin n
  inj : Function.Injective run
  thr : Fin bits → ℝ

structure BitRule {n k : ℕ} (σ : Schedule n k) (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) where
  out : (Fin n → 𝒳 × Path T) × (Fin σ.bits → Bool) → ℝ
  meas : Measurable out

def bit (π : Pol 𝒳 T) (t : ℝ) (y : 𝒳 × Path T) : Bool := decide (t < fac true T (π.tab y.1) y.2)

def BitRule.pr {n k : ℕ} {σ : Schedule n k} (𝒜 : BitRule σ 𝒳 T) (μ : Measure 𝒳) (p : Dyn 𝒳 T)
    (π : Pol 𝒳 T) (E : Set ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n => law μ p π)
    {w | 𝒜.out (w, fun i => bit π (σ.thr i) (w (σ.run i))) ∈ E}

def UniformBits (σ : (n k : ℕ) → Schedule n k) (W : Target 𝒳 T) (α : ℝ)
    (𝒬 : Class 𝒳 T) : Prop :=
  ∃ 𝒜 : (n k : ℕ) → BitRule (σ n k) 𝒳 T,
    (∀ n k (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
      (𝒜 n k).pr μ p π {l | W μ p π < l} ≤ ENNReal.ofReal α) ∧
    ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T), 𝒬 μ p π →
      ∀ β > 0, ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
        ENNReal.ofReal (1 - β) ≤ (𝒜 n k).pr μ p π {l | W μ p π - C * rate n k ≤ l}

def Homog {b : Bool} (r : Rule b 𝒳 T) : Prop := ∃ t, ∀ x, r.tab x = t

def Pos (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : Prop := ∀ x w, 0 < mass (p.tab x) (π.tab x) w

def BudgetCount : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (s : Start 𝒳)
    (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (_ : s.Atomless μ) (p : Dyn 𝒳 T)
    (π : Pol 𝒳 T) (α β : ℝ) (n k : ℕ) (𝒜 : RunAudit 𝒳 T n k) (_ : Honest s q α 𝒜)
    (V₀ : ℝ) (_ : B₀ s q μ p π < V₀) (_ : V₀ < V s q μ p π) (_ : 0 < α) (_ : α < 1 - β)
    (_ : ENNReal.ofReal (1 - β) ≤ 𝒜.pr μ p π {l | V₀ < l}),
    Real.log ((1 - β) / α) / Real.log ((V s q μ p π - B₀ s q μ p π) / (V₀ - B₀ s q μ p π)) ≤ k

def MainRates : Prop :=
  ∀ (T : Tree) (s : Start unitInterval) (_ : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (_ : Homog q) (_ : Homog p) (_ : Homog π)
    (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (_ : 0 < α) (_ : α ≤ 1/4) (_ : 0 < β) (_ : β ≤ 1/4),
    (B₀ s q unif p π < V s q unif p π → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      c * rate n k ≤ shortfall .all (V s q) α β n k unif p π ∧
        shortfall .all (V s q) α β n k unif p π ≤ C * rate n k) ∧
    (V s q unif p π = B₀ s q unif p π → 0 < V s q unif p π → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (1 / Real.sqrt n) ≤ shortfall .all (V s q) α β n 0 unif p π ∧
        shortfall .all (V s q) α β n 0 unif p π ≤ C * (1 / Real.sqrt n))

def ScheduledBits : Prop :=
  ∃ σ : (n k : ℕ) → Schedule n k,
    (∀ (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) (s : Start 𝒳)
      (_ : ∀ ν, s = .generated ν → IsProbabilityMeasure ν) (q : Dyn 𝒳 T) (_ : Homog q) (α : ℝ) (_ : 0 < α),
      UniformBits σ (V s q) α fun μ p π => s.law μ = μ ∧ Homog p ∧ Homog π ∧ Pos p π) ∧
    (∀ (𝒳 : Type) [MeasurableSpace 𝒳] (S : Tree) (K : Path S → ℕ) (d₀ : Advice S K) (α : ℝ) (_ : 0 < α),
      UniformBits σ (Loss fun _ : 𝒳 => d₀) α fun _ p π => Homog p ∧ Homog π ∧ Pos p π)

def DecisionPower : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (S : Tree) (K : Path S → ℕ)
    (d : 𝒳 → Advice S K) (_ : ∀ h, Measurable fun x => d x h) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (_ : ∀ x, μ {x} = 0) (p : Dyn 𝒳 (Dec S K)) (π : Pol 𝒳 (Dec S K)) (α : ℝ) (n k : ℕ)
    (𝒜 : RunAudit 𝒳 (Dec S K) n k) (_ : HonestOn .all (Loss d) α 𝒜) (r : ℝ) (_ : 0 < r) (_ : r < 1),
    ENNReal.ofReal (r ^ k) * 𝒜.pr μ p π {l | r * Loss d μ p π < l} ≤ ENNReal.ofReal α

def DecisionCount : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (S : Tree) (K : Path S → ℕ)
    (d : 𝒳 → Advice S K) (_ : ∀ h, Measurable fun x => d x h) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (_ : ∀ x, μ {x} = 0) (p : Dyn 𝒳 (Dec S K)) (π : Pol 𝒳 (Dec S K)) (α β : ℝ) (n k : ℕ)
    (𝒜 : RunAudit 𝒳 (Dec S K) n k) (_ : HonestOn .all (Loss d) α 𝒜) (D₀ : ℝ) (_ : 0 < D₀)
    (_ : D₀ < Loss d μ p π) (_ : 0 < α) (_ : α < 1 - β) (_ : ENNReal.ofReal (1 - β) ≤ 𝒜.pr μ p π {l | D₀ < l}),
    Real.log ((1 - β) / α) / Real.log (Loss d μ p π / D₀) ≤ k

def DecisionOrdinary : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (S : Tree) (K : Path S → ℕ)
    (d : 𝒳 → Advice S K) (_ : ∀ h, Measurable fun x => d x h) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (p : Dyn 𝒳 (Dec S K)) (π : Pol 𝒳 (Dec S K)),
    0 ≤ Loss d μ p π ∧ ((∀ x, μ {x} = 0) → ∀ (α : ℝ) (n : ℕ) (𝒜 : RunAudit 𝒳 (Dec S K) n 0),
      HonestOn .all (Loss d) α 𝒜 → 𝒜.pr μ p π {l | 0 < l} ≤ ENNReal.ofReal α)

def DecisionRates : Prop :=
  ∀ (S : Tree) (K : Path S → ℕ) (d₀ : Advice S K) (p : Dyn unitInterval (Dec S K))
    (π : Pol unitInterval (Dec S K)) (_ : Homog p) (_ : Homog π) (_ : Pos p π)
    (α β : ℝ) (_ : 0 < α) (_ : α ≤ 1/4) (_ : 0 < β) (_ : β ≤ 1/4),
    0 < Loss (fun _ => d₀) unif p π → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      c * rate n k ≤ shortfall .all (Loss fun _ => d₀) α β n k unif p π ∧
        shortfall .all (Loss fun _ => d₀) α β n k unif p π ≤ C * rate n k

abbrev Report : Tree := .node false 1 fun _ => .leaf

abbrev Single : Tree := Dec Report fun _ => 0

abbrev Cub (m : ℕ) := Fin m → unitInterval

def Entries (good : (𝒳 → ℝ) → Prop) : (T : Tree) → (𝒳 → Tab T) → Prop
  | .leaf, _ => True
  | .node _ _ f, t => (∀ i, good fun x => (t x).1 i) ∧ ∀ i, Entries good (f i) fun x => (t x).2 i

def Floor (a : ℝ) : (T : Tree) → Tab T → Prop
  | .leaf, _ => True
  | .node c _ f, t => (c = true → ∀ i, a ≤ t.1 i) ∧ ∀ i, Floor a (f i) (t.2 i)

def SmoothFun (m : ℕ) (Λ : ℝ) (g : Cub m → ℝ) : Prop :=
  (∃ G : (Fin m → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ x : Cub m, g x = G fun i => x i) ∧
    ∀ x y : Cub m, |g x - g y| ≤ Λ * dist x y

def SmoothClass (m : ℕ) : Class (Cub m) Single := fun μ p π => μ = volume ∧
  Entries (SmoothFun m (10 * m / 3)) Single p.tab ∧ Entries (SmoothFun m (10 * m / 3)) Single π.tab ∧
    ∀ x, Floor (1/4) Single (π.tab x)

def SmoothRates : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 2 ≤ m → ∃ (q p : Dyn (Cub m) Single) (π : Pol (Cub m) Single),
    Entries (SmoothFun m (10 * m / 3)) Single q.tab ∧ SmoothClass m volume p π ∧
    ∀ n k : ℕ, 1 ≤ k → k ≤ n → 4 * n ^ 2 ≤ 2 ^ m →
      ∀ W : Target (Cub m) Single, W = V .recorded q ∨ W = Loss (advice q) →
        c * rate n k ≤ shortfall (SmoothClass m) W 0.05 0.05 n k volume p π ∧
          shortfall (SmoothClass m) W 0.05 0.05 n k volume p π ≤ C * rate n k

theorem theorem1 (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (S : Tree) (K : Path S → ℕ) (q : Dyn 𝒳 (Dec S K))
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 (Dec S K)) (π : Pol 𝒳 (Dec S K)) :
    0 ≤ Loss (advice q) μ p π ∧ ((∀ x, μ {x} = 0) → ∀ (α : ℝ) (n : ℕ) (𝒜 : RunAudit 𝒳 (Dec S K) n 0),
      HonestOn .all (Loss (advice q)) α 𝒜 → 𝒜.pr μ p π {l | 0 < l} ≤ ENNReal.ofReal α) := by sorry

theorem theorem2 (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (hν : ∀ x, ν {x} = 0) (q : Dyn 𝒳 T) :
    (∀ (α : ℝ) (n : ℕ) (𝒜 : RunAudit 𝒳 T n 0), Honest (.generated ν) q α 𝒜 → ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T)
      (π : Pol 𝒳 T), 𝒜.pr μ p π {l | R (.generated ν) q μ p π < l} ≤ ENNReal.ofReal α) ∧
    ∀ α : ℝ, 0 < α → Attains α law (V (.generated ν) q) (R (.generated ν) q) := by sorry

theorem theorem3 (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (q : Dyn 𝒳 T) :
    (∀ (α : ℝ) (n : ℕ) (𝒜 : RunAudit 𝒳 T n 0), Honest .recorded q α 𝒜 → ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ], (∀ x, μ {x} = 0) →
      ∀ (p : Dyn 𝒳 T) (π : Pol 𝒳 T), 𝒜.pr μ p π {l | C q μ p π < l} ≤ ENNReal.ofReal α) ∧
    (∀ α : ℝ, 0 < α → Attains α law (V .recorded q) (C q)) ∧
    (∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T), R .recorded q μ p π ≤ C q μ p π ∧
      C q μ p π ≤ min (V .recorded q μ p π) (2 * R .recorded q μ p π - R .recorded q μ p π ^ 2)) ∧
    QuadraticSharp ∧
    (∀ s : Start 𝒳, (∀ ν, s = .generated ν → IsProbabilityMeasure ν) → ∀ α : ℝ, 0 < α → Attains α pairLaw (V s q) (V s q)) := by sorry

theorem theorem4 : GapBound := by sorry

theorem theorem5 : BudgetPower ∧ BudgetCount ∧
    ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (S : Tree) (K : Path S → ℕ) (q : Dyn 𝒳 (Dec S K)) (α : ℝ) (n k : ℕ)
      (𝒜 : RunAudit 𝒳 (Dec S K) n k), HonestOn .all (Loss (advice q)) α 𝒜 → ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ], (∀ x, μ {x} = 0) →
      ∀ (p : Dyn 𝒳 (Dec S K)) (π : Pol 𝒳 (Dec S K)),
        (∀ r : ℝ, 0 < r → r < 1 → ENNReal.ofReal (r ^ k) * 𝒜.pr μ p π {l | r * Loss (advice q) μ p π < l} ≤ ENNReal.ofReal α) ∧
        ∀ β D₀ : ℝ, 0 < D₀ → D₀ < Loss (advice q) μ p π → 0 < α → α < 1 - β → ENNReal.ofReal (1 - β) ≤ 𝒜.pr μ p π {l | D₀ < l} →
          Real.log ((1 - β) / α) / Real.log (Loss (advice q) μ p π / D₀) ≤ k := by sorry

theorem theorem6 : MainRates ∧
    (∀ (S : Tree) (K : Path S → ℕ) (q p : Dyn unitInterval (Dec S K)) (π : Pol unitInterval (Dec S K)), Homog q → Homog p → Homog π → Pos p π →
      ∀ α β : ℝ, 0 < α → α ≤ 1/4 → 0 < β → β ≤ 1/4 → 0 < Loss (advice q) unif p π → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
        c * rate n k ≤ shortfall .all (Loss (advice q)) α β n k unif p π ∧ shortfall .all (Loss (advice q)) α β n k unif p π ≤ C * rate n k) ∧
    ScheduledBits := by sorry

theorem theorem7 : SmoothRates := by sorry

end Full
