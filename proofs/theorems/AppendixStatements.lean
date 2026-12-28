import Statements

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

section shared
variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def Start.Prob (s : Start 𝒳) : Prop := ∀ ν, s = .generated ν → IsProbabilityMeasure ν

def Rule.const {b : Bool} (𝒳 : Type) [MeasurableSpace 𝒳] (t : Tab T) (h : Rows b T t) : Rule b 𝒳 T :=
  ⟨fun _ => t, measurable_const, fun _ => h⟩

def along (c : Bool) (g : (k : ℕ) → (Fin (k+1) → ℝ) → (Fin (k+1) → ℝ) → Fin (k+1) → ℝ) :
    (T : Tree) → Tab T → Tab T → Path T → ℝ
  | .leaf, _, _, _ => 0
  | .node b k f, t, u, w =>
    (if b = c then g k t.1 u.1 w.1 else 0) + along c g (f w.1) (t.2 w.1) (u.2 w.1) w.2

def rowTV (k : ℕ) (a b : Fin (k+1) → ℝ) (_ : Fin (k+1)) : ℝ := (∑ j, |a j - b j|) / 2

def rowSq (k : ℕ) (a b : Fin (k+1) → ℝ) (_ : Fin (k+1)) : ℝ := ∑ j, (a j - b j) ^ 2

def rowHit (k : ℕ) (a _ : Fin (k+1) → ℝ) (i : Fin (k+1)) : ℝ := a i

def visits (c : Bool) : (T : Tree) → Path T → ℕ
  | .leaf, _ => 0
  | .node b _ f, w => (if b = c then 1 else 0) + visits c (f w.1) w.2

def steps : (T : Tree) → Path T → ℕ
  | .leaf, _ => 0
  | .node _ _ f, w => 1 + steps (f w.1) w.2

def Width (c : Bool) (K : ℕ) : Tree → Prop
  | .leaf => True
  | .node b k f => (b = c → k + 1 ≤ K) ∧ ∀ i, Width c K (f i)

abbrev World (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) :=
  {μ : Measure 𝒳 // IsProbabilityMeasure μ} × Dyn 𝒳 T × Pol 𝒳 T

def Enough {S : Type} [MeasurableSpace S] {Θ : Type} (P : Θ → Measure S) (v : Θ → ℝ) (d : Θ)
    (α β e : ℝ) : Set ℕ :=
  {n | ∃ 𝒜 : Audit S Unit n 0, (∀ θ, 𝒜.pr (P θ) (fun _ => ()) {l | v θ < l} ≤ ENNReal.ofReal α) ∧
    ENNReal.ofReal (1 - β) ≤ 𝒜.pr (P d) (fun _ => ()) {l | v d - e ≤ l}}

def short {S : Type} [MeasurableSpace S] {Θ : Type} (P : Θ → Measure S) (v : Θ → ℝ) (d : Θ)
    (α β : ℝ) (n : ℕ) : ℝ := sInf {e | 0 ≤ e ∧ n ∈ Enough P v d α β e}

def Between (c C x r : ℝ) : Prop := c * r ≤ x ∧ x ≤ C * r

end shared

section extra
variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def Aug (e : Bool → ℕ) : Tree → Type
  | .leaf => Unit
  | .node c k f => (i : Fin (k+1)) × ((Fin (e c) → Fin (k+1)) × Aug e (f i))

instance instFintypeAug (e : Bool → ℕ) : (T : Tree) → Fintype (Aug e T)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node c k f =>
    letI := fun i => instFintypeAug e (f i)
    inferInstanceAs (Fintype ((i : Fin (k+1)) × ((Fin (e c) → Fin (k+1)) × Aug e (f i))))

instance instDecEqAug (e : Bool → ℕ) : (T : Tree) → DecidableEq (Aug e T)
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .node c k f =>
    letI := fun i => instDecEqAug e (f i)
    inferInstanceAs (DecidableEq ((i : Fin (k+1)) × ((Fin (e c) → Fin (k+1)) × Aug e (f i))))

instance (e : Bool → ℕ) (T : Tree) : MeasurableSpace (Aug e T) := ⊤
instance (e : Bool → ℕ) (T : Tree) : DiscreteMeasurableSpace (Aug e T) := ⟨fun _ => trivial⟩

def Aug.run {e : Bool → ℕ} : (T : Tree) → Aug e T → Path T
  | .leaf, _ => ()
  | .node _ _ f, a => ⟨a.1, Aug.run (f a.1) a.2.2⟩

def augMass (e : Bool → ℕ) : (T : Tree) → (p π q : Tab T) → Aug e T → ℝ
  | .leaf, _, _, _, _ => 1
  | .node c _ f, p, π, q, a =>
    (if c then π.1 a.1 else p.1 a.1) * (∏ j, if c then π.1 (a.2.1 j) else q.1 (a.2.1 j)) *
      augMass e (f a.1) (p.2 a.1) (π.2 a.1) (q.2 a.1) a.2.2

def augLaw (e : Bool → ℕ) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (q : Dyn 𝒳 T) :
    Measure (𝒳 × Aug e T) :=
  dens μ fun x a => ENNReal.ofReal (augMass e T (p.tab x) (π.tab x) (q.tab x) a)

def acts (m : ℕ) : Bool → ℕ := fun c => if c then m else 0

def reps (m : ℕ) : Bool → ℕ := fun c => if c then 0 else m

abbrev Run1 (T : Tree) := Aug (reps 1) T

def runsLaw (b : ℕ) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : Measure (𝒳 × (Fin b → Path T)) :=
  dens μ fun x w => ENNReal.ofReal (∏ j, mass (p.tab x) (π.tab x) (w j))

def coin (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

def agreeLaw (H : ℕ) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : Measure (𝒳 × (Path T × Bool)) :=
  dens μ fun x y => ENNReal.ofReal
    (mass (p.tab x) (π.tab x) y.1 * coin (along true rowHit T (π.tab x) (π.tab x) y.1 / H) y.2)

def propLaw (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : Measure ((𝒳 × Path T) × ℝ) :=
  (law μ p π).map fun y => (y, fac true T (π.tab y.1) y.2)

end extra

def Proposition1 : Prop :=
  (∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (q : Dyn 𝒳 T) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
    C q μ p π ≤ 2 * R .recorded q μ p π - R .recorded q μ p π ^ 2) ∧ QuadraticSharp

def Proposition2 : Prop :=
  ∀ (T : Tree) (p q π : Tab T), Rows false T p → Rows false T q → Rows true T π →
    ∃ G : Run1 T → Run1 T → ℝ,
      (∑ a, ∑ b, augMass _ T p π q a * augMass _ T p π q b * G a b = ftv (mass p π) (mass q π)) ∧
      ∀ p' q' π' : Tab T, Rows false T p' → Rows false T q' → Rows true T π' →
        ∑ a, ∑ b, augMass _ T p' π' q' a * augMass _ T p' π' q' b * G a b ≤
          ftv (mass p' π') (mass q' π')

def sweepThr (n : ℕ) (i : Fin n) : ℝ := if i.1 = 0 then 0 else (n:ℝ) ^ (((i.1:ℝ) - n) / ((n:ℝ) - 1))

section sweep
variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def allBits {n : ℕ} (t : Fin n → ℝ) (π : Pol 𝒳 T) (w : Fin n → 𝒳 × Path T) : Fin n → Bool :=
  fun i => bit π (t i) (w i)

def bitShort {n : ℕ} (t : Fin n → ℝ) (W : Target 𝒳 T) (α β : ℝ) (μ : Measure 𝒳) (p : Dyn 𝒳 T)
    (π : Pol 𝒳 T) : ℝ :=
  sInf {e | 0 ≤ e ∧ ∃ (U : Type) (_ : MeasurableSpace U) (ζ : Measure U) (_ : IsProbabilityMeasure ζ)
    (L : U × ((Fin n → 𝒳 × Path T) × (Fin n → Bool)) → ℝ), Measurable L ∧
    (∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
      (ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) {y | W μ p π < L (y.1, y.2, allBits t π y.2)} ≤
        ENNReal.ofReal α) ∧
    ENNReal.ofReal (1 - β) ≤ (ζ.prod (Measure.pi fun _ : Fin n => law μ p π))
      {y | W μ p π - e ≤ L (y.1, y.2, allBits t π y.2)}}

end sweep

def SweepConsistent : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (s : Start 𝒳) (_ : s.Prob)
    (q : Dyn 𝒳 T) (α : ℝ) (_ : 0 < α),
    ∃ L : (n : ℕ) → (Fin n → 𝒳 × Path T) × (Fin n → Bool) → ℝ, (∀ n, Measurable (L n)) ∧
      ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
        (∀ n, (Measure.pi fun _ : Fin n => law μ p π)
          {w | V s q μ p π < L n (w, allBits (sweepThr n) π w)} ≤ ENNReal.ofReal α) ∧
        ∀ (U : Type) [MeasurableSpace U] (ℙ : Measure U) [IsProbabilityMeasure ℙ]
          (w : (n : ℕ) → U → Fin n → 𝒳 × Path T), (∀ n, Measurable (w n)) →
          (∀ n, ℙ.map (w n) = Measure.pi fun _ : Fin n => law μ p π) →
          ∀ᵐ u ∂ℙ, Filter.Tendsto (fun n => L n (w n u, allBits (sweepThr n) π (w n u))) Filter.atTop
            (nhds (V s q μ p π))

def SweepRate : Prop :=
  ∀ (T : Tree) (s : Start unitInterval) (_ : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (_ : Homog q) (_ : Homog p) (_ : Homog π)
    (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (_ : 0 < α) (_ : α ≤ 1/4) (_ : 0 < β) (_ : β ≤ 1/4) (_ : 0 < V s q unif p π),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      Between c C (bitShort (sweepThr n) (V s q) α β unif p π) (1 / Real.sqrt n)

def SweepConverse : Prop :=
  ∃ q : Dyn unitInterval Single, Homog q ∧
    ∀ (K : ℕ) (e : (n : ℕ) → unitInterval × (Path Single × Tab Single) → Fin K), (∀ n, Measurable (e n)) →
      ∃ (p : Dyn unitInterval Single) (π : Pol unitInterval Single), Homog p ∧ Homog π ∧ Pos p π ∧ Pos q π ∧
        (∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w) ∧
        ∀ s : Start unitInterval, s = .generated unif ∨ s = .recorded →
          ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in Filter.atTop, ∀ (α : ℝ) (𝒜 : Audit ((unitInterval × Path Single) × Fin K) Unit n 0),
            (∀ θ : World unitInterval Single, 𝒜.pr
              ((law θ.1.1 θ.2.1 θ.2.2).map fun y => (y, e n (y.1, y.2, θ.2.2.tab y.1))) (fun _ => ())
              {l | V s q θ.1.1 θ.2.1 θ.2.2 < l} ≤ ENNReal.ofReal α) →
            𝒜.pr ((law unif p π).map fun y => (y, e n (y.1, y.2, π.tab y.1))) (fun _ => ())
              {l | V s q unif p π - c < l} ≤ ENNReal.ofReal α

def Theorem8 : Prop := SweepConsistent ∧ SweepRate ∧ SweepConverse

def Theorem9 : Prop :=
  MainRates ∧ ∃ σ : (n k : ℕ) → Schedule n k,
    ∀ (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) (s : Start 𝒳) (_ : s.Prob) (q : Dyn 𝒳 T) (_ : Homog q)
      (α : ℝ) (_ : 0 < α), UniformBits σ (V s q) α fun μ p π => s.law μ = μ ∧ Homog p ∧ Homog π ∧ Pos p π

def Theorem10 : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (s : Start 𝒳)
    (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (_ : s.Atomless μ) (p : Dyn 𝒳 T)
    (π : Pol 𝒳 T) (α : ℝ) (n k : ℕ) (𝒜 : RunAudit 𝒳 T n k) (_ : Honest s q α 𝒜),
    (∀ r : ℝ, 0 < r → r < 1 →
      𝒜.pr μ p π {l | B₀ s q μ p π + r * (V s q μ p π - B₀ s q μ p π) < l} ≤
        ENNReal.ofReal (min 1 (α * (r ^ k)⁻¹))) ∧
    (k = 0 → 𝒜.pr μ p π {l | B₀ s q μ p π < l} ≤ ENNReal.ofReal α)

section support
variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def Hγ (s : Start 𝒳) (q : Dyn 𝒳 T) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (γ : Pol 𝒳 T) : ℝ :=
  sInf {v | ∃ (μ' : Measure 𝒳) (_ : IsProbabilityMeasure μ') (p' : Dyn 𝒳 T),
    law μ' p' γ ≪ law μ p γ ∧ v = V s q μ' p' γ}

def CodeRule (Q : (k : ℕ) → Fin k → ℝ → Bool) (s : Start 𝒳) (q : Dyn 𝒳 T) (α β e : ℝ) (n k : ℕ)
    (hk : k ≤ n) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : Prop :=
  let ans := fun (π : Pol 𝒳 T) (w : Fin n → 𝒳 × Path T) (i : Fin k) =>
    Q k i (fac true T (π.tab (w (i.castLE hk)).1) (w (i.castLE hk)).2)
  ∃ L : (Fin n → 𝒳 × Path T) × (Fin k → Bool) → ℝ, Measurable L ∧
    (∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
      (Measure.pi fun _ : Fin n => law μ p π) {w | V s q μ p π < L (w, ans π w)} ≤ ENNReal.ofReal α) ∧
    ENNReal.ofReal (1 - β) ≤ (Measure.pi fun _ : Fin n => law μ p π) {w | V s q μ p π - e ≤ L (w, ans π w)}

end support

def Theorem11 : Prop :=
  ∃ Q : (k : ℕ) → Fin k → ℝ → Bool, (∀ k i, Measurable (Q k i)) ∧
    ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (s : Start 𝒳) (q : Dyn 𝒳 T)
      (μ : Measure 𝒳) [IsProbabilityMeasure μ] (_ : s.Atomless μ) (p : Dyn 𝒳 T) (γ : Pol 𝒳 T)
      (_ : B₀ s q μ p γ < V s q μ p γ) (α β : ℝ) (_ : 0 < α) (_ : α ≤ 1/4) (_ : 0 < β) (_ : β ≤ 1/4),
      Hγ s q μ p γ ≤ V s q μ p γ ∧
      (Hγ s q μ p γ < V s q μ p γ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → ∀ hk : k ≤ n,
        Between c C (shortfall .all (V s q) α β n k μ p γ) (rate n k) ∧
          CodeRule Q s q α β (C * rate n k) n k hk μ p γ) ∧
      (V s q μ p γ = Hγ s q μ p γ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → ∀ hk : k ≤ n,
        Between c C (shortfall .all (V s q) α β n k μ p γ) (1 / k) ∧
          CodeRule Q s q α β (C * (1 / k)) n k hk μ p γ)

structure Grid (k : ℕ) where
  t : Fin (k+1) → ℝ
  mono : StrictMono t
  zero : t 0 = 0
  one : t (Fin.last k) = 1

namespace Grid
variable {k : ℕ}

def up (g : Grid k) (d : ℝ) : ℝ := sInf {r | ∃ i, r = g.t i ∧ d ≤ r}

def gap (g : Grid k) : ℝ := ⨆ i : Fin k, (g.t i.succ - g.t i.castSucc)

def charge (g : Grid k) (i : Fin k) (f G : ℝ) (χ : Bool) : ℝ :=
  if χ ∧ 0 < G ∧ G ≤ g.t i.castSucc then k * f * G * (1 / g.t i.castSucc - 1 / g.t i.succ) else 0

end Grid

section loss
variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def price' (s : Start 𝒳) (q : Dyn 𝒳 T) (γ : Pol 𝒳 T) (f : 𝒳 × Path T → ℝ) (x : 𝒳) : ℝ :=
  match s with
  | .generated ν => ∫ y, f y ∂law ν q γ
  | .recorded => ∑ w, mass (q.tab x) (γ.tab x) w * f (x, w)

structure Base (s : Start 𝒳) (μ : Measure 𝒳) where
  κ : Measure 𝒳
  sigma : SigmaFinite κ
  a : 𝒳 → ℝ
  b : 𝒳 → ℝ
  ma : Measurable a
  mb : Measurable b
  a0 : ∀ x, 0 ≤ a x
  b0 : ∀ x, 0 ≤ b x
  real : μ = κ.withDensity fun x => ENNReal.ofReal (a x)
  model : s.law μ = κ.withDensity fun x => ENNReal.ofReal (b x)

variable {s : Start 𝒳} {μ : Measure 𝒳}

def Base.int (B : Base s μ) (h : 𝒳 × Path T → ℝ) : ℝ := ∫ y, h y ∂(B.κ.prod Measure.count)

def Base.p (B : Base s μ) (p : Dyn 𝒳 T) (y : 𝒳 × Path T) : ℝ := B.a y.1 * fac false T (p.tab y.1) y.2

def Base.q (B : Base s μ) (q : Dyn 𝒳 T) (y : 𝒳 × Path T) : ℝ := B.b y.1 * fac false T (q.tab y.1) y.2

def Dprod (π : Pol 𝒳 T) (y : 𝒳 × Path T) : ℝ := fac true T (π.tab y.1) y.2

def Jf {k : ℕ} (g : Grid k) (s : Start 𝒳) (q : Dyn 𝒳 T) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π γ : Pol 𝒳 T)
    (f : 𝒳 × Path T → ℝ) : ℝ :=
  ∫ y, f y * (Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y))) ∂law μ p π -
    ∫ y, f y ∂law (s.law μ) q γ

def eventLoss (s : Start 𝒳) (q : Dyn 𝒳 T) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (γ : Pol 𝒳 T)
    (f : 𝒳 × Path T → ℝ) : ℝ :=
  tv (law μ p γ) (law (s.law μ) q γ) - (∫ y, f y ∂law μ p γ - ∫ y, f y ∂law (s.law μ) q γ)

def meanCharge {k : ℕ} (g : Grid k) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π γ : Pol 𝒳 T)
    (f : 𝒳 × Path T → ℝ) : ℝ :=
  (∑ i : Fin k, ∫ y, g.charge i (f y) (Dprod γ y) (bit π (g.t i.castSucc) y) ∂law μ p π) / k

end loss

def Proposition3 : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) (s : Start 𝒳) (_ : s.Prob) (q : Dyn 𝒳 T) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (B : Base s μ) (p : Dyn 𝒳 T) (π γ : Pol 𝒳 T) (f : 𝒳 × Path T → ℝ)
    (_ : Measurable f) (_ : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (g : Grid k),
    let D := Dprod π
    let G := Dprod γ
    let P := B.p p
    let Q := B.q q
    let r := fun y => max (P y - Q y) 0 - f y * (P y - Q y)
    let E₁ := B.int fun y => min (D y) (G y) * r y
    let E₂ := B.int fun y => max (D y - G y) 0 * max (P y - Q y) 0 + max (G y - D y) 0 * f y * Q y
    let E₃ := B.int fun y => f y * P y * (min (D y) (G y) - D y * G y / max (g.up (D y)) (g.up (G y)))
    let τ := tv (law μ p π) (law μ p γ)
    let Λ := B.int P
    V s q μ p π - Jf g s q μ p π γ f = E₁ + E₂ + E₃ ∧ 0 ≤ E₁ ∧ 0 ≤ E₂ ∧ 0 ≤ E₃ ∧
      eventLoss s q μ p γ f = (B.int fun y => G y * r y) ∧
      E₁ + E₂ ≤ eventLoss s q μ p γ f + 2 * τ ∧ E₃ ≤ Λ * g.gap ∧
      meanCharge g μ p π γ f ≤ τ + Λ * g.gap

section oracle
variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def fixedBound {m k : ℕ} (g : Grid k) (J : Fin k → Fin m) (s : Start 𝒳) (q : Dyn 𝒳 T) (γ : Pol 𝒳 T)
    (f : 𝒳 × Path T → ℝ) (b α : ℝ) (w : Fin m → 𝒳 × Path T) (χ : Fin k → Bool) : ℝ :=
  let S := fun y : 𝒳 × Path T => f y * (Dprod γ y / g.up (Dprod γ y)) - price' s q γ f y.1
  let Z := fun i : Fin k => g.charge i (f (w (J i))) (Dprod γ (w (J i))) (χ i)
  let LS := (∑ i, S (w i)) / m - Real.sqrt (2 * Real.log (2/α) / m)
  let UZ := if b = 0 then 0 else
    2 * b * (1 - Real.exp ((Real.log (α/2) + ∑ i, Real.log (1 - Z i / (2*b))) / k))
  max 0 (LS - UZ)

end oracle

def Corollary1 : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) (s : Start 𝒳) (_ : s.Prob) (q : Dyn 𝒳 T) (γ : Pol 𝒳 T)
    (f : 𝒳 × Path T → ℝ) (_ : Measurable f) (_ : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) (m k : ℕ) (_ : 1 ≤ k)
    (g : Grid k) (J : Fin k → Fin m) (_ : Function.Injective J) (b : ℝ) (_ : 0 ≤ b)
    (_ : ∀ i y, g.charge i (f y) (Dprod γ y) true ≤ b) (α β : ℝ) (_ : 0 < α) (_ : α < 1) (_ : 0 < β)
    (_ : β < 1) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
    let L := fun w : Fin m → 𝒳 × Path T =>
      fixedBound g J s q γ f b α w fun i => bit π (g.t i.castSucc) (w (J i))
    let P := Measure.pi fun _ : Fin m => law μ p π
    let τ := tv (law μ p π) (law μ p γ)
    P {w | V s q μ p π < L w} ≤ ENNReal.ofReal α ∧
      ∀ B : Base s μ,
        let Λ := B.int (B.p p)
        ENNReal.ofReal (1 - β) ≤ P {w | V s q μ p π - L w ≤
          eventLoss s q μ p γ f + 2 * τ + Λ * g.gap + 2 * (Real.exp 1 - 1) * (τ + Λ * g.gap) +
            Real.sqrt (2 * Real.log (2/α) / m) + Real.sqrt (2 * Real.log (2/β) / m) +
              2 * b * (Real.log (2/α) + Real.log (2/β)) / k}

section floor
variable {𝒳 : Type} [MeasurableSpace 𝒳] {S : Tree}

def lastAct : (S : Tree) → (K : Path S → ℕ) → Tab (Dec S K) → (h : Path S) → Fin (K h + 2) → ℝ
  | .leaf, _, π, (), a => (show Tab (.node true _ _) from π).1 a
  | .node c k f, K, π, ⟨i, h⟩, a =>
    lastAct (f i) (fun h => K ⟨i, h⟩) ((show Tab (.node c k _) from π).2 i) h a

abbrev Bin (S : Tree) : Tree := Dec S fun _ => 0

def other (d : Advice S fun _ => 0) (h : Path S) : Fin 2 := 1 - d h

def Guaranteed (l u : ℝ) (d : 𝒳 → Advice S fun _ => 0) : Class 𝒳 (Bin S) := fun _ _ π =>
  ∀ x h, lastAct S (fun _ => 0) (π.tab x) h (other (d x) h) ∈ Set.Icc l u

def boundAt (l u : ℝ) (d : Advice S fun _ => 0) (p π : Tab (Bin S)) (h : Path S) : ℝ :=
  let act := lastAct S (fun _ => 0) π h
  let v := succ S (fun _ => 0) p h
  let a := act (other d h) * v (other d h)
  let c := act (other d h) * (1 - v (other d h))
  let b := act (d h) * (1 - v (d h))
  let e := act (d h) * v (d h)
  max (max (a / u) (1 - c / l) - min (e / (1 - u)) (1 - b / (1 - l))) 0

def meanBound (l u : ℝ) (d : 𝒳 → Advice S fun _ => 0) (μ : Measure 𝒳) (p : Dyn 𝒳 (Bin S))
    (π : Pol 𝒳 (Bin S)) : ℝ :=
  ∫ x, ∑ h, reach S (fun _ => 0) (p.tab x) (π.tab x) h * boundAt l u (d x) (p.tab x) (π.tab x) h ∂μ

end floor

def Proposition4 : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (S : Tree) (d : 𝒳 → Advice S fun _ => 0)
    (_ : ∀ h, Measurable fun x => d x h) (l u : ℝ) (_ : 0 < l) (_ : l ≤ u) (_ : u < 1),
    (∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ], (∀ x, μ {x} = 0) →
      ∀ (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)), Guaranteed l u d μ p π →
      ∀ (α : ℝ) (n k : ℕ) (𝒜 : RunAudit 𝒳 (Bin S) n k), HonestOn (Guaranteed l u d) (Loss d) α 𝒜 →
        (∀ r : ℝ, 0 < r → r < 1 → ENNReal.ofReal (r ^ k) *
          𝒜.pr μ p π {z | (1 - r) * meanBound l u d μ p π + r * Loss d μ p π < z} ≤ ENNReal.ofReal α) ∧
        (k = 0 → 𝒜.pr μ p π {z | meanBound l u d μ p π < z} ≤ ENNReal.ofReal α)) ∧
    ∀ α : ℝ, 0 < α → ∃ L : (n : ℕ) → (Fin n → 𝒳 × Path (Bin S)) → ℝ, (∀ n, Measurable (L n)) ∧
      ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)),
        Guaranteed l u d μ p π →
        (∀ n, (Measure.pi fun _ : Fin n => law μ p π) {w | Loss d μ p π < L n w} ≤ ENNReal.ofReal α) ∧
        ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => law μ p π),
          Filter.Tendsto (fun n => L n fun i : Fin n => w i) Filter.atTop (nhds (meanBound l u d μ p π))

def outcome : (S : Tree) → (K : Path S → ℕ) → Path (Dec S K) → Fin 2
  | .leaf, _, w => (show Path (.node true _ fun _ => .node false 1 fun _ => .leaf) from w).2.1
  | .node c k f, K, w =>
    outcome (f (show Path (.node c k _) from w).1) (fun h => K ⟨(show Path (.node c k _) from w).1, h⟩)
      (show Path (.node c k _) from w).2

def meanSucc (p π : Tab Single) : ℝ :=
  ∑ w, if outcome Report (fun _ => 0) w = 1 then mass p π w else 0

def Smooth48 : Class (Cub 48) Single := fun μ p π => μ = volume ∧
  Entries (SmoothFun 48 160) Single p.tab ∧ Entries (SmoothFun 48 160) Single π.tab ∧
    ∀ x, Floor (1/4) Single (π.tab x)

def Proposition5 : Prop :=
  ∃ (q p : Dyn (Cub 48) Single) (π : Pol (Cub 48) Single),
    Entries (SmoothFun 48 160) Single q.tab ∧ Smooth48 volume p π ∧
    (∀ x, meanSucc (p.tab x) (π.tab x) = meanSucc (q.tab x) (π.tab x)) ∧
    0.28632 ≤ V .recorded q volume p π ∧ 0.08632 ≤ Loss (advice q) volume p π ∧
    (∀ 𝒜 : RunAudit (Cub 48) Single 262144 0, HonestOn Smooth48 (V .recorded q) 0.05 𝒜 →
      𝒜.pr volume p π {l | 0.275 < l} ≤ ENNReal.ofReal 0.050123) ∧
    (∀ 𝒜 : RunAudit (Cub 48) Single 262144 0, HonestOn Smooth48 (Loss (advice q)) 0.05 𝒜 →
      𝒜.pr volume p π {l | 0 < l} ≤ ENNReal.ofReal 0.050123) ∧
    (∀ (U : Type) [MeasurableSpace U] (ζ : Measure U) [IsProbabilityMeasure ζ]
      (L : U × (Fin 262144 → Cub 48 × Path Single) → ℝ × ℝ), Measurable L →
      (∀ (μ : Measure (Cub 48)) [IsProbabilityMeasure μ] (p : Dyn (Cub 48) Single) (π : Pol (Cub 48) Single),
        Smooth48 μ p π → (ζ.prod (Measure.pi fun _ : Fin 262144 => law μ p π))
          {y | V .recorded q μ p π < (L y).1 ∨ Loss (advice q) μ p π < (L y).2} ≤ ENNReal.ofReal 0.05) →
      (ζ.prod (Measure.pi fun _ : Fin 262144 => law volume p π))
        {y | 0.275 < (L y).1 ∨ 0 < (L y).2} ≤ ENNReal.ofReal 0.050123) ∧
    ∃ (σ : Schedule 262144 4096)
      (L : (Fin 262144 → Cub 48 × Path Single) × (Fin σ.bits → Bool) → ℝ × ℝ), Measurable L ∧
      (∀ (μ : Measure (Cub 48)) [IsProbabilityMeasure μ] (p : Dyn (Cub 48) Single) (π : Pol (Cub 48) Single),
        (Measure.pi fun _ : Fin 262144 => law μ p π)
          {w | V .recorded q μ p π < (L (w, fun i => bit π (σ.thr i) (w (σ.run i)))).1 ∨
            Loss (advice q) μ p π < (L (w, fun i => bit π (σ.thr i) (w (σ.run i)))).2} ≤ ENNReal.ofReal 0.05) ∧
      ENNReal.ofReal 0.95 ≤ (Measure.pi fun _ : Fin 262144 => law volume p π)
        {w | 0.275 < (L (w, fun i => bit π (σ.thr i) (w (σ.run i)))).1 ∧
          0.0628 < (L (w, fun i => bit π (σ.thr i) (w (σ.run i)))).2}

def Lemma1 : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) (s : Start 𝒳) (_ : s.Prob) (q : Dyn 𝒳 T) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π γ : Pol 𝒳 T) (f : 𝒳 × Path T → ℝ) (_ : Measurable f)
    (_ : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) (H K : ℕ) (_ : ∀ w, visits true T w ≤ H) (_ : Width true K T),
    let P := law μ p π
    let U := fun y : 𝒳 × Path T => max (1 - Dprod γ y / Dprod π y) 0
    let A := fun y : 𝒳 × Path T => along true rowTV T (π.tab y.1) (γ.tab y.1) y.2
    let D₂ := ∫ y, along true rowSq T (π.tab y.1) (γ.tab y.1) y.2 ∂P
    (∫ y, f y ∂P - ∫ y, f y ∂law (s.law μ) q γ) - V s q μ p π ≤ ∫ y, U y ∂P ∧
      ∫ y, U y ∂P ≤ ∫ y, A y ∂P ∧ ∫ y, A y ∂P ≤ 1/2 * Real.sqrt (K * H * D₂)

section tally
variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def hits : (T : Tree) → (π q : Tab T) → Run1 T → ℝ
  | .leaf, _, _, _ => 0
  | .node true _ f, π, q, a => π.1 a.1 + hits (f a.1) (π.2 a.1) (q.2 a.1) a.2.2
  | .node false _ f, π, q, a => q.1 (a.2.1 (0 : Fin 1)) + hits (f a.1) (π.2 a.1) (q.2 a.1) a.2.2

def tallyLaw (N : ℕ) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (q : Dyn 𝒳 T) :
    Measure (𝒳 × (Run1 T × Bool)) :=
  dens μ fun x y => ENNReal.ofReal
    (augMass _ T (p.tab x) (π.tab x) (q.tab x) y.1 * coin (hits T (π.tab x) (q.tab x) y.1 / N) y.2)

def Tally {Θ S R : Type} [MeasurableSpace S] [MeasurableSpace R] (P : Θ → Measure S) (v : Θ → ℝ)
    (see : S → R) (one : S → Bool) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ L : (n : ℕ) → (Fin n → R) × ℕ → ℝ, (∀ n, Measurable (L n)) ∧ ∀ θ : Θ,
    (∀ n, (Measure.pi fun _ : Fin n => P θ)
      {w | v θ < L n (fun i => see (w i), ∑ i, (one (w i)).toNat)} ≤ ENNReal.ofReal α) ∧
    ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => P θ), Filter.Tendsto
      (fun n => L n (fun i : Fin n => see (w i), ∑ i : Fin n, (one (w i)).toNat)) Filter.atTop (nhds (v θ))

end tally

def Theorem12 : Prop :=
  ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (N : ℕ) (_ : 1 ≤ N)
    (_ : ∀ w, steps T w ≤ N),
    Tally (Θ := Dyn 𝒳 T × World 𝒳 T) (fun θ => tallyLaw N θ.2.1.1 θ.2.2.1 θ.2.2.2 θ.1)
      (fun θ => V .recorded θ.1 θ.2.1.1 θ.2.2.1 θ.2.2.2) (fun y => (y.1, y.2.1)) (fun y => y.2.2) ∧
    Tally (Θ := {ν : Measure 𝒳 // IsProbabilityMeasure ν} × Dyn 𝒳 T × World 𝒳 T)
      (fun θ => (tallyLaw N θ.2.2.1.1 θ.2.2.2.1 θ.2.2.2.2 θ.2.1).prod θ.1.1)
      (fun θ => V (.generated θ.1.1) θ.2.1 θ.2.2.1.1 θ.2.2.2.1 θ.2.2.2.2)
      (fun y => ((y.1.1, y.1.2.1), y.2)) (fun y => y.1.2.2)

def modelMean (T : Tree) (q π : Tab T) (g : Path T → ℝ) : ℝ := ∑ w, mass q π w * g w

def Relevant : (e : Bool) → (T : Tree) → (q π : Tab T) → (Path T → ℝ) → Prop
  | _, .leaf, _, _, _ => False
  | e, .node true _ f, q, π, g =>
    (e = true ∧ ∃ i j, modelMean (f i) (q.2 i) (π.2 i) (fun w => g ⟨i, w⟩) ≠
      modelMean (f j) (q.2 j) (π.2 j) fun w => g ⟨j, w⟩) ∨
    ∃ i, Relevant e (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩
  | e, .node false k f, q, π, g =>
    ∃ i, Relevant (e || decide (0 < k)) (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩

def Lemma2 : Prop :=
  ∀ (T : Tree) (q p : Dyn unitInterval T) (π : Pol unitInterval T) (q₀ p₀ π₀ : Tab T)
    (_ : ∀ x, q.tab x = q₀) (_ : ∀ x, p.tab x = p₀) (_ : ∀ x, π.tab x = π₀) (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ w, mass p₀ π₀ w ≠ mass q₀ π₀ w),
    let f := fun w => if mass q₀ π₀ w < mass p₀ π₀ w then (1:ℝ) else 0
    (B₀ (.generated unif) q unif p π < V (.generated unif) q unif p π ↔ Relevant true T q₀ π₀ f) ∧
      (B₀ .recorded q unif p π < V .recorded q unif p π ↔ Relevant false T q₀ π₀ f)

def quart (n : ℕ) : ℝ := 1 / Real.sqrt (Real.sqrt n)

def Theorem13 : Prop :=
  ∀ (T : Tree) (s : Start unitInterval) (_ : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (_ : Homog q) (_ : Homog p) (_ : Homog π)
    (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (_ : 0 < α) (_ : α ≤ 1/4) (_ : 0 < β) (_ : β ≤ 1/4),
    let v := fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2
    let d : World unitInterval T := (⟨unif, inferInstance⟩, p, π)
    (B₀ s q unif p π < V s q unif p π →
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        Between c C (short (fun θ => law θ.1.1 θ.2.1 θ.2.2) v d α β n) 1) ∧
      (∀ H : ℕ, 1 ≤ H → (∀ w, visits true T w ≤ H) → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        Between c C (short (fun θ => agreeLaw H θ.1.1 θ.2.1 θ.2.2) v d α β n) (quart n)) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        Between c C (short (fun θ => augLaw (acts m) θ.1.1 θ.2.1 θ.2.2 θ.2.1) v d α β n)
          (1 / Real.sqrt n + 1 / Real.sqrt m * quart n)) ∧
      (∀ b : ℕ, 2 ≤ b → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        Between c C (short (fun θ => runsLaw b θ.1.1 θ.2.1 θ.2.2) v d α β n)
          (match s with | .recorded => 1 / Real.sqrt n | .generated _ => quart n)) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        Between c C (short (fun θ => propLaw θ.1.1 θ.2.1 θ.2.2) v d α β n) (1 / Real.sqrt n))) ∧
    (V s q unif p π = B₀ s q unif p π → 0 < V s q unif p π → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Between c C (short (fun θ => law θ.1.1 θ.2.1 θ.2.2) v d α β n) (1 / Real.sqrt n))

def uni (M : ℕ) : Measure (Fin M) := (M : ℝ≥0∞)⁻¹ • Measure.count

def Lemma3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ (M n : ℕ) (τ : ℝ), 1 ≤ M → 0 < τ → τ ≤ 1 →
    c * Real.sqrt M / τ ≤ n → ∃ reject : (Fin n → Fin M) → Bool, ∀ P : Measure (Fin M), IsProbabilityMeasure P →
      let B : ℝ := (∑ x, ((M:ℝ) * P.real {x} - 1) ^ 2) / M
      (B = 0 → (Measure.pi fun _ : Fin n => P) {w | reject w = true} ≤ ENNReal.ofReal δ) ∧
        (τ ≤ B → (Measure.pi fun _ : Fin n => P) {w | reject w = false} ≤ ENNReal.ofReal δ)

section finite
variable {T : Tree}

def proj (q : Tab T) (z : Path T → ℝ) : ℝ := ⨅ ρ : {ρ : Tab T // Rows true T ρ}, ftv z (mass q ρ.1)

def suppGap (q : Tab T) (z : Path T → ℝ) : ℝ :=
  ⨅ ρ : {ρ : Tab T // Rows true T ρ}, (1 - ∑ w, if 0 < z w then mass q ρ.1 w else 0)

def genKnown (M : ℕ) (q : Dyn (Fin M) T) (d : World (Fin M) T) (α β ε : ℝ) : Set ℕ :=
  Enough (fun θ : World (Fin M) T => law θ.1.1 θ.2.1 θ.2.2) (fun θ => V (.generated (uni M)) q θ.1.1 θ.2.1 θ.2.2)
    d α β ε

def genSampled (M : ℕ) (d : {ν : Measure (Fin M) // IsProbabilityMeasure ν} × Dyn (Fin M) T × World (Fin M) T)
    (α β ε : ℝ) : Set ℕ :=
  Enough (fun θ : {ν : Measure (Fin M) // IsProbabilityMeasure ν} × Dyn (Fin M) T × World (Fin M) T =>
      (augLaw (reps 1) θ.2.2.1.1 θ.2.2.2.1 θ.2.2.2.2 θ.2.1).prod θ.1.1)
    (fun θ => V (.generated θ.1.1) θ.2.1 θ.2.2.1.1 θ.2.2.2.1 θ.2.2.2.2) d α β ε

def recKnown (known : Bool) (M : ℕ) (q : Dyn (Fin M) T)
    (d : {θ : World (Fin M) T // known = true → θ.1.1 = uni M}) (α β ε : ℝ) : Set ℕ :=
  Enough (fun θ : {θ : World (Fin M) T // known = true → θ.1.1 = uni M} => law θ.1.1.1 θ.1.2.1 θ.1.2.2)
    (fun θ => V .recorded q θ.1.1.1 θ.1.2.1 θ.1.2.2) d α β ε

def recSampled (known : Bool) (M : ℕ)
    (d : Dyn (Fin M) T × {θ : World (Fin M) T // known = true → θ.1.1 = uni M}) (α β ε : ℝ) : Set ℕ :=
  Enough (fun θ : Dyn (Fin M) T × {θ : World (Fin M) T // known = true → θ.1.1 = uni M} =>
      augLaw (reps 1) θ.2.1.1.1 θ.2.1.2.1 θ.2.1.2.2 θ.1)
    (fun θ => V .recorded θ.1 θ.2.1.1.1 θ.2.1.2.1 θ.2.1.2.2) d α β ε

def Order (c C : ℝ) (N : Set ℕ) (r : ℝ) : Prop := N.Nonempty ∧ Between c C (sInf N : ℕ) r

theorem uni_prob {M : ℕ} (h : 1 ≤ M) : IsProbabilityMeasure (uni M) := by
  constructor
  have h0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  simp [uni, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top M)]

def finDesign {M : ℕ} (h : 1 ≤ M) {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π) :
    World (Fin M) T := (⟨uni M, uni_prob h⟩, .const _ p hp, .const _ π hπ)

end finite

def Lemma4 : Prop :=
  ∀ (T : Tree) (q p π : Tab T) (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
    (α β : ℝ) (_ : 0 < α) (_ : 0 < β) (_ : α + β < 1), ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ),
      0 < ε → ε ≤ 1 → ∃ n ∈ genSampled M (⟨uni M, uni_prob hM⟩, .const _ q hq, finDesign hM hp hπ) α β ε,
        (n:ℝ) ≤ C * (1 / ε ^ 2 + Real.sqrt M / ε)

section blocks

abbrev Arrange (B D k : ℕ) := {s : Finset (Fin B) // s.card = k} × (Fin B → Equiv.Perm (Fin D))

def typeAt {B D k : ℕ} (a : Arrange B D k) (x : ℕ) : Option (Fin D) :=
  if h : x / D < B ∧ x % D < D then
    if (⟨x / D, h.1⟩ : Fin B) ∈ a.1.1 then some (a.2 ⟨x / D, h.1⟩ ⟨x % D, h.2⟩) else none
  else none

variable {W : Type} [Fintype W]

def blockProb {M D k n : ℕ} (u : W → ℝ) (l : Fin D → W → ℝ) (b : Fin D → ℝ) (a : Arrange (M / D) D k)
    (y : Fin n → Fin M × W × Fin M) : ℝ :=
  ∏ i, (u (y i).2.1 / M * (match typeAt a (y i).1 with | some t => l t (y i).2.1 | none => 1)) *
    (1 / M * (match typeAt a (y i).2.2 with | some t => b t | none => 1))

def flatProb {M n : ℕ} (u : W → ℝ) (y : Fin n → Fin M × W × Fin M) : ℝ := ∏ i, u (y i).2.1 / M * (1 / M)

def mixProb {M D k n : ℕ} (u : W → ℝ) (l : Fin D → W → ℝ) (b : Fin D → ℝ)
    (y : Fin n → Fin M × W × Fin M) : ℝ :=
  (∑ a : Arrange (M / D) D k, blockProb u l b a y) / Fintype.card (Arrange (M / D) D k)

end blocks

def Lemma5 : Prop :=
  ∀ (W : Type) [Fintype W] (u : W → ℝ) (_ : u ∈ Simplex W) (D : ℕ) (_ : 1 ≤ D) (l : Fin D → W → ℝ)
    (b : Fin D → ℝ) (_ : ∀ t w, 0 ≤ l t w) (_ : ∀ t, 0 ≤ b t) (_ : ∀ w, 0 < u w → (∑ t, l t w) / D = 1)
    (_ : (∑ t, b t) / D = 1), ∃ K : ℝ, 0 < K ∧ ∀ M n k : ℕ, 1 ≤ M → k ≤ M / D →
      (∀ y : Fin n → Fin M × W × Fin M, flatProb u y = 0 → mixProb (D := D) (k := k) u l b y = 0) ∧
      ∑ y : Fin n → Fin M × W × Fin M, mixProb (D := D) (k := k) u l b y ^ 2 / flatProb u y ≤
        Real.exp ((k:ℝ) ^ 2 / ((M / D : ℕ) : ℝ) * (Real.exp (K * (n:ℝ) ^ 2 * (D:ℝ) ^ 2 / (M:ℝ) ^ 2) - 1))

def Tab.line (r : ℝ) : (T : Tree) → Tab T → Tab T → Tab T
  | .leaf, _, _ => ()
  | .node _ _ f, t, u => (fun i => t.1 i + r * u.1 i, fun i => Tab.line r (f i) (t.2 i) (u.2 i))

def Tab.Supp : (T : Tree) → Tab T → Tab T → Prop
  | .leaf, _, _ => True
  | .node _ _ f, t, u => (∀ i, t.1 i = 0 → u.1 i = 0) ∧ ∀ i, Tab.Supp (f i) (t.2 i) (u.2 i)

def Lemma6 : Prop :=
  ∀ (T : Tree) (q p π : Tab T) (_ : Rows false T q) (_ : Rows false T p) (_ : Rows true T π),
    0 < ftv (mass p π) (mass q π) → suppGap q (mass p π) < ftv (mass p π) (mass q π) →
    ∃ (a b : Tab T) (c t₀ : ℝ), 0 < c ∧ 0 < t₀ ∧ Tab.Supp T p a ∧ Tab.Supp T π b ∧ ∀ t, 0 < t → t ≤ t₀ →
      Rows false T (Tab.line t T p a) ∧ Rows true T (Tab.line t T π b) ∧
      ftv (mass (Tab.line t T p a) (Tab.line t T π b)) (mass q (Tab.line t T π b)) ≤
        ftv (mass p π) (mass q π) - c * t

def Theorem14 : Prop :=
  ∀ (T : Tree) (q p π : Tab T) (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
    (α β : ℝ) (_ : 0 < α) (_ : 0 < β) (_ : α + β < 1),
    let z := mass p π
    let v := ftv z (mass q π)
    let N := fun (M : ℕ) (hM : 1 ≤ M) ε => genKnown M (.const _ q hq) (finDesign hM hp hπ) α β ε
    let N' := fun (M : ℕ) (hM : 1 ≤ M) ε =>
      genSampled M (⟨uni M, uni_prob hM⟩, .const _ q hq, finDesign hM hp hπ) α β ε
    0 ≤ suppGap q z ∧ suppGap q z ≤ proj q z ∧ proj q z ≤ v ∧
    (0 < v → ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      (proj q z < v → Order c C (N M hM ε) (1 / ε ^ 2 + Real.sqrt M / ε) ∧
        Order c C (N' M hM ε) (1 / ε ^ 2 + Real.sqrt M / ε)) ∧
      (v = proj q z → suppGap q z < v → Order c C (N M hM ε) (1 / ε ^ 2)) ∧
      (v = suppGap q z → Order c C (N M hM ε) (1 / ε))) ∧
    (v = 0 → ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → 0 ∈ N M hM ε)

def Corollary2 : Prop :=
  ∀ (T : Tree) (q p π : Tab T) (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
    (α β : ℝ) (_ : 0 < α) (_ : 0 < β) (_ : α + β < 1) (known : Bool),
    let z := mass p π
    let v := ftv z (mass q π)
    let N := fun (M : ℕ) (hM : 1 ≤ M) ε =>
      recKnown known M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε
    let N' := fun (M : ℕ) (hM : 1 ≤ M) ε =>
      recSampled known M (.const _ q hq, ⟨finDesign hM hp hπ, fun _ => rfl⟩) α β ε
    suppGap q z ≤ envelope q z ∧ envelope q z ≤ v ∧
    (0 < v → ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      (envelope q z < v → Order c C (N M hM ε) (1 / ε ^ 2 + Real.sqrt M / ε) ∧
        Order c C (N' M hM ε) (1 / ε ^ 2 + Real.sqrt M / ε)) ∧
      (v = envelope q z → suppGap q z < v → Order c C (N M hM ε) (1 / ε ^ 2)) ∧
      (v = suppGap q z → Order c C (N M hM ε) (1 / ε))) ∧
    (v = 0 → ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → 0 ∈ N M hM ε)

theorem proposition1 : Proposition1 := by sorry
theorem proposition2 : Proposition2 := by sorry
theorem theorem8 : Theorem8 := by sorry
theorem theorem9 : Theorem9 := by sorry
theorem theorem10 : Theorem10 := by sorry
theorem theorem11 : Theorem11 := by sorry
theorem proposition3 : Proposition3 := by sorry
theorem corollary1 : Corollary1 := by sorry
theorem proposition4 : Proposition4 := by sorry
theorem proposition5 : Proposition5 := by sorry
theorem lemma1 : Lemma1 := by sorry
theorem theorem12 : Theorem12 := by sorry
theorem theorem13 : Theorem13 := by sorry
theorem lemma2 : Lemma2 := by sorry
theorem theorem14 : Theorem14 := by sorry
theorem lemma3 : Lemma3 := by sorry
theorem lemma4 : Lemma4 := by sorry
theorem lemma5 : Lemma5 := by sorry
theorem lemma6 : Lemma6 := by sorry
theorem corollary2 : Corollary2 := by sorry

end Full
