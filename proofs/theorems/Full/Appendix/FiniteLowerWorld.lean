import Full.Appendix.Procedures
import Full.Appendix.Runs

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree} {M : ℕ}

theorem tl_int_uni (M : ℕ) (f : Fin M → ℝ) : ∫ x, f x ∂(uni M) = (∑ x, f x) / M := by
  unfold uni
  rw [integral_smul_measure, integral_count]
  simp [div_eq_inv_mul]

theorem tl_uni_fin (hM : 1 ≤ M) (f : Fin M → ℝ) : Integrable f (uni M) := by
  haveI := uni_prob hM
  exact Integrable.of_finite

theorem tl_int_law (hM : 1 ≤ M) {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (g : Fin M × Path T → ℝ) :
    ∫ y, g y ∂(law (uni M) (.const _ p hp) (.const _ π hπ)) = (∑ x, ∑ w, mass p π w * g (x, w)) / M := by
  haveI := uni_prob hM
  rw [law_eq]
  have := dens_integral (uni M) (z := fun _ w => mass p π w) (fun w => measurable_const) (fun _ w => mass_nonneg hp hπ w)
    (fun _ => mass_sum _ _ _ hp hπ) (g := g) (Measurable.of_discrete) (b := ∑ y, |g y|)
    (fun y => Finset.single_le_sum (fun y _ => abs_nonneg (g y)) (Finset.mem_univ y))
  exact this.trans (tl_int_uni M _)

def tl_world (s : Fin M → ℝ) (hs : IsProbabilityMeasure ((uni M).withDensity fun x => ENNReal.ofReal (s x)))
    (p π : Fin M → Tab T) (hp : ∀ x, Rows false T (p x)) (hπ : ∀ x, Rows true T (π x)) : World (Fin M) T :=
  (⟨_, hs⟩, ⟨p, .of_discrete, hp⟩, ⟨π, .of_discrete, hπ⟩)

theorem tl_start_prob (hM : 1 ≤ M) {s : Fin M → ℝ} (s0 : ∀ x, 0 ≤ s x) (hs : ∑ x, s x = M) :
    IsProbabilityMeasure ((uni M).withDensity fun x => ENNReal.ofReal (s x)) := by
  constructor
  have M0 : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (tl_uni_fin hM s) (.of_forall s0),
    tl_int_uni, hs, div_self M0, ENNReal.ofReal_one]

variable {s : Fin M → ℝ} {hs : IsProbabilityMeasure ((uni M).withDensity fun x => ENNReal.ofReal (s x))}
  {p π : Fin M → Tab T} {hp : ∀ x, Rows false T (p x)} {hπ : ∀ x, Rows true T (π x)}

theorem tl_world_V (hM : 1 ≤ M) (s0 : ∀ x, 0 ≤ s x) (s1 : ∑ x, s x = M) {q : Tab T} (hq : Rows false T q) :
    V (.generated (uni M)) (.const _ q hq) (tl_world s hs p π hp hπ).1.1 (tl_world s hs p π hp hπ).2.1 (tl_world s hs p π hp hπ).2.2
      = (∑ x, ftv (fun w => s x * mass (p x) (π x) w) (mass q (π x))) / M := by
  haveI := uni_prob hM
  have M0 : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have e : uni M = (uni M).withDensity fun x => ENNReal.ofReal ((fun _ => (1:ℝ)) x) := by simp
  unfold V Start.law
  conv_lhs => rw [show (tl_world s hs p π hp hπ).1.1 = (uni M).withDensity fun x => ENNReal.ofReal (s x) from rfl]
  have key := tv_local (uni M) (s := s) (r := fun _ => 1) .of_discrete measurable_const s0 (fun _ => zero_le_one)
    (tl_uni_fin hM _) (tl_uni_fin hM _) (by rw [tl_int_uni, tl_int_uni, s1]; simp) (tl_world s hs p π hp hπ).2.1 (.const _ q hq)
    (tl_world s hs p π hp hπ).2.2 (tl_world s hs p π hp hπ).2.2
  rw [← e, tl_int_uni] at key
  simp only [one_mul] at key
  exact key

theorem tl_world_law (hM : 1 ≤ M) (s0 : ∀ x, 0 ≤ s x) {p₀ π₀ : Tab T} (hp₀ : Rows false T p₀) (hπ₀ : Rows true T π₀)
    {Λ : Fin M × Path T → ℝ} (h : ∀ x w, s x * mass (p x) (π x) w = mass p₀ π₀ w * Λ (x, w)) :
    law (tl_world s hs p π hp hπ).1.1 (tl_world s hs p π hp hπ).2.1 (tl_world s hs p π hp hπ).2.2
      = (law (uni M) (.const _ p₀ hp₀) (.const _ π₀ hπ₀)).withDensity fun y => ENNReal.ofReal (Λ y) := by
  haveI := uni_prob hM
  have key := law_dens (uni M) (s := s) .of_discrete s0 (tl_world s hs p π hp hπ).2.1 (tl_world s hs p π hp hπ).2.2
  refine key.trans ?_
  rw [law_eq]
  unfold dens
  rw [← withDensity_mul _ (Measurable.of_discrete) (Measurable.of_discrete)]
  congr 1
  funext y
  change ENNReal.ofReal (s y.1 * mass (p y.1) (π y.1) y.2) = ENNReal.ofReal (mass p₀ π₀ y.2) * ENNReal.ofReal (Λ y)
  rw [h, ENNReal.ofReal_mul (mass_nonneg hp₀ hπ₀ _)]

theorem tl_design_V (hM : 1 ≤ M) {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) :
    V (.generated (uni M)) (.const _ q hq) (finDesign hM hp hπ).1.1 (finDesign hM hp hπ).2.1 (finDesign hM hp hπ).2.2
      = ftv (mass p π) (mass q π) := by
  haveI := uni_prob hM
  have M0 : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have h1 : ∑ _x : Fin M, (1:ℝ) = M := by simp
  have key := tl_world_V (s := fun _ : Fin M => 1) (hs := tl_start_prob hM (fun _ => zero_le_one) h1) (p := fun _ => p)
    (π := fun _ => π) (hp := fun _ => hp) (hπ := fun _ => hπ) hM (fun _ => zero_le_one) h1 hq
  have e : (tl_world (fun _ : Fin M => (1:ℝ)) (tl_start_prob hM (fun _ => zero_le_one) h1) (fun _ => p) (fun _ => π)
      (fun _ => hp) fun _ => hπ).1.1 = uni M := by
    change (uni M).withDensity _ = _; simp
  rw [e] at key
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ M0]

def tl_Bad (hM : 1 ≤ M) {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) (δ e : ℝ) (n : ℕ)
    (U : Prop) : Prop :=
  ∃ (A : Type) (_ : MeasurableSpace A) (τ : Measure A) (_ : IsProbabilityMeasure τ) (θ : A → World (Fin M) T),
    (∀ a, V (.generated (uni M)) (.const _ q hq) (θ a).1.1 (θ a).2.1 (θ a).2.2 < ftv (mass p π) (mass q π) - e) ∧
    (U → ∀ a, (θ a).1.1 = uni M) ∧
    (∀ E : Set (Fin n → Fin M × Path T), MeasurableSet E →
      (Measure.pi fun _ : Fin n => law (uni M) (.const _ p hp) (.const _ π hπ)) E ≤
        ∫⁻ a, (Measure.pi fun _ : Fin n => law (θ a).1.1 (θ a).2.1 (θ a).2.2) E ∂τ + ENNReal.ofReal δ) ∧
    ∀ E : Set (Fin n → Fin M × Path T), MeasurableSet E →
      Measurable fun a => (Measure.pi fun _ : Fin n => law (θ a).1.1 (θ a).2.1 (θ a).2.2) E

variable {q p π : Tab T} {hq : Rows false T q} {hp : Rows false T p} {hπ : Rows true T π} {α β δ e : ℝ} {n : ℕ} {U : Prop}

theorem tl_bad_gen {hM : 1 ≤ M} (h : tl_Bad hM hq hp hπ δ e n U) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hsum : α + δ < 1 - β) :
    n ∉ genKnown M (.const _ q hq) (finDesign hM hp hπ) α β e := by
  obtain ⟨A, _, τ, _, θ, h1, _, h3, h4⟩ := h
  refine not_enough τ θ (fun θ => ?_) hδ hα hsum (fun a => ?_) h3 h4
  · haveI := θ.1.2; exact law_prob _ _ _
  · rw [tl_design_V]; exact h1 a

theorem tl_V_rec {𝒳 : Type} [MeasurableSpace 𝒳] (q : Dyn 𝒳 T) {μ ν : Measure 𝒳} (h : μ = ν) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    V .recorded q μ p π = V (.generated ν) q μ p π := by
  subst h; rfl

theorem tl_bad_rec (known : Bool) {hM : 1 ≤ M} (h : tl_Bad hM hq hp hπ δ e n U) (hU : U) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hsum : α + δ < 1 - β) : n ∉ recKnown known M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β e := by
  obtain ⟨A, _, τ, _, θ, h1, h2, h3, h4⟩ := h
  let θ' : A → {θ : World (Fin M) T // known = true → θ.1.1 = uni M} := fun a => ⟨θ a, fun _ => h2 hU a⟩
  unfold recKnown
  refine not_enough τ θ' (fun θ => ?_) hδ hα hsum (fun a => ?_) h3 h4
  · haveI := θ.1.1.2; exact law_prob _ _ _
  · have e1 := tl_V_rec (.const _ q hq) (show (finDesign hM hp hπ).1.1 = uni M from rfl) (finDesign hM hp hπ).2.1 (finDesign hM hp hπ).2.2
    have e2 := tl_V_rec (.const _ q hq) (h2 hU a) (θ a).2.1 (θ a).2.2
    exact lt_of_eq_of_lt e2 (lt_of_lt_of_eq (h1 a) (congrArg (· - e) ((e1.trans (tl_design_V hM hq hp hπ)).symm)))

end Full
