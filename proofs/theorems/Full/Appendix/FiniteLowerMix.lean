import Full.Appendix.FiniteLowerWorld

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def tl_unif (A : Type) [Fintype A] [MeasurableSpace A] : Measure A := (Fintype.card A : ℝ≥0∞)⁻¹ • Measure.count

theorem tl_unif_prob (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] : IsProbabilityMeasure (tl_unif A) := by
  constructor
  have h0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := A))
  rw [tl_unif, smul_apply, Measure.count_univ, smul_eq_mul]
  rw [ENat.card_eq_coe_fintype_card]
  simpa using ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)

theorem tl_lint_unif (A : Type) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (f : A → ℝ≥0∞) :
    ∫⁻ a, f a ∂(tl_unif A) = (Fintype.card A : ℝ≥0∞)⁻¹ * ∑ a, f a := by
  rw [tl_unif, lintegral_smul_measure, lintegral_fintype]; simp

theorem tl_mix_close {S : Type} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] (P : Measure S) [IsProbabilityMeasure P]
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] {ℓ : A → S → ℝ} (ℓ0 : ∀ a y, 0 ≤ ℓ a y)
    (hP : ∀ a, IsProbabilityMeasure (P.withDensity fun y => ENNReal.ofReal (ℓ a y))) {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (chi : ∑ a, ∑ a', (∫ y, ℓ a y * ℓ a' y ∂P) ^ n ≤ (Fintype.card A : ℝ) ^ 2 * (1 + 4 * δ ^ 2)) (E : Set (Fin n → S)) :
    (Measure.pi fun _ : Fin n => P) E ≤
      ∫⁻ a, (Measure.pi fun _ : Fin n => P.withDensity fun y => ENNReal.ofReal (ℓ a y)) E ∂(tl_unif A) + ENNReal.ofReal δ := by
  have hE : MeasurableSet E := E.toFinite.measurableSet
  have mℓ : ∀ a, Measurable (ℓ a) := fun a => measurable_of_finite _
  set N : ℝ := (Fintype.card A : ℝ) with hN
  have N0 : 0 < N := by
    have : 0 < Fintype.card A := Fintype.card_pos
    rw [hN]; exact_mod_cast this
  let Λ : (Fin n → S) → ℝ := fun w => (∑ a, ∏ i, ℓ a (w i)) / N
  have h1 : ∀ a, ∫ y, ℓ a y ∂P = 1 := by
    intro a
    have hp : ∫⁻ y, ENNReal.ofReal (ℓ a y) ∂P = 1 := by
      have : (P.withDensity fun y => ENNReal.ofReal (ℓ a y)) Set.univ = 1 := measure_univ
      rwa [withDensity_apply _ .univ, setLIntegral_univ] at this
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (ℓ0 a)) (mℓ a).aestronglyMeasurable, hp, ENNReal.toReal_one]
  have e1 : ∫ w, Λ w ∂(Measure.pi fun _ : Fin n => P) = 1 := by
    simp only [Λ]
    rw [integral_div, integral_finsetSum _ fun a _ => Integrable.of_finite]
    simp_rw [prod_mean P (ℓ _) n, h1, one_pow]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hN]
    exact div_self N0.ne'
  have e2 : ∫ w, Λ w ^ 2 ∂(Measure.pi fun _ : Fin n => P) ≤ 1 + 4 * δ ^ 2 := by
    have : ∀ w, Λ w ^ 2 = (∑ a, ∑ a', ∏ i, (ℓ a (w i) * ℓ a' (w i))) / N ^ 2 := fun w => by
      simp only [Λ]
      rw [div_pow, sq (∑ a, ∏ i, ℓ a (w i)), Finset.sum_mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => Finset.prod_mul_distrib.symm
    simp_rw [this]
    rw [integral_div, integral_finsetSum _ fun a _ => Integrable.of_finite]
    have : ∀ a, ∫ w, ∑ a', ∏ i, (ℓ a (w i) * ℓ a' (w i)) ∂(Measure.pi fun _ : Fin n => P) = ∑ a', (∫ y, ℓ a y * ℓ a' y ∂P) ^ n := by
      intro a
      rw [integral_finsetSum _ fun a _ => Integrable.of_finite]
      exact Finset.sum_congr rfl fun a' _ => prod_mean P (fun y => ℓ a y * ℓ a' y) n
    simp_rw [this]
    rw [div_le_iff₀ (by positivity), mul_comm]; exact chi
  have key := chi_close (Measure.pi fun _ : Fin n => P) (Λ := Λ) Integrable.of_finite Integrable.of_finite e1 e2 hE
  have sq : Real.sqrt (4 * δ ^ 2) / 2 = δ := by
    rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  rw [sq] at key
  have nn : ∀ a, 0 ≤ ∫ w in E, ∏ i, ℓ a (w i) ∂(Measure.pi fun _ : Fin n => P) := fun a =>
    setIntegral_nonneg hE fun w _ => Finset.prod_nonneg fun i _ => ℓ0 a _
  have e3 : ∫ w in E, Λ w ∂(Measure.pi fun _ : Fin n => P) = (∑ a, ∫ w in E, ∏ i, ℓ a (w i) ∂(Measure.pi fun _ : Fin n => P)) / N := by
    simp only [Λ]
    rw [integral_div, integral_finsetSum _ fun a _ => Integrable.of_finite]
  have e4 : ∫⁻ a, (Measure.pi fun _ : Fin n => P.withDensity fun y => ENNReal.ofReal (ℓ a y)) E ∂(tl_unif A)
      = ENNReal.ofReal (∫ w in E, Λ w ∂(Measure.pi fun _ : Fin n => P)) := by
    rw [tl_lint_unif, e3, ENNReal.ofReal_div_of_pos N0, ENNReal.ofReal_sum_of_nonneg fun a _ => nn a, hN, ENNReal.ofReal_natCast,
      ENNReal.div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    haveI := hP a
    exact prod_dens P (mℓ a) Integrable.of_finite (ℓ0 a) hE
  rw [e4, ← ENNReal.ofReal_add (setIntegral_nonneg hE fun w _ => div_nonneg (Finset.sum_nonneg fun a _ =>
    Finset.prod_nonneg fun i _ => ℓ0 a _) N0.le) hδ, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal key

variable {T : Tree} {M : ℕ}

theorem tl_const_law (hM : 1 ≤ M) {p π p₀ π₀ : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (hp₀ : Rows false T p₀)
    (hπ₀ : Rows true T π₀) {ℓ : Path T → ℝ} (h : ∀ w, mass p π w = mass p₀ π₀ w * ℓ w) :
    law (uni M) (.const _ p hp) (.const _ π hπ)
      = (law (uni M) (.const _ p₀ hp₀) (.const _ π₀ hπ₀)).withDensity fun y => ENNReal.ofReal (ℓ y.2) := by
  haveI := uni_prob hM
  rw [law_eq, law_eq]
  unfold dens
  rw [← withDensity_mul _ (Measurable.of_discrete) (Measurable.of_discrete)]
  congr 1
  funext y
  change ENNReal.ofReal (mass p π y.2) = ENNReal.ofReal (mass p₀ π₀ y.2) * ENNReal.ofReal (ℓ y.2)
  rw [h, ENNReal.ofReal_mul (mass_nonneg hp₀ hπ₀ _)]

end Full
