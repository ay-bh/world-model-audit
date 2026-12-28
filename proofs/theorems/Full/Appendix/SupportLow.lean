import Full.Appendix.SupportMix
import Full.Appendix.Defs

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem sb_H_le {s : Start 𝒳} {q : Dyn 𝒳 T} {μ μ' : Measure 𝒳} [IsProbabilityMeasure μ'] {p p' : Dyn 𝒳 T} {γ : Pol 𝒳 T}
    (h : law μ' p' γ ≪ law μ p γ) : Hγ s q μ p γ ≤ V s q μ' p' γ := by
  refine csInf_le ⟨0, ?_⟩ ⟨μ', inferInstance, p', h, rfl⟩
  rintro v ⟨μ₁, _, p₁, -, rfl⟩
  exact tv_nonneg _ _

theorem sb_H_le_V (s : Start 𝒳) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (γ : Pol 𝒳 T) :
    Hγ s q μ p γ ≤ V s q μ p γ := sb_H_le (Measure.AbsolutelyContinuous.refl _)

theorem sb_H_lt {s : Start 𝒳} {q : Dyn 𝒳 T} {μ : Measure 𝒳} [IsProbabilityMeasure μ] {p : Dyn 𝒳 T} {γ : Pol 𝒳 T} {v : ℝ}
    (h : Hγ s q μ p γ < v) : ∃ (μ' : Measure 𝒳) (_ : IsProbabilityMeasure μ') (p' : Dyn 𝒳 T),
      law μ' p' γ ≪ law μ p γ ∧ V s q μ' p' γ < v := by
  have ne : {v | ∃ (μ' : Measure 𝒳) (_ : IsProbabilityMeasure μ') (p' : Dyn 𝒳 T), law μ' p' γ ≪ law μ p γ ∧ v = V s q μ' p' γ}.Nonempty :=
    ⟨V s q μ p γ, μ, inferInstance, p, Measure.AbsolutelyContinuous.refl _, rfl⟩
  obtain ⟨u, ⟨μ', h1, p', h2, rfl⟩, h3⟩ := exists_lt_of_csInf_lt ne h
  exact ⟨μ', h1, p', h2, h3⟩

theorem sb_ac_inv {μ μ' : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {p p' : Dyn 𝒳 T} {γ : Pol 𝒳 T}
    (h : law μ' p' γ ≪ law μ p γ) :
    μ' ≪ μ ∧ ∀ᵐ x ∂μ', ∀ w, mass (p.tab x) (γ.tab x) w = 0 → mass (p'.tab x) (γ.tab x) w = 0 := by
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    have h1 : law μ p γ (Prod.fst ⁻¹' N) = 0 := by
      rw [sb_law_null μ p γ (measurable_fst hN)]
      have : ∀ᵐ x ∂μ, x ∉ N := measure_eq_zero_iff_ae_notMem.1 h0
      filter_upwards [this] with x hx w hw using absurd hw hx
    have h2 := h h1
    rw [sb_law_null μ' p' γ (measurable_fst hN)] at h2
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h2] with x hx hN'
    have := mass_sum T _ _ (p'.rows x) (γ.rows x)
    rw [Finset.sum_eq_zero fun w _ => hx w hN'] at this
    exact zero_ne_one this
  · have mA : MeasurableSet {y : 𝒳 × Path T | mass (p.tab y.1) (γ.tab y.1) y.2 = 0} :=
      measurableSet_eq_fun (meas_uncurry (f := fun x w => mass (p.tab x) (γ.tab x) w) fun w => p.mass_meas γ w) measurable_const
    have h1 : law μ p γ {y | mass (p.tab y.1) (γ.tab y.1) y.2 = 0} = 0 := by
      rw [sb_law_null μ p γ mA]; exact .of_forall fun x w hw => hw
    have h2 := h h1
    rwa [sb_law_null μ' p' γ mA] at h2

theorem sb_cond (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) {A : Set 𝒳} (hA : MeasurableSet A)
    (h0 : μ A ≠ 0) {E : Set (𝒳 × Path T)} (hE : MeasurableSet E) :
    |(law (μ[|A]) p π).real E - (law μ p π).real E| ≤ 1 - μ.real A := by
  have hp : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure h0
  let P := law μ p π
  have mF : MeasurableSet (Prod.fst ⁻¹' A : Set (𝒳 × Path T)) := measurable_fst hA
  have e : law (μ[|A]) p π = (μ A)⁻¹ • P.restrict (Prod.fst ⁻¹' A) := by
    ext B hB
    rw [sb_law_apply _ p π hB, ProbabilityTheory.cond, lintegral_smul_measure, smul_apply, Measure.restrict_apply hB,
      sb_law_apply μ p π (hB.inter mF), ← lintegral_indicator hA]
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : (x, w) ∈ B
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show (x, w) ∈ B ∩ Prod.fst ⁻¹' A from ⟨hw, hx⟩)]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (show (x, w) ∉ B ∩ Prod.fst ⁻¹' A from fun h => hw h.1)]
    · rw [Set.indicator_of_notMem hx]
      refine (Finset.sum_eq_zero fun w _ => ?_).symm
      rw [Set.indicator_of_notMem (show (x, w) ∉ B ∩ Prod.fst ⁻¹' A from fun h => hx h.2), mul_zero]
  have eA : P.real (Prod.fst ⁻¹' A) = μ.real A := by
    rw [measureReal_def, measureReal_def, sb_law_apply μ p π mF]
    congr 1
    rw [← lintegral_indicator_one hA]
    refine lintegral_congr fun x => ?_
    have s1 := mass_sum T _ _ (p.rows x) (π.rows x)
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have : ∀ w, (Prod.fst ⁻¹' A : Set (𝒳 × Path T)).indicator (1 : 𝒳 × Path T → ℝ≥0∞) (x, w) = 1 := fun w => Set.indicator_of_mem (show (x, w) ∈ _ from hx) _
      simp_rw [this, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => mass_nonneg (p.rows x) (π.rows x) w, s1, ENNReal.ofReal_one]; rfl
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_eq_zero fun w _ => by
        rw [Set.indicator_of_notMem (show (x, w) ∉ (Prod.fst ⁻¹' A : Set (𝒳 × Path T)) from hx), mul_zero]
  have c0 : 0 < μ.real A := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have c1 : μ.real A ≤ 1 := measureReal_le_one
  have e2 : (law (μ[|A]) p π).real E = P.real (E ∩ Prod.fst ⁻¹' A) / μ.real A := by
    rw [e, measureReal_def, smul_apply, Measure.restrict_apply hE, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [div_eq_inv_mul]; rfl
  have u1 : P.real (E ∩ Prod.fst ⁻¹' A) ≤ μ.real A := eA ▸ measureReal_mono Set.inter_subset_right
  have u2 : P.real (E ∩ Prod.fst ⁻¹' A) ≤ P.real E := measureReal_mono Set.inter_subset_left
  have u3 : P.real E ≤ P.real (E ∩ Prod.fst ⁻¹' A) + (1 - μ.real A) := by
    have h1 := MeasureTheory.measureReal_inter_add_sdiff (μ := P) (s := E) mF
    have h2 : P.real (E \ Prod.fst ⁻¹' A) ≤ P.real (Prod.fst ⁻¹' A)ᶜ := measureReal_mono fun y hy => hy.2
    rw [probReal_compl_eq_one_sub mF, eA] at h2
    linarith
  have u0 : 0 ≤ P.real (E ∩ Prod.fst ⁻¹' A) := measureReal_nonneg
  have u4 : P.real (E ∩ Prod.fst ⁻¹' A) / μ.real A ≤ 1 := div_le_one_of_le₀ u1 c0.le
  have u5 : P.real (E ∩ Prod.fst ⁻¹' A) / μ.real A * μ.real A = P.real (E ∩ Prod.fst ⁻¹' A) := div_mul_cancel₀ _ c0.ne'
  have u6 : 0 ≤ P.real (E ∩ Prod.fst ⁻¹' A) / μ.real A := div_nonneg u0 c0.le
  rw [e2]
  generalize P.real (E ∩ Prod.fst ⁻¹' A) / μ.real A = z at *
  rw [abs_le]
  constructor <;> nlinarith

end Full
