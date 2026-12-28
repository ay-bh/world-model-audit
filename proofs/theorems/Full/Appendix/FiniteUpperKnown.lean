import Full.Appendix.FiniteUpperTest

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem tu_proj_eq (q : Tab T) (z : Path T → ℝ) : proj q z = projv z (fac false T q) := by
  unfold proj projv
  rw [sInf_image']; rfl

theorem tu_law_event (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (F : Path T → Prop) [DecidablePred F] :
    (law μ p π).real {y | F y.2} = ∫ x, ∑ w, (if F w then mass (p.tab x) (π.tab x) w else 0) ∂μ := by
  have mF : MeasurableSet {y : 𝒳 × Path T | F y.2} := measurable_snd (.of_discrete (s := {w | F w}))
  have mg : Measurable fun y : 𝒳 × Path T => if F y.2 then (1:ℝ) else 0 := Measurable.ite mF measurable_const measurable_const
  have h := int_law μ p π mg (c := 1) fun y => by split_ifs <;> simp
  rw [← integral_indicator_one mF]
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) (h.trans (integral_congr_ae (.of_forall fun x => ?_)))
  · by_cases hy : F y.2
    · rw [Set.indicator_of_mem (show y ∈ {y : 𝒳 × Path T | F y.2} from hy)]; simp [hy]
    · rw [Set.indicator_of_notMem (show y ∉ {y : 𝒳 × Path T | F y.2} from hy)]; simp [hy]
  · refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp

theorem tu_law_event_const (μ : Measure 𝒳) [IsProbabilityMeasure μ] {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π)
    (F : Path T → Prop) [DecidablePred F] :
    (law μ (.const _ p hp) (.const _ π hπ)).real {y | F y.2} = ∑ w, if F w then mass p π w else 0 := by
  rw [tu_law_event]
  change ∫ _x, ∑ w, (if F w then mass p π w else 0) ∂μ = _
  simp

theorem tu_supp_bdd {q : Tab T} (hq : Rows false T q) (z : Path T → ℝ) {ρ : Tab T} (hρ : Rows true T ρ) :
    ∑ w, (if 0 < z w then mass q ρ w else 0) ≤ 1 - suppGap q z := by
  have b : BddBelow (Set.range fun ρ : {ρ : Tab T // Rows true T ρ} => (1 - ∑ w, if 0 < z w then mass q ρ.1 w else 0)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ, rfl⟩
    rw [sub_nonneg, ← mass_sum T q ρ.1 hq ρ.2]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact le_rfl
    · exact mass_nonneg hq ρ.2 w
  have h := ciInf_le b ⟨ρ, hρ⟩
  unfold suppGap
  linarith

theorem tu_supp_valid (μ : Measure 𝒳) [IsProbabilityMeasure μ] {q : Tab T} (hq : Rows false T q) (z : Path T → ℝ) (ρ : Pol 𝒳 T) :
    (law μ (.const _ q hq) ρ).real {y | 0 < z y.2} ≤ 1 - suppGap q z := by
  rw [tu_law_event μ (.const _ q hq) ρ fun w => 0 < z w]
  have h : ∀ x, ∑ w, (if 0 < z w then mass ((Rule.const 𝒳 q hq).tab x) (ρ.tab x) w else 0) ≤ 1 - suppGap q z := fun x =>
    tu_supp_bdd hq z (ρ.rows x)
  have h0 : ∀ x, 0 ≤ ∑ w, (if 0 < z w then mass ((Rule.const 𝒳 q hq).tab x) (ρ.tab x) w else 0) := fun x =>
    Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact mass_nonneg hq (ρ.rows x) w
      · exact le_rfl
  calc _ ≤ ∫ _x, (1 - suppGap q z) ∂μ := integral_mono_of_nonneg (.of_forall h0) (integrable_const _) (.of_forall h)
    _ = _ := by simp

theorem tu_supp_design (μ : Measure 𝒳) [IsProbabilityMeasure μ] {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π) :
    (law μ (.const _ p hp) (.const _ π hπ)).real {y | 0 < mass p π y.2} = 1 := by
  rw [tu_law_event_const μ hp hπ fun w => 0 < mass p π w, ← mass_sum T p π hp hπ]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with h
  · rfl
  · exact le_antisymm (mass_nonneg hp hπ w) (not_lt.1 h)

theorem tu_design_tv (μ : Measure 𝒳) [IsProbabilityMeasure μ] {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) :
    tv (law μ (.const _ p hp) (.const _ π hπ)) (law μ (.const _ q hq) (.const _ π hπ)) = ftv (mass p π) (mass q π) := by
  rw [tv_shared]
  change ∫ _x, ftv (mass p π) (mass q π) ∂μ = _
  simp

theorem tu_design_mean (μ : Measure 𝒳) [IsProbabilityMeasure μ] {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π)
    (g : Path T → ℝ) {c : ℝ} (hg : ∀ w, |g w| ≤ c) :
    ∫ y, g y.2 ∂(law μ (.const _ p hp) (.const _ π hπ)) = ∑ w, mass p π w * g w := by
  rw [int_law μ _ _ (g := fun y => g y.2) (Measurable.of_discrete.comp measurable_snd) fun y => hg y.2]
  change ∫ _x, ∑ w, mass p π w * g w ∂μ = _
  simp

theorem tu_model_mean (μ : Measure 𝒳) [IsProbabilityMeasure μ] {q : Tab T} (hq : Rows false T q) (ρ : Pol 𝒳 T)
    {g : Path T → ℝ} (hg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1) :
    ∫ y, g y.2 ∂(law μ (.const _ q hq) ρ) ≤ price (fac false T q) g := by
  rw [int_law μ _ _ (g := fun y => g y.2) (Measurable.of_discrete.comp measurable_snd) fun y => unit_abs (hg y.2)]
  have h : ∀ x, ∑ w, mass q (ρ.tab x) w * g w ≤ price (fac false T q) g := fun x => price_ctrl _ g (ρ.rows x)
  have h0 : ∀ x, 0 ≤ ∑ w, mass q (ρ.tab x) w * g w := fun x =>
    Finset.sum_nonneg fun w _ => mul_nonneg (mass_nonneg hq (ρ.rows x) w) (hg w).1
  change ∫ x, ∑ w, mass q (ρ.tab x) w * g w ∂μ ≤ _
  calc _ ≤ ∫ _x, price (fac false T q) g ∂μ := integral_mono_of_nonneg (.of_forall h0) (integrable_const _) (.of_forall h)
    _ = _ := by simp

end Full
