import Full.Appendix.FiniteUpperKnown

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

theorem tu_rec_env {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (_ : α + β < 1) (hR : ftv (mass p π) (mass q π) = envelope q (mass p π)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ n ∈ recKnown false M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε, (n:ℝ) ≤ C / ε ^ 2 := by
  obtain ⟨u, hu, e⟩ := envelope_dual (q := q) (mass_nonneg hp hπ) (mass_sum T p π hp hπ)
  have gb : ∀ w, |score (fac false T q) u w| ≤ 1 := score_abs hq fun y => hu y trivial
  obtain ⟨C, C0, h⟩ := tu_score_enough hα hβ (c := 1) one_pos
  refine ⟨C, C0, fun M hM ε ε0 ε1 => ?_⟩
  have hu' : IsProbabilityMeasure (uni M) := uni_prob hM
  have mg : Measurable fun y : Fin M × Path T => score (fac false T q) u y.2 := Measurable.of_discrete
  refine h (fun θ : {θ : World (Fin M) T // false = true → θ.1.1 = uni M} => law θ.1.1.1 θ.1.2.1 θ.1.2.2)
    (fun θ => V .recorded (.const _ q hq) θ.1.1.1 θ.1.2.1 θ.1.2.2) ⟨finDesign hM hp hπ, fun _ => rfl⟩
    (fun y => score (fac false T q) u y.2) (fun θ => ?_) mg (fun y => gb y.2) (fun θ => ?_) ?_ ε ε0 ε1
  · have := θ.1.1.2
    infer_instance
  · have := θ.1.1.2
    change _ ≤ tv (law θ.1.1.1 θ.1.2.1 θ.1.2.2) (law θ.1.1.1 (.const _ q hq) θ.1.2.2)
    rw [tv_shared, int_law _ _ _ mg fun y => gb y.2]
    refine integral_mono .of_finite .of_finite fun x => ?_
    exact (score_valid (q := q) (mass_nonneg (θ.1.2.1.rows x) (θ.1.2.2.rows x)) (mass_sum T _ _ (θ.1.2.1.rows x) (θ.1.2.2.rows x)) hu).trans
      (envelope_le_ftv q (θ.1.2.1.rows x) (θ.1.2.2.rows x))
  · change tv (law (uni M) (.const _ p hp) (.const _ π hπ)) (law (uni M) (.const _ q hq) (.const _ π hπ)) ≤
      ∫ y, score (fac false T q) u y.2 ∂(law (uni M) (.const _ p hp) (.const _ π hπ))
    rw [tu_design_tv, tu_design_mean (uni M) hp hπ (score (fac false T q) u) gb, hR]
    exact e

theorem tu_rec_supp {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : α + β < 1) (hR : ftv (mass p π) (mass q π) = suppGap q (mass p π)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ n ∈ recKnown false M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε, (n:ℝ) ≤ C / ε := by
  obtain ⟨C, C0, h⟩ := tu_supp_enough hα (by linarith) hβ
  refine ⟨C, C0, fun M hM ε ε0 ε1 => ?_⟩
  have hu : IsProbabilityMeasure (uni M) := uni_prob hM
  have mE : MeasurableSet {y : Fin M × Path T | 0 < mass p π y.2} := .of_discrete
  refine h (fun θ : {θ : World (Fin M) T // false = true → θ.1.1 = uni M} => law θ.1.1.1 θ.1.2.1 θ.1.2.2)
    (fun θ => V .recorded (.const _ q hq) θ.1.1.1 θ.1.2.1 θ.1.2.2) ⟨finDesign hM hp hπ, fun _ => rfl⟩
    {y | 0 < mass p π y.2} (1 - suppGap q (mass p π)) (fun θ => ?_) mE (fun θ => tv_nonneg _ _) (fun θ => ?_) ?_ ?_ ε ε0 ε1
  · have := θ.1.1.2
    infer_instance
  · have := θ.1.1.2
    have h1 := le_tv (law θ.1.1.1 θ.1.2.1 θ.1.2.2) (law θ.1.1.1 (.const _ q hq) θ.1.2.2) mE
    have h2 := tu_supp_valid θ.1.1.1 hq (mass p π) θ.1.2.2
    change _ ≤ tv (law θ.1.1.1 θ.1.2.1 θ.1.2.2) (law θ.1.1.1 (.const _ q hq) θ.1.2.2)
    linarith
  · exact tu_supp_design (uni M) hp hπ
  · change tv (law (uni M) (.const _ p hp) (.const _ π hπ)) (law (uni M) (.const _ q hq) (.const _ π hπ)) = _
    rw [tu_design_tv, hR]; ring

end Full
