import Full.Appendix.FiniteUpperKnown

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

theorem tu_gen_proj {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (_ : α + β < 1) (hR : ftv (mass p π) (mass q π) = proj q (mass p π)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ n ∈ genKnown M (.const _ q hq) (finDesign hM hp hπ) α β ε, (n:ℝ) ≤ C / ε ^ 2 := by
  obtain ⟨g, hg, e⟩ := projv_dual (mass p π) (fac false T q)
  have g1 : ∀ w, g w ∈ Set.Icc (0:ℝ) 1 := fun w => hg w trivial
  have pm := price_mem hq g1
  obtain ⟨C, C0, h⟩ := tu_score_enough hα hβ (c := 1) one_pos
  refine ⟨C, C0, fun M hM ε ε0 ε1 => ?_⟩
  have hu : IsProbabilityMeasure (uni M) := uni_prob hM
  have mg : Measurable fun y : Fin M × Path T => g y.2 := Measurable.of_discrete
  have ig : ∀ P : Measure (Fin M × Path T), IsProbabilityMeasure P → Integrable (fun y => g y.2) P := fun P _ =>
    unit_int mg (fun y => g1 y.2) P
  have im : ∀ P : Measure (Fin M × Path T), IsProbabilityMeasure P →
      ∫ y, (g y.2 - price (fac false T q) g) ∂P = ∫ y, g y.2 ∂P - price (fac false T q) g := fun P _ => by
    rw [integral_sub (ig P ‹_›) (integrable_const _)]; simp
  refine h (fun θ : World (Fin M) T => law θ.1.1 θ.2.1 θ.2.2)
    (fun θ => V (.generated (uni M)) (.const _ q hq) θ.1.1 θ.2.1 θ.2.2) (finDesign hM hp hπ)
    (fun y => g y.2 - price (fac false T q) g) (fun θ => ?_) (mg.sub_const _) (fun y => ?_) (fun θ => ?_) ?_ ε ε0 ε1
  · have := θ.1.2
    infer_instance
  · have := g1 y.2
    exact abs_le.2 ⟨by linarith [this.1, pm.2], by linarith [this.2, pm.1]⟩
  · have := θ.1.2
    rw [im _ inferInstance]
    have h1 := test_le_tv (law θ.1.1 θ.2.1 θ.2.2) (law (uni M) (.const _ q hq) θ.2.2) mg fun y => g1 y.2
    have h2 := tu_model_mean (uni M) hq θ.2.2 g1
    change _ ≤ tv (law θ.1.1 θ.2.1 θ.2.2) (law (uni M) (.const _ q hq) θ.2.2)
    linarith
  · rw [im _ (by have := (finDesign hM hp hπ).1.2; infer_instance)]
    change tv (law (uni M) (.const _ p hp) (.const _ π hπ)) (law (uni M) (.const _ q hq) (.const _ π hπ)) ≤
      ∫ y, g y.2 ∂(law (uni M) (.const _ p hp) (.const _ π hπ)) - _
    rw [tu_design_tv, tu_design_mean (uni M) hp hπ g fun w => unit_abs (g1 w), hR, tu_proj_eq, e]

theorem tu_gen_supp {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : α + β < 1) (hR : ftv (mass p π) (mass q π) = suppGap q (mass p π)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ n ∈ genKnown M (.const _ q hq) (finDesign hM hp hπ) α β ε, (n:ℝ) ≤ C / ε := by
  obtain ⟨C, C0, h⟩ := tu_supp_enough hα (by linarith) hβ
  refine ⟨C, C0, fun M hM ε ε0 ε1 => ?_⟩
  have hu : IsProbabilityMeasure (uni M) := uni_prob hM
  have mE : MeasurableSet {y : Fin M × Path T | 0 < mass p π y.2} := .of_discrete
  refine h (fun θ : World (Fin M) T => law θ.1.1 θ.2.1 θ.2.2)
    (fun θ => V (.generated (uni M)) (.const _ q hq) θ.1.1 θ.2.1 θ.2.2) (finDesign hM hp hπ)
    {y | 0 < mass p π y.2} (1 - suppGap q (mass p π)) (fun θ => ?_) mE (fun θ => tv_nonneg _ _) (fun θ => ?_) ?_ ?_ ε ε0 ε1
  · have := θ.1.2
    infer_instance
  · have := θ.1.2
    have h1 := le_tv (law θ.1.1 θ.2.1 θ.2.2) (law (uni M) (.const _ q hq) θ.2.2) mE
    have h2 := tu_supp_valid (uni M) hq (mass p π) θ.2.2
    change _ ≤ tv (law θ.1.1 θ.2.1 θ.2.2) (law (uni M) (.const _ q hq) θ.2.2)
    linarith
  · exact tu_supp_design (uni M) hp hπ
  · change tv (law (uni M) (.const _ p hp) (.const _ π hπ)) (law (uni M) (.const _ q hq) (.const _ π hπ)) = _
    rw [tu_design_tv, hR]; ring

end Full
