import Full.Appendix.FiniteUpperRep

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

theorem tu_uni_single {M : ℕ} (x : Fin M) : uni M {x} = ENNReal.ofReal (1 / M) := by
  have h0 : 0 < M := Fin.pos x
  unfold uni
  rw [smul_apply, Measure.count_singleton, smul_eq_mul, mul_one, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast h0),
    ENNReal.ofReal_natCast]

theorem tu_gen_sim {M : ℕ} (hM : 1 ≤ M) {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
    (α β ε : ℝ) : ∀ n ∈ genSampled M (⟨uni M, uni_prob hM⟩, .const _ q hq, finDesign hM hp hπ) α β ε,
      n ∈ genKnown M (.const _ q hq) (finDesign hM hp hπ) α β ε := by
  intro n h
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : IsProbabilityMeasure (uni M) := uni_prob hM
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  refine tu_sim (S := Fin M × Path T) (S' := (Fin M × Run1 T) × Fin M) (b := fun y y' => tu_ker (fun _ => q) y y'.1 * (1 / M)) (fun y => ⟨fun y' => ?_, ?_⟩)
    (fun θ : World (Fin M) T => ((⟨uni M, uni_prob hM⟩, .const _ q hq, θ) :
      {ν : Measure (Fin M) // IsProbabilityMeasure ν} × Dyn (Fin M) T × World (Fin M) T))
    (fun θ => ?_) (fun θ y' => ?_) (fun θ => rfl) h
  · exact mul_nonneg ((tu_ker_simplex (fun _ => hq) y).1 _) (by positivity)
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_mul, (tu_ker_simplex (fun _ => hq) y).2]
    field_simp
  · have := θ.1.2
    infer_instance
  · have := θ.1.2
    change ((augLaw (reps 1) θ.1.1 θ.2.1 θ.2.2 (.const _ q hq)).prod (uni M)) {y'} = _
    have e : ({y'} : Set ((Fin M × Run1 T) × Fin M)) = {y'.1} ×ˢ {y'.2} := by rw [Set.singleton_prod_singleton]
    rw [e, Measure.prod_prod, tu_ker_law, tu_uni_single, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc]
    change _ * (ENNReal.ofReal (tu_ker (fun _ => q) y y'.1) * _) = _
    rw [← ENNReal.ofReal_mul ((tu_ker_simplex (fun _ => hq) y).1 _)]

theorem tu_rec_sim (known : Bool) {M : ℕ} (hM : 1 ≤ M) {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p)
    (hπ : Rows true T π) (α β ε : ℝ) :
    recSampled known M (.const _ q hq, ⟨finDesign hM hp hπ, fun _ => rfl⟩) α β ε ⊆
      recKnown known M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε := by
  intro n h
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine tu_sim (S := Fin M × Path T) (S' := Fin M × Run1 T) (b := fun y y' => tu_ker (fun _ => q) y y')
    (fun y => tu_ker_simplex (fun _ => hq) y)
    (fun θ : {θ : World (Fin M) T // known = true → θ.1.1 = uni M} => ((.const _ q hq, θ) :
      Dyn (Fin M) T × {θ : World (Fin M) T // known = true → θ.1.1 = uni M}))
    (fun θ => ?_) (fun θ y' => ?_) (fun θ => rfl) h
  · have := θ.1.1.2
    infer_instance
  · have := θ.1.1.2
    exact tu_ker_law θ.1.1.1 θ.1.2.1 θ.1.2.2 (.const _ q hq) y'

theorem tu_rec_known {M : ℕ} (hM : 1 ≤ M) {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p)
    (hπ : Rows true T π) (α β ε : ℝ) :
    (∀ n ∈ recSampled false M (.const _ q hq, ⟨finDesign hM hp hπ, fun _ => rfl⟩) α β ε,
      n ∈ recSampled true M (.const _ q hq, ⟨finDesign hM hp hπ, fun _ => rfl⟩) α β ε) ∧
    (∀ n ∈ recKnown false M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε,
      n ∈ recKnown true M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε) := by
  constructor
  · intro n h
    unfold recSampled at h ⊢
    refine tu_reindex (fun θ : Dyn (Fin M) T × {θ : World (Fin M) T // true = true → θ.1.1 = uni M} =>
      ((θ.1, ⟨θ.2.1, fun h => absurd h Bool.false_ne_true⟩) : Dyn (Fin M) T × {θ : World (Fin M) T // false = true → θ.1.1 = uni M}))
      (fun _ => ?_) (fun _ => ?_) h
    · rfl
    · rfl
  · intro n h
    unfold recKnown at h ⊢
    refine tu_reindex (fun θ : {θ : World (Fin M) T // true = true → θ.1.1 = uni M} =>
      (⟨θ.1, fun h => absurd h Bool.false_ne_true⟩ : {θ : World (Fin M) T // false = true → θ.1.1 = uni M}))
      (fun _ => ?_) (fun _ => ?_) h
    · rfl
    · rfl

end Full
