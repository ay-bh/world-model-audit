import Full.Appendix.FiniteUpperTest
import Full.Appendix.FiniteUpperLemma3
import Full.Appendix.FiniteUpperGenSim

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem tu_tests {S : Type} [MeasurableSpace S] {Θ : Type} {n : ℕ} {P : Θ → Measure S} {v : Θ → ℝ} {d : Θ} {α β e δ : ℝ}
    {ι : Type} [Fintype ι] (hP : ∀ θ, IsProbabilityMeasure (P θ)) (v0 : ∀ θ, 0 ≤ v θ) (A : ι → Set (Fin n → S))
    (mA : ∀ i, MeasurableSet (A i)) (G : ι → Θ → Prop) (δ0 : 0 ≤ δ) (hα : δ ≤ α) (hβ : Fintype.card ι * δ ≤ β)
    (h1 : ∀ i θ, ¬ G i θ → (Measure.pi fun _ : Fin n => P θ) (A i) ≤ ENNReal.ofReal δ)
    (h2 : ∀ i, (Measure.pi fun _ : Fin n => P d) (A i)ᶜ ≤ ENNReal.ofReal δ)
    (h3 : ∀ θ, (∀ i, G i θ) → v d - e ≤ v θ) : n ∈ Enough P v d α β e := by
  classical
  have mI : MeasurableSet (⋂ i, A i) := .iInter mA
  refine enough_det hP (L := fun w => if w ∈ ⋂ i, A i then v d - e else 0) (Measurable.ite mI measurable_const measurable_const) (fun θ => ?_) ?_
  · by_cases h : ∀ i, G i θ
    · have : {w : Fin n → S | v θ < if w ∈ ⋂ i, A i then v d - e else 0} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun w hw => ?_
        have hw' : v θ < if w ∈ ⋂ i, A i then v d - e else 0 := hw
        split_ifs at hw'
        · exact absurd hw' (not_lt.2 (h3 θ h))
        · exact absurd hw' (not_lt.2 (v0 θ))
      rw [this, measure_empty]; exact zero_le
    · push Not at h
      obtain ⟨i, hi⟩ := h
      refine (measure_mono fun w hw => ?_).trans ((h1 i θ hi).trans (ENNReal.ofReal_le_ofReal hα))
      have hw' : v θ < if w ∈ ⋂ i, A i then v d - e else 0 := hw
      split_ifs at hw' with hc
      · exact Set.mem_iInter.1 hc i
      · exact absurd hw' (not_lt.2 (v0 θ))
  · have := hP d
    refine tu_compl (B := ⋃ i, (A i)ᶜ) ((mul_nonneg (Nat.cast_nonneg _) δ0).trans hβ) (fun w hw => ?_) ?_
    · rw [← Set.compl_iInter]
      intro hc
      refine hw ?_
      change v d - e ≤ if w ∈ ⋂ i, A i then v d - e else 0
      rw [ite_eq_left hc]
    · refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => h2 i).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      exact ENNReal.ofReal_le_ofReal hβ

def tu_mix {M : ℕ} {W : Type} [DecidableEq W] (a : W) (y : (Fin M × W) × Fin M) : Fin M := if y.1.2 = a then y.1.1 else y.2

theorem tu_mix_law {M : ℕ} (hM : 1 ≤ M) {W : Type} [DecidableEq W] [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure (Fin M × W)) [IsProbabilityMeasure P] (a : W) (x : Fin M) :
    M * ((P.prod (uni M)).map (tu_mix a)).real {x} - 1 = M * P.real {(x, a)} - ∑ x', P.real {(x', a)} := by
  have hu : IsProbabilityMeasure (uni M) := uni_prob hM
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have ur : ∀ x, (uni M).real {x} = 1 / M := fun x => by
    rw [measureReal_def, tu_uni_single, ENNReal.toReal_ofReal (by positivity)]
  have mf : Measurable (tu_mix (M := M) a) := .of_discrete
  have e1 : ((P.prod (uni M)).map (tu_mix a)).real {x} = ∑ s, P.real {s} * (if s.2 = a then (if s.1 = x then 1 else 0) else (1:ℝ) / M) := by
    rw [measureReal_def, Measure.map_apply mf (measurableSet_singleton _), ← measureReal_def,
      ← integral_indicator_one (mf (measurableSet_singleton _)), integral_prod _ .of_finite, integral_fintype .of_finite]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_eq_mul, integral_fintype .of_finite]
    congr 1
    have e : ∀ u, (tu_mix a ⁻¹' {x}).indicator (1 : (Fin M × W) × Fin M → ℝ) (s, u) = if s.2 = a then (if s.1 = x then 1 else 0) else (if u = x then 1 else 0) := fun u => by
      simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, tu_mix, Pi.one_apply]
      split_ifs <;> rfl
    simp_rw [e, ur, smul_eq_mul]
    split_ifs
    · simp [M0.ne']
    · simp
    · simp
  have e2 : ∀ s : Fin M × W, P.real {s} * (if s.2 = a then (if s.1 = x then 1 else 0) else (1:ℝ) / M) =
      P.real {s} * (if s = (x, a) then 1 else 0) + P.real {s} * (1 / M) - (P.real {s} * (if s.2 = a then 1 else 0)) * (1 / M) := fun s => by
    obtain ⟨x', b⟩ := s
    by_cases h1 : b = a <;> by_cases h2 : x' = x <;> simp [h1, h2]
  have s1 : ∑ s, P.real {s} = 1 := by simp
  have e3 : ∑ s : Fin M × W, P.real {s} * (if s.2 = a then 1 else 0) = ∑ x', P.real {(x', a)} := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp
  rw [e1]
  simp_rw [e2]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, s1, e3]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp; ring

theorem tu_col_use {S : Type} [MeasurableSpace S] {M n : ℕ} {δ τ : ℝ} {rej : (Fin n → Fin M) → Bool}
    (h : ∀ P : Measure (Fin M), IsProbabilityMeasure P →
      let B : ℝ := (∑ x, ((M:ℝ) * P.real {x} - 1) ^ 2) / M
      (B = 0 → (Measure.pi fun _ : Fin n => P) {w | rej w = true} ≤ ENNReal.ofReal δ) ∧
        (τ ≤ B → (Measure.pi fun _ : Fin n => P) {w | rej w = false} ≤ ENNReal.ofReal δ))
    (R : Measure S) [IsProbabilityMeasure R] {X : S → Fin M} (mX : Measurable X) (g : Fin M → ℝ)
    (hg : ∀ x, (M:ℝ) * (R.map X).real {x} - 1 = g x) :
    MeasurableSet {w : Fin n → S | rej (fun i => X (w i)) = false} ∧
    ((∀ x, g x = 0) → (Measure.pi fun _ : Fin n => R) {w | rej (fun i => X (w i)) = false}ᶜ ≤ ENNReal.ofReal δ) ∧
    (¬ (∑ x, g x ^ 2) / M ≤ τ → (Measure.pi fun _ : Fin n => R) {w | rej (fun i => X (w i)) = false} ≤ ENNReal.ofReal δ) := by
  have mp : MeasurePreserving (fun (w : Fin n → S) i => X (w i)) (Measure.pi fun _ : Fin n => R) (Measure.pi fun _ : Fin n => R.map X) :=
    measurePreserving_pi (fun _ : Fin n => R) (fun _ : Fin n => R.map X) fun _ => ⟨mX, rfl⟩
  have key := h (R.map X) inferInstance
  simp only [hg] at key
  have pre : ∀ E : Set (Fin n → Fin M), (Measure.pi fun _ : Fin n => R) ((fun (w : Fin n → S) i => X (w i)) ⁻¹' E) = (Measure.pi fun _ : Fin n => R.map X) E :=
    fun E => mp.measure_preimage (MeasurableSet.of_discrete (s := E)).nullMeasurableSet
  refine ⟨mp.measurable (.of_discrete (s := {w | rej w = false})), fun hz => ?_, fun hz => ?_⟩
  · have e : {w : Fin n → S | rej (fun i => X (w i)) = false}ᶜ = (fun (w : Fin n → S) i => X (w i)) ⁻¹' {w | rej w = true} := by
      ext w; simp
    rw [e, pre]
    exact key.1 (by simp [hz])
  · exact (pre {w | rej w = false}).trans_le (key.2 (not_le.1 hz).le)

end Full
