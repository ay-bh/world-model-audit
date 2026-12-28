import Full.Appendix.Runs

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

section
variable {Θ S R : Type} [MeasurableSpace S] [MeasurableSpace R]

def ta_L (g : ℕ → R → ℝ) (κ c : ℕ → ℝ) (α : ℝ) (n : ℕ) (y : (Fin n → R) × ℕ) : ℝ :=
  if n = 0 then 0 else (Finset.range (n+1)).sup' (rng_ne n) fun i => avg (g i) y.1 - κ i * y.2 / n - dev α (c i) n

theorem ta_L_meas {g : ℕ → R → ℝ} (mg : ∀ i, Measurable (g i)) (κ c : ℕ → ℝ) (α : ℝ) (n : ℕ) :
    Measurable (ta_L g κ c α n) := by
  unfold ta_L
  by_cases h : n = 0
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]
    refine Finset.measurable_range_sup'' fun i _ => ?_
    have h2 : Measurable fun y : (Fin n → R) × ℕ => κ i * (y.2 : ℝ) / n :=
      ((measurable_from_top (f := fun m : ℕ => κ i * (m : ℝ) / n)).comp measurable_snd)
    exact (((avg_meas (mg i)).comp measurable_fst).sub h2).sub_const _

omit [MeasurableSpace S] [MeasurableSpace R] in
theorem ta_L_eq (g : ℕ → R → ℝ) (κ c : ℕ → ℝ) (α : ℝ) (see : S → R) (one : S → Bool) (n : ℕ) (w : Fin n → S) :
    ta_L g κ c α n (fun i => see (w i), ∑ i, (one (w i)).toNat) =
      best (fun i s => g i (see s) - κ i * ((one s).toNat : ℝ)) c α n w := by
  unfold ta_L best
  have e : ∀ i, avg (g i) (fun i => see (w i)) - κ i * ((∑ i, (one (w i)).toNat : ℕ) : ℝ) / n =
      avg (fun s => g i (see s) - κ i * ((one s).toNat : ℝ)) w := fun i => by
    unfold avg
    rw [Finset.sum_sub_distrib, sub_div, ← Finset.mul_sum]; push_cast; rfl
  simp only [e]

theorem ta_tally {P : Θ → Measure S} (hP : ∀ θ, IsProbabilityMeasure (P θ)) {v : Θ → ℝ} (v0 : ∀ θ, 0 ≤ v θ)
    {see : S → R} (ms : Measurable see) {one : S → Bool} (mo : Measurable one) {g : ℕ → R → ℝ}
    (mg : ∀ i, Measurable (g i)) {κ c : ℕ → ℝ} (hc : ∀ i, 0 < c i)
    (b : ∀ i s, |g i (see s) - κ i * ((one s).toNat : ℝ)| ≤ c i)
    (valid : ∀ θ i, ∫ s, (g i (see s) - κ i * ((one s).toNat : ℝ)) ∂(P θ) ≤ v θ)
    (tight : ∀ θ, ∀ ε > 0, ∃ i, v θ - ε < ∫ s, (g i (see s) - κ i * ((one s).toNat : ℝ)) ∂(P θ)) :
    Tally P v see one := by
  intro α hα
  have a0 : 0 < min α 1 := lt_min hα one_pos
  have mf : ∀ i, Measurable fun s => g i (see s) - κ i * ((one s).toNat : ℝ) := fun i =>
    ((mg i).comp ms).sub (((measurable_from_top (f := fun b : Bool => (b.toNat : ℝ))).comp mo).const_mul _)
  refine ⟨ta_L g κ c (min α 1), fun n => ta_L_meas mg κ c _ n, fun θ => ?_⟩
  have := hP θ
  simp only [ta_L_eq]
  refine ⟨fun n => ?_, best_tendsto _ mf hc b a0 (min_le_right _ _) (valid θ) (v0 θ) (tight θ)⟩
  refine (best_honest _ mf hc b a0 (min_le_right _ _) (valid θ) (v0 θ) n).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (div_le_self a0.le ?_).trans (min_le_left _ _)
  exact one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

end

end Full
