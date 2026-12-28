import Full.Appendix.Sweep5
import Full.MainRates

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

set_option linter.unusedSectionVars false
noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] {T : Tree}

def sw_one (α κ : ℝ) (n : ℕ) (f G : 𝒳 × Path T → ℝ) (y : (Fin n → 𝒳 × Path T) × (Fin n → Bool)) : ℝ :=
  max 0 ((∑ j, sw_A n f G (y.1 j)) / n - κ - 1 * Real.sqrt (1 / (α / 2 * n)) -
    (2 * ∑ j : Fin n, sw_Z n j f G (y.2 j) (y.1 j) + 4 * (2 * Real.log n) / (α / 2)) / n)

section
variable {f G : 𝒳 × Path T → ℝ} (mf : Measurable f) (mG : Measurable G) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
  (hG : ∀ y, G y ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (hn : 2 ≤ n) {s : Start 𝒳} (hs : s.Prob) {q : Dyn 𝒳 T} {κ : ℝ}
  (hκ : ∀ x, sw_c0 q f G x = κ)

include mf mG in
theorem sw_one_meas (α κ : ℝ) (n : ℕ) : Measurable (sw_one (𝒳 := 𝒳) (T := T) α κ n f G) := by
  have h1 : Measurable fun y : (Fin n → 𝒳 × Path T) × (Fin n → Bool) => ∑ j, sw_A n f G (y.1 j) :=
    Finset.measurable_fun_sum _ fun j _ => (sw_A_meas mf mG n).comp ((measurable_pi_apply j).comp measurable_fst)
  have h2 : Measurable fun y : (Fin n → 𝒳 × Path T) × (Fin n → Bool) => ∑ j : Fin n, sw_Z n j f G (y.2 j) (y.1 j) :=
    Finset.measurable_fun_sum _ fun j _ => by
      have a : Measurable fun y : (Fin n → 𝒳 × Path T) × (Fin n → Bool) => (y.1 j, y.2 j) :=
        ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
      exact (sw_Z_meas mf mG n j).comp a
  exact measurable_const.max ((((h1.div_const _).sub_const _).sub_const _).sub (((h2.const_mul 2).add_const _).div_const _))

include mf mG hf hG hn hs hκ in
theorem sw_one_honest {α : ℝ} (hα : 0 < α) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    (Measure.pi fun _ : Fin n => law μ p π) {w | V s q μ p π < sw_one α κ n f G (w, allBits (sweepThr n) π w)} ≤ ENNReal.ofReal α := by
  have n0 : (0:ℝ) < n := by have := sw_n2 hn; linarith
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have l0 : 0 < 2 * Real.log n := by have := Real.log_pos (show (1:ℝ) < n by have := sw_n2 hn; linarith); linarith
  have b1 := cheb_avg (ι := Fin n) (law μ p π) (sw_A_meas mf mG n) one_pos (fun y => unit_abs (sw_A_mem (G := G) hf n y)) (half_pos hα)
  have b2 := cheb_upper (ι := Fin n) (law μ p π) (g := fun i => sw_ZB n i f G π) (fun i => sw_ZB_meas mf mG π n i) l0
    (fun i y => sw_Z_nonneg hf hG hn _ _ _) (fun i y => sw_Z_le hf hG hn _ _ _) (half_pos hα)
  rw [Fintype.card_fin] at b1
  have val := sw_valid mf mG hf hG hn μ p π s hs q
  have ν := start_prob' s hs μ
  have ec : ∫ x, sw_c0 q f G x ∂(s.law μ) = κ := by simp_rw [hκ]; simp
  rw [ec] at val
  have mz := sw_Z_mean mf mG hf hG hn μ p π
  have V0 : 0 ≤ V s q μ p π := tv_nonneg _ _
  refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_)))
  · have hw' : V s q μ p π < sw_one α κ n f G (w, allBits (sweepThr n) π w) := hw
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    have c1 : ¬ (1 * Real.sqrt (1 / (α / 2 * n)) ≤ |(∑ i, sw_A n f G (w i)) / n - ∫ y, sw_A n f G y ∂(law μ p π)|) := hc.1
    have c2 : ¬ (2 * ∑ i : Fin n, sw_ZB n i f G π (w i) + 4 * (2 * Real.log n) / (α / 2) < ∑ i : Fin n, ∫ y, sw_ZB n i f G π y ∂(law μ p π)) := hc.2
    rw [not_le] at c1; rw [not_lt] at c2
    refine absurd hw' (not_lt.2 (max_le V0 ?_))
    have d1 := (abs_lt.1 c1).2
    rw [mz] at c2
    have d2 : ∫ y, sw_A n f G y ∂(law μ p π) - ∫ y, sw_H n f G π y ∂(law μ p π)
        ≤ (2 * ∑ i : Fin n, sw_ZB n i f G π (w i) + 4 * (2 * Real.log n) / (α / 2)) / n := by
      rw [le_div_iff₀ n0]; linarith
    change (∑ j, sw_A n f G (w j)) / n - κ - 1 * Real.sqrt (1 / (α / 2 * n)) -
      (2 * ∑ j : Fin n, sw_ZB n j f G π (w j) + 4 * (2 * Real.log n) / (α / 2)) / n ≤ _
    linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

include mf mG hf hG hn in
theorem sw_one_power {α β e : ℝ} (hβ : 0 < β) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T)
    {v : ℝ} (small : v - e ≤ ∫ y, sw_A n f G y ∂(law μ p π) - κ - 1 * Real.sqrt (1 / (β / 2 * n)) - 1 * Real.sqrt (1 / (α / 2 * n)) -
      (2 * ((n * (∫ y, sw_A n f G y ∂(law μ p π) - ∫ y, sw_H n f G π y ∂(law μ p π))) / (β / 2)) + 4 * (2 * Real.log n) / (α / 2)) / n) :
    ENNReal.ofReal (1 - β) ≤ (Measure.pi fun _ : Fin n => law μ p π) {w | v - e ≤ sw_one α κ n f G (w, allBits (sweepThr n) π w)} := by
  have n0 : (0:ℝ) < n := by have := sw_n2 hn; linarith
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have b1 := cheb_avg (ι := Fin n) (law μ p π) (sw_A_meas mf mG n) one_pos (fun y => unit_abs (sw_A_mem (G := G) hf n y)) (half_pos hβ)
  have b2 := markov_sum (ι := Fin n) (law μ p π) (g := fun i => sw_ZB n i f G π) (fun i => sw_ZB_meas mf mG π n i)
    (fun i y => sw_Z_nonneg hf hG hn _ _ _) (fun i y => sw_Z_le hf hG hn _ _ _) (half_pos hβ)
  rw [Fintype.card_fin] at b1
  rw [sw_Z_mean mf mG hf hG hn μ p π] at b2
  set E := {w : Fin n → 𝒳 × Path T | v - e ≤ sw_one α κ n f G (w, allBits (sweepThr n) π w)} with hE
  have bad : (Measure.pi fun _ : Fin n => law μ p π) Eᶜ ≤ ENNReal.ofReal β := by
    refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_)))
    · by_contra hc
      rw [Set.mem_union, not_or] at hc
      have c1 : ¬ (1 * Real.sqrt (1 / (β / 2 * n)) ≤ |(∑ i, sw_A n f G (w i)) / n - ∫ y, sw_A n f G y ∂(law μ p π)|) := hc.1
      have c2 : ¬ ((n * (∫ y, sw_A n f G y ∂(law μ p π) - ∫ y, sw_H n f G π y ∂(law μ p π))) / (β / 2) < ∑ i : Fin n, sw_ZB n i f G π (w i)) := hc.2
      rw [not_le] at c1; rw [not_lt] at c2
      refine hw ?_
      change v - e ≤ max 0 _
      refine le_trans ?_ (le_max_right _ _)
      have d1 := (abs_lt.1 c1).1
      change v - e ≤ (∑ j, sw_A n f G (w j)) / n - κ - 1 * Real.sqrt (1 / (α / 2 * n)) -
        (2 * ∑ j : Fin n, sw_ZB n j f G π (w j) + 4 * (2 * Real.log n) / (α / 2)) / n
      have d2 : (2 * ∑ j : Fin n, sw_ZB n j f G π (w j) + 4 * (2 * Real.log n) / (α / 2)) / n
        ≤ (2 * ((n * (∫ y, sw_A n f G y ∂(law μ p π) - ∫ y, sw_H n f G π y ∂(law μ p π))) / (β / 2)) + 4 * (2 * Real.log n) / (α / 2)) / n :=
        div_le_div_of_nonneg_right (by linarith) n0.le
      linarith
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have mE : MeasurableSet E := measurableSet_le measurable_const ((sw_one_meas mf mG α κ n).comp
    (measurable_id.prodMk (Measurable.of_eval fun j => (bit_meas π _).comp (measurable_pi_apply j))))
  rw [ENNReal.ofReal_sub _ hβ.le, ENNReal.ofReal_one]
  refine tsub_le_iff_right.2 ?_
  rw [← prob_add_prob_compl (μ := Measure.pi fun _ : Fin n => law μ p π) mE]
  exact add_le_add_right bad _

end

end Full
