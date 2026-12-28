import Full.Appendix.LossConf

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {Y : Type} [MeasurableSpace Y] {m k : ℕ}

def sq_L (m k : ℕ) (r b δ : ℝ) (s : Fin m → ℝ) (z : Fin k → ℝ) : ℝ :=
  (∑ i, s i) / m - r * Real.sqrt (Real.log (1/δ) / (2*m)) - lo_U k b δ z

theorem lo_U_meas (k : ℕ) (b δ : ℝ) : Measurable (lo_U k b δ) := by
  have h : Measurable fun z : Fin k → ℝ => ∑ i, Real.log (1 - z i / (2*b)) :=
    Finset.measurable_fun_sum _ fun i _ => Real.measurable_log.comp (measurable_const.sub ((measurable_pi_apply i).div_const _))
  exact measurable_const.mul (measurable_const.sub (Real.measurable_exp.comp ((measurable_const.add h).div_const _)))

theorem sq_L_meas (m k : ℕ) (r b δ : ℝ) {X : Type*} [MeasurableSpace X] {s : Fin m → X → ℝ} {z : Fin k → X → ℝ}
    (hs : ∀ i, Measurable (s i)) (hz : ∀ i, Measurable (z i)) : Measurable fun x => sq_L m k r b δ (fun i => s i x) fun i => z i x := by
  unfold sq_L
  exact (((Finset.measurable_fun_sum _ fun i _ => hs i).div_const _).sub measurable_const).sub ((lo_U_meas k b δ).comp (Measurable.of_eval hz))

section
variable (P : Measure Y) [IsProbabilityMeasure P] {S : Y → ℝ} (mS : Measurable S) {l u : ℝ} (lu : l < u) (hS : ∀ y, S y ∈ Set.Icc l u)
  (hm : 0 < m) {J : Fin k → Fin m} (hJ : Function.Injective J) (hk : 0 < k) {Z : Fin k → Y → ℝ} (mZ : ∀ i, Measurable (Z i))
  {b : ℝ} (hb : 0 < b) (hZ : ∀ i y, Z i y ∈ Set.Icc 0 b) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1)
include mS lu hS hm hk hb hZ

include hJ mZ δ0 δ1 in

theorem sq_cover {W : ℝ} (hW : ∫ y, S y ∂P - (∑ i, ∫ y, Z i y ∂P) / k ≤ W) :
    (Measure.pi fun _ : Fin m => P) {w | W < sq_L m k (u - l) b δ (fun i => S (w i)) fun i => Z i (w (J i))} ≤ ENNReal.ofReal (2 * δ) := by
  have b1 := lo_hoeff P mS lu hS hm δ0 δ1
  have b2 := lo_upper P hJ hk mZ hb hZ δ0
  rw [two_mul, ENNReal.ofReal_add δ0.le δ0.le]
  refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans (add_le_add b1 b2))
  by_contra hc
  obtain ⟨c1, c2⟩ := not_or.1 hc
  have c1' : ¬ ∫ y, S y ∂P + (u - l) * Real.sqrt (Real.log (1/δ) / (2*m)) ≤ (∑ i, S (w i)) / m := c1
  have c2' : ¬ lo_U k b δ (fun i => Z i (w (J i))) < (∑ i, ∫ y, Z i y ∂P) / k := c2
  push Not at c1' c2'
  have hw' : W < (∑ i, S (w i)) / m - (u - l) * Real.sqrt (Real.log (1/δ) / (2*m)) - lo_U k b δ (fun i => Z i (w (J i))) := hw
  linarith

theorem sq_power (h0 : ∀ i y, Z i y = 0) {β : ℝ} (β0 : 0 < β) (β1 : β ≤ 1) {v : ℝ}
    (hv : v + (u - l) * Real.sqrt (Real.log (1/β) / (2*m)) + (u - l) * Real.sqrt (Real.log (1/δ) / (2*m)) + 2 * b * Real.log (1/δ) / k < ∫ y, S y ∂P) :
    (Measure.pi fun _ : Fin m => P) {w | sq_L m k (u - l) b δ (fun i => S (w i)) (fun i => Z i (w (J i))) ≤ v} ≤ ENNReal.ofReal β := by
  refine (measure_mono fun w hw => ?_).trans (lo_hoeff' P mS lu hS hm β0 β1)
  have hw' : (∑ i, S (w i)) / m - (u - l) * Real.sqrt (Real.log (1/δ) / (2*m)) - lo_U k b δ (fun i => Z i (w (J i))) ≤ v := hw
  have h1 := lo_U_le hb hk (δ := δ) (z := fun i => Z i (w (J i))) fun i => hZ i _
  have h2 : ∑ i, Z i (w (J i)) = 0 := Finset.sum_eq_zero fun i _ => h0 i _
  rw [h2, zero_div, mul_zero, zero_add] at h1
  change (∑ i, S (w i)) / m ≤ ∫ y, S y ∂P - (u - l) * Real.sqrt (Real.log (1/β) / (2*m))
  linarith

end

theorem sq_log80 : Real.log (1 / (1/80)) ≤ 4.409 ∧ 0 ≤ Real.log (1 / (1/80)) := by
  refine ⟨?_, Real.log_nonneg (by norm_num)⟩
  have e : (1 / (1/80) : ℝ) = 2 ^ 6 * 1.25 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.25 by norm_num)
  have h2 := Real.log_two_lt_d9
  norm_num at h1 h2 ⊢; linarith

theorem sq_log40 : Real.log (1 / (1/40)) ≤ 3.716 := by
  have e : (1 / (1/40) : ℝ) = 2 ^ 5 * 1.25 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.25 by norm_num)
  have h2 := Real.log_two_lt_d9
  norm_num at h1 h2 ⊢; linarith

theorem sq_s80 : Real.sqrt (Real.log (1 / (1/80)) / (2 * (262144 : ℕ))) ≤ 0.00291 := by
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  rw [div_le_iff₀ (by norm_num)]
  refine sq_log80.1.trans ?_
  norm_num

theorem sq_s40 : Real.sqrt (Real.log (1 / (1/40)) / (2 * (262144 : ℕ))) ≤ 0.00267 := by
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  rw [div_le_iff₀ (by norm_num)]
  refine sq_log40.trans ?_
  norm_num

theorem sq_u80 {b : ℝ} (hb : 0 ≤ b) : 2 * b * Real.log (1 / (1/80)) / (4096 : ℕ) ≤ b * 0.0021529 := by
  rw [div_le_iff₀ (by norm_num)]
  have := mul_le_mul_of_nonneg_left sq_log80.1 hb
  norm_num at this ⊢; linarith

end Full
