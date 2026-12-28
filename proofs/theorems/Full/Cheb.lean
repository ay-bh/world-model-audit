import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y]

theorem coord_integral (P : Measure Y) [IsProbabilityMeasure P] {g : Y → ℝ} (mg : Measurable g) (i : ι) :
    ∫ w : ι → Y, g (w i) ∂(Measure.pi fun _ : ι => P) = ∫ y, g y ∂P := by
  have h := (measurePreserving_eval (fun _ : ι => P) i)
  exact (integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact mg.aestronglyMeasurable)).symm.trans (by rw [h.map_eq])

theorem coord_var (P : Measure Y) [IsProbabilityMeasure P] {g : Y → ℝ} (mg : Measurable g) (i : ι) :
    Var[fun w : ι → Y => g (w i); Measure.pi fun _ : ι => P] ≤ ∫ y, g y ^ 2 ∂P := by
  have h1 := variance_le_expectation_sq (μ := Measure.pi fun _ : ι => P) (X := fun w : ι → Y => g (w i))
    (mg.comp (measurable_pi_apply i)).aestronglyMeasurable
  have h2 := coord_integral (ι := ι) P (g := fun y => g y ^ 2) (mg.pow_const 2) i
  rw [← h2]; exact h1

theorem cheb (P : Measure Y) [IsProbabilityMeasure P] {g : ι → Y → ℝ} (mg : ∀ i, Measurable (g i)) {b : ℝ}
    (hg : ∀ i y, |g i y| ≤ b) {s : ℝ} (hs : ∑ i, ∫ y, g i y ^ 2 ∂P ≤ s) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : ι => P) {w | t ≤ |∑ i, g i (w i) - ∑ i, ∫ y, g i y ∂P|} ≤ ENNReal.ofReal (s / t ^ 2) := by
  have ml : ∀ i, MemLp (g i) 2 P := fun i =>
    MemLp.of_bound (mg i).aestronglyMeasurable b (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg i y)
  have mc : ∀ i, Measurable fun w : ι → Y => g i (w i) := fun i => (mg i).comp (measurable_pi_apply i)
  have mL : ∀ i, MemLp (fun w : ι → Y => g i (w i)) 2 (Measure.pi fun _ : ι => P) := fun i =>
    MemLp.of_bound (mc i).aestronglyMeasurable b (.of_forall fun w => by rw [Real.norm_eq_abs]; exact hg i _)
  have ind : iIndepFun (fun i (w : ι → Y) => g i (w i)) (Measure.pi fun _ : ι => P) :=
    iIndepFun_pi (X := g) fun i => (mg i).aemeasurable
  have mS : MemLp (fun w : ι → Y => ∑ i, g i (w i)) 2 (Measure.pi fun _ : ι => P) := memLp_finsetSum _ fun i _ => mL i
  have eS : ∫ w, ∑ i, g i (w i) ∂(Measure.pi fun _ : ι => P) = ∑ i, ∫ y, g i y ∂P := by
    rw [integral_finsetSum _ fun i _ => (mL i).integrable (by norm_num)]
    exact Finset.sum_congr rfl fun i _ => coord_integral P (mg i) i
  have v1 : Var[fun w : ι → Y => ∑ i, g i (w i); Measure.pi fun _ : ι => P] ≤ s := by
    have e : (fun w : ι → Y => ∑ i, g i (w i)) = ∑ i, fun w : ι → Y => g i (w i) := by
      funext w; simp [Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun i _ => mL i) fun i _ j _ hij => ind.indepFun hij]
    exact (Finset.sum_le_sum fun i _ => coord_var P (mg i) i).trans hs
  have key := meas_ge_le_variance_div_sq mS ht
  rw [eS] at key
  exact key.trans (ENNReal.ofReal_le_ofReal (by gcongr))

theorem cheb_avg (P : Measure Y) [IsProbabilityMeasure P] {g : Y → ℝ} (mg : Measurable g) {b : ℝ} (hb : 0 < b)
    (hg : ∀ y, |g y| ≤ b) [Nonempty ι] {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : ι => P) {w | b * Real.sqrt (1 / (δ * Fintype.card ι)) ≤
      |(∑ i, g (w i)) / Fintype.card ι - ∫ y, g y ∂P|} ≤ ENNReal.ofReal δ := by
  have N0 : (0:ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have r0 : 0 < Real.sqrt (1 / (δ * N)) := Real.sqrt_pos.2 (by positivity)
  have t0 : 0 < N * (b * Real.sqrt (1 / (δ * N))) := by positivity
  have sq : ∑ _i : ι, ∫ y, g y ^ 2 ∂P ≤ N * b ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ N0.le
    have : ∫ y, g y ^ 2 ∂P ≤ ∫ _y, b ^ 2 ∂P := by
      refine integral_mono_of_nonneg (.of_forall fun y => sq_nonneg _) (integrable_const _) (.of_forall fun y => ?_)
      change g y ^ 2 ≤ b ^ 2
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg y) 2
    simpa using this
  have key := cheb (ι := ι) P (g := fun _ => g) (fun _ => mg) (fun _ => hg) sq t0
  have e : N * b ^ 2 / (N * (b * Real.sqrt (1 / (δ * N)))) ^ 2 = δ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  rw [e] at key
  refine (measure_mono fun w hw => ?_).trans key
  have hw' : b * Real.sqrt (1 / (δ * N)) ≤ |(∑ i, g (w i)) / N - ∫ y, g y ∂P| := hw
  have e2 : ∑ i, g (w i) - ∑ _i : ι, ∫ y, g y ∂P = N * ((∑ i, g (w i)) / N - ∫ y, g y ∂P) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ N0.ne']
  change _ ≤ |∑ i, g (w i) - ∑ _i : ι, ∫ y, g y ∂P|
  rw [e2, abs_mul, abs_of_pos N0]
  exact mul_le_mul_of_nonneg_left hw' N0.le

theorem cheb_upper (P : Measure Y) [IsProbabilityMeasure P] {g : ι → Y → ℝ} (mg : ∀ i, Measurable (g i)) {b : ℝ}
    (hb : 0 < b) (g0 : ∀ i y, 0 ≤ g i y) (hg : ∀ i y, g i y ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : ι => P) {w | 2 * ∑ i, g i (w i) + 4 * b / δ < ∑ i, ∫ y, g i y ∂P} ≤ ENNReal.ofReal δ := by
  set m := ∑ i, ∫ y, g i y ∂P with hm
  by_cases hs : m ≤ 4 * b / δ
  · have : {w : ι → Y | 2 * ∑ i, g i (w i) + 4 * b / δ < m} = ∅ := Set.eq_empty_of_forall_notMem fun w hw => by
      have hw' : 2 * ∑ i, g i (w i) + 4 * b / δ < m := hw
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => g0 i (w i)
      linarith
    rw [this, measure_empty]; exact zero_le
  · push Not at hs
    have m0 : 0 < m := lt_trans (by positivity) hs
    have ab : ∀ i y, |g i y| ≤ b := fun i y => by rw [abs_of_nonneg (g0 i y)]; exact hg i y
    have ii : ∀ i, Integrable (g i) P := fun i =>
      Integrable.of_bound (mg i).aestronglyMeasurable b (.of_forall fun y => by rw [Real.norm_eq_abs]; exact ab i y)
    have sq : ∑ i, ∫ y, g i y ^ 2 ∂P ≤ b * m := by
      rw [hm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun y => sq_nonneg _) ((ii i).const_mul b) (.of_forall fun y => ?_)
      change g i y ^ 2 ≤ b * g i y
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (hg i y) (g0 i y)
    have key := cheb (ι := ι) P mg ab sq (t := m / 2) (by positivity)
    refine (measure_mono fun w hw => ?_).trans (key.trans (ENNReal.ofReal_le_ofReal ?_))
    · have hw' : 2 * ∑ i, g i (w i) + 4 * b / δ < m := hw
      have : 0 < 4 * b / δ := by positivity
      change m / 2 ≤ |∑ i, g i (w i) - m|
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · rw [div_lt_iff₀ hδ] at hs
      rw [div_le_iff₀ (by positivity)]
      nlinarith

theorem markov_sum (P : Measure Y) [IsProbabilityMeasure P] {g : ι → Y → ℝ} (mg : ∀ i, Measurable (g i)) {b : ℝ}
    (g0 : ∀ i y, 0 ≤ g i y) (hg : ∀ i y, g i y ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : ι => P) {w | (∑ i, ∫ y, g i y ∂P) / δ < ∑ i, g i (w i)} ≤ ENNReal.ofReal δ := by
  set m := ∑ i, ∫ y, g i y ∂P with hm
  have mc : ∀ i, Measurable fun w : ι → Y => g i (w i) := fun i => (mg i).comp (measurable_pi_apply i)
  have ic : ∀ i, Integrable (fun w : ι → Y => g i (w i)) (Measure.pi fun _ : ι => P) := fun i =>
    Integrable.of_bound (mc i).aestronglyMeasurable b (.of_forall fun w => by rw [Real.norm_of_nonneg (g0 i _)]; exact hg i _)
  have iS : Integrable (fun w : ι → Y => ∑ i, g i (w i)) (Measure.pi fun _ : ι => P) := integrable_finsetSum _ fun i _ => ic i
  have eS : ∫ w, ∑ i, g i (w i) ∂(Measure.pi fun _ : ι => P) = m := by
    rw [integral_finsetSum _ fun i _ => ic i]
    exact Finset.sum_congr rfl fun i _ => coord_integral P (mg i) i
  have S0 : ∀ w : ι → Y, 0 ≤ ∑ i, g i (w i) := fun w => Finset.sum_nonneg fun i _ => g0 i _
  have m0 : 0 ≤ m := Finset.sum_nonneg fun i _ => integral_nonneg (g0 i)
  rcases m0.eq_or_lt with h0 | h0
  · rw [← h0] at eS
    have z := (integral_eq_zero_iff_of_nonneg S0 iS).1 eS
    rw [← h0, zero_div]
    have : (Measure.pi fun _ : ι => P) {w | 0 < ∑ i, g i (w i)} = 0 := by
      refine measure_mono_null (fun w hw => ?_) (ae_iff.1 z)
      have hw' : 0 < ∑ i, g i (w i) := hw
      exact ne_of_gt hw'
    rw [this]; exact zero_le
  · have k := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi fun _ : ι => P) (.of_forall S0) iS (m / δ)
    rw [eS] at k
    have q0 : 0 < m / δ := by positivity
    have : (Measure.pi fun _ : ι => P).real {w | m / δ ≤ ∑ i, g i (w i)} ≤ δ := by
      rw [← le_div_iff₀' q0] at k
      refine k.trans (le_of_eq ?_); field_simp
    refine (measure_mono fun w hw => ?_).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le).2 this)
    have hw' : m / δ < ∑ i, g i (w i) := hw
    exact hw'.le

end Full
