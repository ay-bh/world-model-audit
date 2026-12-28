import Full.Conc

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {Y : Type} [MeasurableSpace Y] {m k : ℕ}

theorem lo_hoeff (P : Measure Y) [IsProbabilityMeasure P] {S : Y → ℝ} (mS : Measurable S) {l u : ℝ} (lu : l < u)
    (hS : ∀ y, S y ∈ Set.Icc l u) (hm : 0 < m) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin m => P) {w | ∫ y, S y ∂P + (u - l) * Real.sqrt (Real.log (1/δ) / (2*m)) ≤ (∑ i, S (w i)) / m}
      ≤ ENNReal.ofReal δ := by
  have m0 : (0:ℝ) < m := Nat.cast_pos.2 hm
  have c0 : 0 < (u - l) / 2 := by linarith
  have L0 : 0 ≤ Real.log (1/δ) := Real.log_nonneg (by rw [le_div_iff₀ δ0]; linarith)
  have iS : Integrable S P := Integrable.of_bound mS.aestronglyMeasurable (max |l| |u|) (.of_forall fun y => abs_le_max_abs_abs (hS y).1 (hS y).2)
  have h := hoeffding P (f := fun y => S y - (l+u)/2) (mS.sub_const _) c0 (fun y => abs_le.2 ⟨by linarith [(hS y).1], by linarith [(hS y).2]⟩) hm
    (t := (u - l) * Real.sqrt (Real.log (1/δ) / (2*m))) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have e : Real.exp (-(m * ((u - l) * Real.sqrt (Real.log (1/δ) / (2*m))) ^ 2) / (2 * ((u - l) / 2) ^ 2)) = δ := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : -(m * ((u - l) ^ 2 * (Real.log (1/δ) / (2*m)))) / (2 * ((u - l) / 2) ^ 2) = Real.log δ := by
      have : u - l ≠ 0 := by linarith
      rw [one_div, Real.log_inv]; field_simp
    rw [this, Real.exp_log δ0]
  rw [e] at h
  refine (measure_mono fun w hw => ?_).trans h
  have hw' : ∫ y, S y ∂P + (u - l) * Real.sqrt (Real.log (1/δ) / (2*m)) ≤ (∑ i, S (w i)) / m := hw
  change ∫ y, (S y - (l+u)/2) ∂P + _ ≤ (∑ i, (S (w i) - (l+u)/2)) / m
  rw [integral_sub iS (integrable_const _), Finset.sum_sub_distrib, sub_div]
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e2 : (m:ℝ) * ((l+u)/2) / m = (l+u)/2 := by field_simp
  rw [e2]; linarith

theorem lo_hoeff' (P : Measure Y) [IsProbabilityMeasure P] {S : Y → ℝ} (mS : Measurable S) {l u : ℝ} (lu : l < u)
    (hS : ∀ y, S y ∈ Set.Icc l u) (hm : 0 < m) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin m => P) {w | (∑ i, S (w i)) / m ≤ ∫ y, S y ∂P - (u - l) * Real.sqrt (Real.log (1/δ) / (2*m))}
      ≤ ENNReal.ofReal δ := by
  have h := lo_hoeff P (S := fun y => - S y) mS.neg (l := -u) (u := -l) (by linarith) (fun y => ⟨neg_le_neg (hS y).2, neg_le_neg (hS y).1⟩) hm δ0 δ1
  refine (measure_mono fun w hw => ?_).trans h
  have hw' : (∑ i, S (w i)) / m ≤ ∫ y, S y ∂P - (u - l) * Real.sqrt (Real.log (1/δ) / (2*m)) := hw
  change ∫ y, - S y ∂P + (-l - -u) * _ ≤ (∑ i, - S (w i)) / m
  rw [integral_neg, Finset.sum_neg_distrib, neg_div, show -l - -u = u - l by ring]; linarith

theorem lo_markov (P : Measure Y) [IsProbabilityMeasure P] {J : Fin k → Fin m} (hJ : Function.Injective J) {h : Fin k → Y → ℝ}
    (mh : ∀ i, Measurable (h i)) (h0 : ∀ i y, 0 ≤ h i y) (ih : ∀ i, Integrable (h i) P) {a : Fin k → ℝ} (a0 : ∀ i, 0 < a i)
    (ha : ∀ i, ∫ y, h i y ∂P ≤ a i) {δ : ℝ} (δ0 : 0 < δ) :
    (Measure.pi fun _ : Fin m => P) {w | (∏ i, a i) / δ ≤ ∏ i, h i (w (J i))} ≤ ENNReal.ofReal δ := by
  have A0 : 0 < ∏ i, a i := Finset.prod_pos fun i _ => a0 i
  have ind : iIndepFun (fun (i : Fin k) (w : Fin m → Y) => ENNReal.ofReal (h i (w (J i)))) (Measure.pi fun _ : Fin m => P) := by
    have h1 : iIndepFun (fun (c : Fin m) (w : Fin m → Y) => w c) (Measure.pi fun _ : Fin m => P) :=
      iIndepFun_pi (X := fun _ u => u) fun _ => aemeasurable_id
    exact (h1.precomp hJ).comp (fun i y => ENNReal.ofReal (h i y)) fun i => (mh i).ennreal_ofReal
  have mm : ∀ i : Fin k, Measurable fun w : Fin m → Y => ENNReal.ofReal (h i (w (J i))) := fun i =>
    ((mh i).comp (measurable_pi_apply _)).ennreal_ofReal
  have e : ∫⁻ w, ∏ i, ENNReal.ofReal (h i (w (J i))) ∂(Measure.pi fun _ : Fin m => P) ≤ ENNReal.ofReal (∏ i, a i) := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ ind mm, ENNReal.ofReal_prod_of_nonneg fun i _ => (a0 i).le]
    refine Finset.prod_le_prod fun i _ => ?_
    rw [(measurePreserving_eval (fun _ : Fin m => P) (J i)).lintegral_comp (mh i).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (ih i) (.of_forall (h0 i))]
    exact ENNReal.ofReal_le_ofReal (ha i)
  have mk := mul_meas_ge_le_lintegral₀ (μ := Measure.pi fun _ : Fin m => P) (f := fun w => ∏ i, ENNReal.ofReal (h i (w (J i))))
    (Finset.measurable_fun_prod _ fun i _ => mm i).aemeasurable (ENNReal.ofReal ((∏ i, a i) / δ))
  have q0 : ENNReal.ofReal ((∏ i, a i) / δ) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have e2 : ENNReal.ofReal (∏ i, a i) = ENNReal.ofReal ((∏ i, a i) / δ) * ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  refine (measure_mono fun w hw => ?_).trans ((ENNReal.mul_le_mul_iff_right q0 ENNReal.ofReal_ne_top).1 (mk.trans (e.trans_eq e2)))
  have hw' : (∏ i, a i) / δ ≤ ∏ i, h i (w (J i)) := hw
  change ENNReal.ofReal ((∏ i, a i) / δ) ≤ ∏ i, ENNReal.ofReal (h i (w (J i)))
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => h0 i _]
  exact ENNReal.ofReal_le_ofReal hw'

def lo_U (k : ℕ) (b δ : ℝ) (z : Fin k → ℝ) : ℝ :=
  2 * b * (1 - Real.exp ((Real.log δ + ∑ i, Real.log (1 - z i / (2*b))) / k))

theorem lo_upper (P : Measure Y) [IsProbabilityMeasure P] {J : Fin k → Fin m} (hJ : Function.Injective J) (hk : 0 < k) {Z : Fin k → Y → ℝ}
    (mZ : ∀ i, Measurable (Z i)) {b : ℝ} (hb : 0 < b) (hZ : ∀ i y, Z i y ∈ Set.Icc 0 b) {δ : ℝ} (δ0 : 0 < δ) :
    (Measure.pi fun _ : Fin m => P) {w | lo_U k b δ (fun i => Z i (w (J i))) < (∑ i, ∫ y, Z i y ∂P) / k} ≤ ENNReal.ofReal δ := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  have x0 : ∀ i y, Z i y / (2*b) ∈ Set.Icc (0:ℝ) (1/2) := fun i y =>
    ⟨div_nonneg (hZ i y).1 (by linarith), by rw [div_le_iff₀ (by linarith)]; linarith [(hZ i y).2]⟩
  have iZ : ∀ i, Integrable (Z i) P := fun i => Integrable.of_bound (mZ i).aestronglyMeasurable b
    (.of_forall fun y => by rw [Real.norm_of_nonneg (hZ i y).1]; exact (hZ i y).2)
  have ie : ∀ i, ∫ y, (1 - Z i y / (2*b)) ∂P = 1 - (∫ y, Z i y ∂P) / (2*b) := fun i => by
    rw [integral_sub (integrable_const 1) ((iZ i).div_const _), integral_div]; simp
  have z1 : ∀ i, (∫ y, Z i y ∂P) ≤ b := fun i => by
    have := integral_mono (iZ i) (integrable_const b) fun y => (hZ i y).2
    simpa using this
  have a0 : ∀ i, 0 < 1 - (∫ y, Z i y ∂P) / (2*b) := fun i => by
    have : (∫ y, Z i y ∂P) / (2*b) ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith [z1 i]
    linarith
  have key := lo_markov P hJ (h := fun i y => 1 - Z i y / (2*b)) (fun i => measurable_const.sub ((mZ i).div_const _))
    (fun i y => by linarith [(x0 i y).2]) (fun i => (integrable_const 1).sub ((iZ i).div_const _)) a0 (fun i => (ie i).le) δ0
  refine (measure_mono fun w hw => ?_).trans key
  have hw' : lo_U k b δ (fun i => Z i (w (J i))) < (∑ i, ∫ y, Z i y ∂P) / k := hw
  change (∏ i, (1 - (∫ y, Z i y ∂P) / (2*b))) / δ ≤ ∏ i, (1 - Z i (w (J i)) / (2*b))
  set v := (∑ i, ∫ y, Z i y ∂P) / k with hv
  have xp : ∀ i, 0 < 1 - Z i (w (J i)) / (2*b) := fun i => by linarith [(x0 i (w (J i))).2]

  have vb : v ≤ b := by
    rw [hv, div_le_iff₀ k0]
    calc ∑ i, ∫ y, Z i y ∂P ≤ ∑ _i : Fin k, b := Finset.sum_le_sum fun i _ => z1 i
      _ = b * k := by simp [mul_comm]
  have r0 : 0 < 1 - v / (2*b) := by
    have : v / (2*b) ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have am : ∏ i, (1 - (∫ y, Z i y ∂P) / (2*b)) ≤ (1 - v / (2*b)) ^ k := by
    have h1 : ∏ i, ((1 - (∫ y, Z i y ∂P) / (2*b)) / (1 - v / (2*b))) ≤ 1 := by
      calc _ ≤ ∏ i, Real.exp ((1 - (∫ y, Z i y ∂P) / (2*b)) / (1 - v / (2*b)) - 1) :=
            Finset.prod_le_prod₀ (fun i _ => (div_pos (a0 i) r0).le) fun i _ => by
              linarith [Real.add_one_le_exp ((1 - (∫ y, Z i y ∂P) / (2*b)) / (1 - v / (2*b)) - 1)]
        _ = 1 := by
          rw [← Real.exp_sum, Real.exp_eq_one_iff, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have : ∑ i, ∫ y, Z i y ∂P = v * k := by rw [hv]; field_simp
          rw [this]
          have h2 : (k:ℝ) - v * k / (2*b) = k * (1 - v / (2*b)) := by ring
          rw [h2, mul_div_assoc, div_self r0.ne']; ring
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_le_one (pow_pos r0 k)] at h1
    exact h1

  unfold lo_U at hw'
  set E := (Real.log δ + ∑ i, Real.log (1 - Z i (w (J i)) / (2*b))) / k with hE
  have h2 : 1 - v / (2*b) < Real.exp E := by
    have : 1 - Real.exp E < v / (2*b) := by rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have h3 : Real.exp E ^ k = δ * ∏ i, (1 - Z i (w (J i)) / (2*b)) := by
    rw [← Real.exp_natCast_mul, hE, mul_div_cancel₀ _ k0.ne', Real.exp_add, Real.exp_log δ0, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => Real.exp_log (xp i)
  have h4 : (1 - v / (2*b)) ^ k ≤ Real.exp E ^ k := pow_le_pow_left₀ r0.le h2.le k
  rw [div_le_iff₀ δ0, mul_comm _ δ]
  rw [h3] at h4; exact am.trans h4

theorem lo_U_le {b δ : ℝ} (hb : 0 < b) (hk : 0 < k) {z : Fin k → ℝ} (hz : ∀ i, z i ∈ Set.Icc 0 b) :
    lo_U k b δ z ≤ 2 * ((∑ i, z i) / k) + 2 * b * Real.log (1/δ) / k := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  have h1 : ∀ i, -(2 * (z i / (2*b))) ≤ Real.log (1 - z i / (2*b)) := fun i => by
    have x0 : 0 ≤ z i / (2*b) := div_nonneg (hz i).1 (by linarith)
    have x1 : z i / (2*b) ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith [(hz i).2]
    set x := z i / (2*b)
    have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
    refine le_trans ?_ h2
    have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have h2 : -(∑ i, z i / b) ≤ ∑ i, Real.log (1 - z i / (2*b)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => le_trans (le_of_eq ?_) (h1 i)
    field_simp
  have h3 := Real.add_one_le_exp ((Real.log δ + ∑ i, Real.log (1 - z i / (2*b))) / k)
  have h4 : 1 - Real.exp ((Real.log δ + ∑ i, Real.log (1 - z i / (2*b))) / k) ≤ (Real.log (1/δ) + ∑ i, z i / b) / k := by
    have : (Real.log δ + ∑ i, Real.log (1 - z i / (2*b))) / k ≥ (Real.log δ - ∑ i, z i / b) / k :=
      div_le_div_of_nonneg_right (by linarith) k0.le
    have e : (Real.log (1/δ) + ∑ i, z i / b) / k = - ((Real.log δ - ∑ i, z i / b) / k) := by rw [one_div, Real.log_inv]; ring
    rw [e]; linarith
  unfold lo_U
  refine (mul_le_mul_of_nonneg_left h4 (by linarith)).trans (le_of_eq ?_)
  rw [← Finset.sum_div]; field_simp; ring

theorem lo_mean_upper (P : Measure Y) [IsProbabilityMeasure P] {J : Fin k → Fin m} (hJ : Function.Injective J) (hk : 0 < k) {Z : Fin k → Y → ℝ}
    (mZ : ∀ i, Measurable (Z i)) {b : ℝ} (hb : 0 < b) (hZ : ∀ i y, Z i y ∈ Set.Icc 0 b) {δ : ℝ} (δ0 : 0 < δ) :
    (Measure.pi fun _ : Fin m => P) {w | (Real.exp 1 - 1) * ((∑ i, ∫ y, Z i y ∂P) / k) + b * Real.log (1/δ) / k ≤ (∑ i, Z i (w (J i))) / k}
      ≤ ENNReal.ofReal δ := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  have iZ : ∀ i, Integrable (Z i) P := fun i => Integrable.of_bound (mZ i).aestronglyMeasurable b
    (.of_forall fun y => by rw [Real.norm_of_nonneg (hZ i y).1]; exact (hZ i y).2)
  have x0 : ∀ i y, Z i y / b ∈ Set.Icc (0:ℝ) 1 := fun i y => ⟨div_nonneg (hZ i y).1 hb.le, (div_le_one hb).2 (hZ i y).2⟩
  have cv : ∀ i y, Real.exp (Z i y / b) ≤ 1 + (Real.exp 1 - 1) * (Z i y / b) := fun i y => by
    have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) (sub_nonneg.2 (x0 i y).2) (x0 i y).1 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
    linarith
  have mE : ∀ i, Measurable fun y => Real.exp (Z i y / b) := fun i => Real.measurable_exp.comp ((mZ i).div_const _)
  have iE : ∀ i, Integrable (fun y => Real.exp (Z i y / b)) P := fun i => Integrable.of_bound (mE i).aestronglyMeasurable (Real.exp 1)
    (.of_forall fun y => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (x0 i y).2)
  have key := lo_markov P hJ mE (fun i y => (Real.exp_pos _).le) iE (a := fun i => Real.exp ((Real.exp 1 - 1) * ((∫ y, Z i y ∂P) / b)))
    (fun i => Real.exp_pos _) (fun i => by
      have h1 : ∫ y, Real.exp (Z i y / b) ∂P ≤ ∫ y, (1 + (Real.exp 1 - 1) * (Z i y / b)) ∂P :=
        integral_mono (iE i) ((integrable_const 1).add (((iZ i).div_const _).const_mul _)) (cv i)
      have h2 : ∫ y, (1 + (Real.exp 1 - 1) * (Z i y / b)) ∂P = 1 + (Real.exp 1 - 1) * ((∫ y, Z i y ∂P) / b) := by
        rw [integral_add (integrable_const 1) (((iZ i).div_const _).const_mul _), integral_const_mul, integral_div]; simp
      rw [h2] at h1
      linarith [Real.add_one_le_exp ((Real.exp 1 - 1) * ((∫ y, Z i y ∂P) / b))]) δ0
  refine (measure_mono fun w hw => ?_).trans key
  have hw' : (Real.exp 1 - 1) * ((∑ i, ∫ y, Z i y ∂P) / k) + b * Real.log (1/δ) / k ≤ (∑ i, Z i (w (J i))) / k := hw
  change (∏ i, Real.exp ((Real.exp 1 - 1) * ((∫ y, Z i y ∂P) / b))) / δ ≤ ∏ i, Real.exp (Z i (w (J i)) / b)
  rw [← Real.exp_sum, ← Real.exp_sum, div_eq_mul_one_div, ← Real.exp_log (show 0 < 1/δ by positivity), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div, le_div_iff₀ hb]
  have h5 := mul_le_mul_of_nonneg_right hw' k0.le
  rw [div_mul_cancel₀ _ k0.ne'] at h5
  refine le_trans (le_of_eq ?_) h5
  field_simp

end Full
