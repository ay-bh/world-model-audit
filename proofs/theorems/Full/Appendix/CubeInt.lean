import Full.Appendix.CubeBump

open MeasureTheory
open scoped BigOperators Topology ENNReal

noncomputable section
namespace Full

variable {m : ℕ}

def sq_h (y : ℝ) : ℝ := max 0 (1 - (512 * |y - 1/2|) ^ 2)

theorem sq_h_mem (y : ℝ) : sq_h y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [sq_nonneg (512 * |y - 1/2|)])⟩

theorem sq_h_cont : Continuous sq_h := by unfold sq_h; fun_prop

theorem sq_h_int : ∫ y : unitInterval, sq_h y ≤ 1/384 := by
  have h1 : ∫ y : unitInterval, sq_h y = ∫ y in unitInterval, sq_h y :=
    unitInterval.measurePreserving_subtypeVal.integral_comp unitInterval.measurableEmbedding_subtypeVal sq_h
  let I : Set ℝ := Set.Icc (1/2 - 1/512) (1/2 + 1/512)
  have hI : I ⊆ unitInterval := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h2 : ∫ y in unitInterval, sq_h y = ∫ y in I, sq_h y := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hI fun y hy => ?_
    have h3 : 1/512 < |y - 1/2| := by
      by_contra hn
      push Not at hn
      obtain ⟨a, b⟩ := abs_le.1 hn
      exact hy.2 ⟨by linarith, by linarith⟩
    unfold sq_h
    refine max_eq_left ?_
    nlinarith
  have h4 : ∫ y in I, sq_h y = ∫ y in I, (1 - 512 ^ 2 * (y - 1/2) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    have h3 : |y - 1/2| ≤ 1/512 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h5 := abs_nonneg (y - 1/2)
    have h6 : (512 * |y - 1/2|) ^ 2 = 512 ^ 2 * (y - 1/2) ^ 2 := by rw [mul_pow, sq_abs]
    change max 0 (1 - (512 * |y - 1/2|) ^ 2) = _
    rw [max_eq_right (by nlinarith), h6]
  rw [h1, h2, h4]
  change ∫ y in Set.Icc (1/2 - 1/512 : ℝ) (1/2 + 1/512), _ ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have d : ∀ y ∈ Set.uIcc (1/2 - 1/512 : ℝ) (1/2 + 1/512),
      HasDerivAt (fun y : ℝ => y - 512 ^ 2 * ((y - 1/2) ^ 3 / 3)) (1 - 512 ^ 2 * (y - 1/2) ^ 2) y := fun y _ => by
    have a : HasDerivAt (fun y : ℝ => (y - 1/2) ^ 3) (3 * (y - 1/2) ^ 2) y := by
      have a0 := ((hasDerivAt_id' y).sub_const (1/2)).fun_pow 3
      refine a0.congr_deriv ?_
      norm_num
    have b := (hasDerivAt_id' y).fun_sub ((a.div_const 3).const_mul (512 ^ 2))
    exact b.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

def sq_eta (m : ℕ) : ℝ := 1024 * sqe + 512 * (m / sqL)

theorem sq_eta0 : 0 ≤ sq_eta m := by
  have h1 := sqe_pos
  have h2 := sqL_pos
  unfold sq_eta; positivity

theorem sq_a_low (hm : m ≠ 0) (x : Cub m) : 1 - ∑ j, sq_h (x j) - 2 * sq_eta m ≤ sq_a x ^ 2 := by
  have m0 : 0 < m := Nat.pos_of_ne_zero hm
  have mR : (0:ℝ) < m := Nat.cast_pos.2 m0
  have L0 := sqL_pos
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j : Fin m => |pt x j - 1/2|) ⟨⟨0, m0⟩, Finset.mem_univ _⟩
  set d := |pt x i - 1/2| with hd
  have d0 : 0 ≤ d := abs_nonneg _
  have e : sq_S (cellOf (pt x)) (pt x) = ∑ j, Real.exp (-sqL * |pt x j - 1/2|) := by
    unfold sq_S
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    unfold sg cellOf
    by_cases h : 1/2 < pt x j
    · simp only [h, decide_true, ite_true, one_mul]; rw [abs_of_pos (by linarith)]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [abs_of_nonpos (by linarith)]; ring
  have S1 : sq_S (cellOf (pt x)) (pt x) ≤ m * Real.exp (-sqL * d) := by
    rw [e]
    calc ∑ j, Real.exp (-sqL * |pt x j - 1/2|) ≤ ∑ _j : Fin m, Real.exp (-sqL * d) :=
          Finset.sum_le_sum fun j _ => Real.exp_le_exp.2 (by nlinarith [hi j (Finset.mem_univ j)])
      _ = _ := by simp
  have l1 : Real.log (sq_S (cellOf (pt x)) (pt x)) ≤ m - sqL * d := by
    refine (Real.log_le_log (sq_S_pos hm _ _) S1).trans ?_
    rw [Real.log_mul mR.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos mR]
  have l2 : d - m / sqL ≤ sq_m (cellOf (pt x)) (pt x) := by
    unfold sq_m
    have : Real.log (sq_S (cellOf (pt x)) (pt x)) / sqL ≤ (m - sqL * d) / sqL := div_le_div_of_nonneg_right l1 L0.le
    have e2 : (m - sqL * d) / sqL = m / sqL - d := by field_simp
    rw [e2] at this; linarith
  have a1 : min (512 * d) 1 - sq_eta m ≤ sq_a x := by
    have h1 := (sq_ramp_low (d - m / sqL)).trans (sq_ramp_mono l2)
    have h2 : min (512 * d) 1 - 512 * (m / sqL) ≤ min (512 * (d - m / sqL)) 1 := by
      refine le_min ?_ ?_
      · linarith [min_le_left (512 * d) 1]
      · have : 0 ≤ (m:ℝ) / sqL := by positivity
        linarith [min_le_right (512 * d) 1]
    change _ ≤ sq_ramp (sq_m (cellOf (pt x)) (pt x))
    unfold sq_eta; linarith
  have a0 := (sq_a_unit x).1
  have n0 : 0 ≤ sq_eta m := sq_eta0
  set u := min (512 * d) 1 with hu
  have u0 : 0 ≤ u := le_min (by positivity) zero_le_one
  have u1 : u ≤ 1 := min_le_right _ _
  have s1 : u ^ 2 - 2 * sq_eta m ≤ sq_a x ^ 2 := by
    rcases le_total (sq_eta m) u with h | h
    · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 h) a1 2]
    · nlinarith [sq_nonneg (sq_a x)]
  have s2 : 1 - sq_h (x i) ≤ u ^ 2 := by
    have eh : sq_h (x i) = max 0 (1 - (512 * d) ^ 2) := rfl
    rw [eh]
    rcases le_total (512 * d) 1 with h | h
    · rw [hu, min_eq_left h]; linarith [le_max_right 0 (1 - (512 * d) ^ 2)]
    · rw [hu, min_eq_right h]; linarith [le_max_left 0 (1 - (512 * d) ^ 2)]
  have s3 : sq_h (x i) ≤ ∑ j, sq_h (x j) :=
    Finset.single_le_sum (f := fun j => sq_h (x j)) (fun j _ => (sq_h_mem _).1) (Finset.mem_univ i)
  linarith

theorem sq_a_meas (hm : m ≠ 0) : Measurable (sq_a : Cub m → ℝ) := by
  have : (sq_a : Cub m → ℝ) = fun x => ∑ c, sq_b c (pt x) := funext fun x =>
    (Finset.sum_eq_single (cellOf (pt x)) (fun c _ hc => sq_b_off hc) (fun h => absurd (Finset.mem_univ _) h)).symm
  rw [this]
  have hp : Measurable (pt : Cub m → Fin m → ℝ) := Measurable.of_eval fun j => measurable_subtypeVal.comp (measurable_pi_apply j)
  exact Finset.measurable_fun_sum _ fun c _ => (sq_b_smooth hm c).continuous.measurable.comp hp

theorem sq_a_int (hm : m ≠ 0) : Integrable (fun x : Cub m => sq_a x ^ 2) := by
  refine Integrable.of_bound ((sq_a_meas hm).pow_const 2).aestronglyMeasurable 1 (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (sq_a_unit x).1 (sq_a_unit x).2

attribute [local irreducible] sq_eta sq_h

theorem sq_a_mass (hm : m ≠ 0) : 1 - m / 384 - 2 * sq_eta m ≤ ∫ x : Cub m, sq_a x ^ 2 := by
  let f : unitInterval → ℝ := fun y => sq_h y
  have mf : Measurable f := sq_h_cont.measurable.comp measurable_subtypeVal
  have fi : Integrable f := Integrable.of_bound mf.aestronglyMeasurable 1 (.of_forall fun y => by
    rw [Real.norm_of_nonneg (sq_h_mem _).1]; exact (sq_h_mem _).2)
  have mp : ∀ j, MeasurePreserving (fun x : Cub m => x j) volume volume := fun j => measurePreserving_eval (fun _ : Fin m => (volume : Measure unitInterval)) j
  have ij : ∀ j, Integrable (fun x : Cub m => f (x j)) := fun j => (mp j).integrable_comp_of_integrable fi
  have vj : ∀ j, ∫ x : Cub m, f (x j) = ∫ y, f y := fun j => by
    rw [← (mp j).map_eq, integral_map (mp j).measurable.aemeasurable mf.aestronglyMeasurable]
  have tot : ∫ x : Cub m, ∑ j, f (x j) ≤ m / 384 := by
    rw [integral_finsetSum _ fun j _ => ij j]
    simp_rw [vj]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left sq_h_int (Nat.cast_nonneg (α := ℝ) m)
    exact h.trans (le_of_eq (by ring))
  have is : Integrable (fun x : Cub m => ∑ j, f (x j)) := integrable_finsetSum _ fun j _ => ij j
  have i2 : Integrable (fun x : Cub m => 1 - ∑ j, f (x j)) := (integrable_const 1).sub is
  have h1 : ∫ x : Cub m, (1 - ∑ j, f (x j) - 2 * sq_eta m) ≤ ∫ x : Cub m, sq_a x ^ 2 :=
    integral_mono (i2.sub (integrable_const _)) (sq_a_int hm) fun x => sq_a_low hm x
  rw [integral_sub i2 (integrable_const _), integral_sub (integrable_const 1) is] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

theorem sq_a_48 : 0.874 ≤ ∫ x : Cub 48, sq_a x ^ 2 := by
  refine le_trans ?_ (sq_a_mass (by norm_num))
  unfold sq_eta sqe sqL; norm_num

end Full
