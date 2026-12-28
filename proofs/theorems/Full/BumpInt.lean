import Full.Bump

open MeasureTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

theorem exp_abs_int {a : ℝ} (ha : 0 < a) : Integrable (fun y : ℝ => Real.exp (-a * |y|)) ∧ ∫ y : ℝ, Real.exp (-a * |y|) = 2 / a := by
  have e : ∫ y : ℝ, Real.exp (-a * |y|) = 2 / a := by
    rw [integral_comp_abs (f := fun y => Real.exp (-a * y)), integral_exp_mul_Ioi (by linarith)]
    simp; field_simp
  refine ⟨?_, e⟩
  by_contra h
  rw [integral_undef h] at e
  have : 0 < 2 / a := by positivity
  linarith

theorem coord_exp {a : ℝ} (ha : 0 < a) : ∫ y : unitInterval, Real.exp (-a * |(y:ℝ) - 1/2|) ≤ 2 / a := by
  obtain ⟨i, e⟩ := exp_abs_int ha
  have h1 : ∫ y : unitInterval, Real.exp (-a * |(y:ℝ) - 1/2|) = ∫ y in unitInterval, Real.exp (-a * |y - 1/2|) :=
    unitInterval.measurePreserving_subtypeVal.integral_comp unitInterval.measurableEmbedding_subtypeVal fun y => Real.exp (-a * |y - 1/2|)
  have i2 : Integrable fun y : ℝ => Real.exp (-a * |y - 1/2|) := i.comp_sub_right (1/2)
  have h2 : ∫ y : ℝ, Real.exp (-a * |y - 1/2|) = ∫ y : ℝ, Real.exp (-a * |y|) :=
    integral_sub_right_eq_self (fun y => Real.exp (-a * |y|)) (1/2)
  rw [h1, ← e, ← h2]
  exact setIntegral_le_integral i2 (.of_forall fun y => (Real.exp_pos _).le)

variable {m : ℕ}

theorem sC_own (z : Fin m → ℝ) : sC (cellOf z) z = ∑ j, Real.exp (-(8 * m) * |z j - 1/2|) := by
  unfold sC
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  unfold sg cellOf
  by_cases h : 1/2 < z j
  · simp only [h, decide_true, ite_true, one_mul]; rw [abs_of_pos (by linarith)]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [abs_of_nonpos (by linarith)]; ring

theorem amp_eq (x : Cub m) : amp x = ∑ c, bmp c (pt x) :=
  (Finset.sum_eq_single (cellOf (pt x)) (fun c _ hc => bmp_off hc) (fun h => absurd (Finset.mem_univ _) h)).symm

theorem amp_meas : Measurable (amp : Cub m → ℝ) := by
  have : (amp : Cub m → ℝ) = fun x => ∑ c, bmp c (pt x) := funext amp_eq
  rw [this]
  have hp : Measurable (pt : Cub m → Fin m → ℝ) := Measurable.of_eval fun j => measurable_subtypeVal.comp (measurable_pi_apply j)
  exact Finset.measurable_fun_sum _ fun c _ => (bmp_smooth c).continuous.measurable.comp hp

theorem amp_sq_int : Integrable (fun x : Cub m => amp x ^ 2) := by
  refine Integrable.of_bound (amp_meas.pow_const 2).aestronglyMeasurable 1 (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (amp_unit x).1 (amp_unit x).2

theorem amp_mass (hm : 1 ≤ m) : 1/2 ≤ ∫ x : Cub m, amp x ^ 2 := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < 8 * m := by linarith
  let f : unitInterval → ℝ := fun y => Real.exp (-(8 * m) * |(y:ℝ) - 1/2|)
  have mf : Measurable f := Real.measurable_exp.comp (((measurable_subtypeVal.sub_const _).abs).const_mul _)
  have fi : Integrable f := Integrable.of_bound mf.aestronglyMeasurable 1 (.of_forall fun y => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_one_iff.2 ?_
    have := mul_nonneg m0.le (abs_nonneg ((y:ℝ) - 1/2)); linarith)
  have mp : ∀ j, MeasurePreserving (fun x : Cub m => x j) volume volume := fun j => measurePreserving_eval (fun _ : Fin m => (volume : Measure unitInterval)) j
  have ij : ∀ j, Integrable (fun x : Cub m => f (x j)) := fun j => (mp j).integrable_comp_of_integrable fi
  have vj : ∀ j, ∫ x : Cub m, f (x j) = ∫ y, f y := fun j => by
    rw [← (mp j).map_eq, integral_map (mp j).measurable.aemeasurable mf.aestronglyMeasurable]
  have tot : ∫ x : Cub m, ∑ j, f (x j) ≤ 1/4 := by
    rw [integral_finsetSum _ fun j _ => ij j]
    simp_rw [vj]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (coord_exp m0) (Nat.cast_nonneg (α := ℝ) m)
    refine h.trans (le_of_eq ?_)
    have : (m:ℝ) ≠ 0 := by intro h0; rw [h0] at m0; linarith
    field_simp; norm_num
  have pt' : ∀ x : Cub m, 1 - 2 * ∑ j, f (x j) ≤ amp x ^ 2 := fun x => by
    have e : ∑ j, f (x j) = sC (cellOf (pt x)) (pt x) := (sC_own (pt x)).symm
    rw [e]
    by_cases h : sC (cellOf (pt x)) (pt x) ≤ 1/2
    · have h1 : amp x = 1 := bmp_on h
      have h0 : 0 ≤ sC (cellOf (pt x)) (pt x) := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
      rw [h1]; linarith
    · push Not at h; nlinarith [sq_nonneg (amp x)]
  have is : Integrable (fun x : Cub m => ∑ j, f (x j)) := integrable_finsetSum _ fun j _ => ij j
  have h1 : ∫ x : Cub m, (1 - 2 * ∑ j, f (x j)) ≤ ∫ x : Cub m, amp x ^ 2 :=
    integral_mono ((integrable_const 1).sub (is.const_mul 2)) amp_sq_int pt'
  rw [integral_sub (integrable_const 1) (is.const_mul 2), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

end Full
