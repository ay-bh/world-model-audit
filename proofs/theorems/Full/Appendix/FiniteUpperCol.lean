import Full.Appendix.Defs
import Full.Cheb

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

section moment
variable {Y : Type} [Finite Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

theorem tu_avg_sq {ι : Type} [Fintype ι] [Nonempty ι] (P : Measure Y) [IsProbabilityMeasure P] (g : Y → ℝ) (c : ℝ) :
    ∫ w : ι → Y, ((∑ i, g (w i)) / Fintype.card ι - c) ^ 2 ∂(Measure.pi fun _ : ι => P) ≤
      (∫ y, g y ^ 2 ∂P) / Fintype.card ι + (∫ y, g y ∂P - c) ^ 2 := by
  have N0 : (0:ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set Q := Measure.pi fun _ : ι => P with hQ
  set m := ∫ y, g y ∂P with hm
  have mg : Measurable g := .of_discrete
  have mL : ∀ i, MemLp (fun w : ι → Y => g (w i)) 2 Q := fun i => .of_discrete
  have ind : iIndepFun (fun i (w : ι → Y) => g (w i)) Q := iIndepFun_pi (X := fun _ => g) fun i => mg.aemeasurable
  let F : (ι → Y) → ℝ := fun w => ∑ i, g (w i)
  have mS : MemLp F 2 Q := .of_discrete
  have eS : ∫ w, F w ∂Q = N * m := by
    rw [integral_finsetSum _ fun i _ => .of_finite]
    rw [Finset.sum_congr rfl fun i _ => coord_integral P mg i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have v1 : Var[F; Q] ≤ N * ∫ y, g y ^ 2 ∂P := by
    have e : F = ∑ i, fun w : ι → Y => g (w i) := by funext w; simp [F, Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun i _ => mL i) fun i _ j _ hij => ind.indepFun hij]
    refine (Finset.sum_le_sum fun i _ => coord_var P mg i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [variance_eq_sub mS, eS] at v1
  have v2 : ∫ w, F w ^ 2 ∂Q ≤ N * ∫ y, g y ^ 2 ∂P + (N * m) ^ 2 := by
    have : ∫ w, (F ^ 2) w ∂Q = ∫ w, F w ^ 2 ∂Q := rfl
    linarith
  have e : ∀ w : ι → Y, ((∑ i, g (w i)) / N - c) ^ 2 = (1 / N ^ 2) * F w ^ 2 - (2 * c / N) * F w + c ^ 2 := fun w => by
    change (F w / N - c) ^ 2 = _
    field_simp; ring
  simp_rw [e]
  rw [integral_add .of_finite .of_finite, integral_sub .of_finite .of_finite, integral_const_mul, integral_const_mul, eS]
  simp only [integral_const, probReal_univ, one_smul]
  have h3 : (1 / N ^ 2) * ∫ w, F w ^ 2 ∂Q ≤ (1 / N ^ 2) * (N * ∫ y, g y ^ 2 ∂P + (N * m) ^ 2) := by gcongr
  refine (by linarith : _ ≤ (1 / N ^ 2) * (N * ∫ y, g y ^ 2 ∂P + (N * m) ^ 2) - 2 * c / N * (N * m) + c ^ 2).trans (le_of_eq ?_)
  field_simp; ring

theorem tu_two_sample {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (P : Measure Y) [IsProbabilityMeasure P]
    (K : Y → Y → ℝ) (h : Y → ℝ) (h1 : ∀ x, ∫ y, K x y ∂P = h x) (h2 : ∀ y, ∫ x, K x y ∂P = h y) {B : ℝ} (hB : ∫ x, h x ∂P = B) :
    ∫ u, ((∑ j, (∑ i, K (u.1 i) (u.2 j)) / Fintype.card ι) / Fintype.card κ - B) ^ 2
        ∂((Measure.pi fun _ : ι => P).prod (Measure.pi fun _ : κ => P)) ≤
      (∫ y, ∫ x, K x y ^ 2 ∂P ∂P) / (Fintype.card ι * Fintype.card κ) + (∫ x, h x ^ 2 ∂P) / Fintype.card κ +
        (∫ x, h x ^ 2 ∂P) / Fintype.card ι := by
  have N0 : (0:ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have L0 : (0:ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set L : ℝ := (Fintype.card κ : ℝ) with hL
  rw [integral_prod _ .of_finite]
  let g : (ι → Y) → Y → ℝ := fun x y => (∑ i, K (x i) y) / N
  have s1 : ∀ x : ι → Y, ∫ y : κ → Y, ((∑ j, g x (y j)) / L - B) ^ 2 ∂(Measure.pi fun _ : κ => P) ≤
      (∫ y, g x y ^ 2 ∂P) / L + ((∑ i, h (x i)) / N - B) ^ 2 := fun x => by
    have a := tu_avg_sq (ι := κ) P (g x) B
    have b : ∫ y, g x y ∂P = (∑ i, h (x i)) / N := by
      simp only [g]
      rw [integral_div, integral_finsetSum _ fun i _ => .of_finite]
      simp_rw [h1]
    rwa [b] at a
  have s2 : ∫ x : ι → Y, ((∑ i, h (x i)) / N - B) ^ 2 ∂(Measure.pi fun _ : ι => P) ≤ (∫ x, h x ^ 2 ∂P) / N := by
    have a := tu_avg_sq (ι := ι) P h B
    rwa [hB, sub_self, zero_pow two_ne_zero, add_zero] at a
  have s3 : ∫ x : ι → Y, ∫ y, g x y ^ 2 ∂P ∂(Measure.pi fun _ : ι => P) ≤ (∫ y, ∫ x, K x y ^ 2 ∂P ∂P) / N + ∫ y, h y ^ 2 ∂P := by
    rw [integral_integral_swap .of_finite, ← integral_div, ← integral_add .of_finite .of_finite]
    refine integral_mono .of_finite .of_finite fun y => ?_
    have a := tu_avg_sq (ι := ι) P (fun x => K x y) 0
    simp only [sub_zero, h2] at a
    exact a
  calc _ ≤ ∫ x : ι → Y, ((∫ y, g x y ^ 2 ∂P) / L + ((∑ i, h (x i)) / N - B) ^ 2) ∂(Measure.pi fun _ : ι => P) :=
        integral_mono .of_finite .of_finite s1
    _ = (∫ x : ι → Y, ∫ y, g x y ^ 2 ∂P ∂(Measure.pi fun _ : ι => P)) / L +
        ∫ x : ι → Y, ((∑ i, h (x i)) / N - B) ^ 2 ∂(Measure.pi fun _ : ι => P) := by
        rw [integral_add .of_finite .of_finite, integral_div]
    _ ≤ ((∫ y, ∫ x, K x y ^ 2 ∂P ∂P) / N + ∫ y, h y ^ 2 ∂P) / L + (∫ x, h x ^ 2 ∂P) / N := by gcongr
    _ = _ := by field_simp

end moment

theorem tu_col_moments {M : ℕ} (hM : 1 ≤ M) (P : Measure (Fin M)) [IsProbabilityMeasure P] {B : ℝ}
    (hB : B = (∑ x, ((M:ℝ) * P.real {x} - 1) ^ 2) / M) :
    (∀ x, ∫ y, ((M:ℝ) * (if x = y then 1 else 0) - 1) ∂P = M * P.real {x} - 1) ∧
    (∀ y, ∫ x, ((M:ℝ) * (if x = y then 1 else 0) - 1) ∂P = M * P.real {y} - 1) ∧
    ∫ x, ((M:ℝ) * P.real {x} - 1) ∂P = B ∧
    ∫ y, ∫ x, ((M:ℝ) * (if x = y then 1 else 0) - 1) ^ 2 ∂P ∂P ≤ M * (1 + B) ∧
    ∫ x, ((M:ℝ) * P.real {x} - 1) ^ 2 ∂P ≤ (1 + Real.sqrt (M * B)) * B := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have s1 : ∑ x, P.real {x} = 1 := by simp
  have hB' : M * B = ∑ x, ((M:ℝ) * P.real {x} - 1) ^ 2 := by rw [hB]; field_simp
  have s2 : M * ∑ x, P.real {x} ^ 2 = 1 + B := by
    have : M * B = M * (M * ∑ x, P.real {x} ^ 2) - M := by
      rw [hB', Finset.mul_sum, Finset.mul_sum]
      have e : ∀ x : Fin M, ((M:ℝ) * P.real {x} - 1) ^ 2 = M * (M * P.real {x} ^ 2) - 2 * M * P.real {x} + 1 := fun x => by ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum (f := fun x => P.real {x}), s1]
      simp; ring
    have := mul_left_cancel₀ M0.ne' (this.trans (by ring : _ = M * (M * ∑ x, P.real {x} ^ 2 - 1)))
    linarith
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have k1 : ∀ x, ∫ y, ((M:ℝ) * (if x = y then 1 else 0) - 1) ∂P = M * P.real {x} - 1 := fun x => by
    rw [integral_fintype .of_finite]
    simp only [smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib, s1]
    simp [mul_comm]
  have k2 : ∀ y, ∫ x, ((M:ℝ) * (if x = y then 1 else 0) - 1) ∂P = M * P.real {y} - 1 := fun y => by
    rw [integral_fintype .of_finite]
    simp only [smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib, s1]
    simp [mul_comm]
  refine ⟨k1, k2, ?_, ?_, ?_⟩
  · rw [integral_fintype .of_finite]
    simp only [smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib, s1]
    have : ∑ x, P.real {x} * ((M:ℝ) * P.real {x}) = M * ∑ x, P.real {x} ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, s2]; ring
  · have e : ∀ y, ∫ x, ((M:ℝ) * (if x = y then 1 else 0) - 1) ^ 2 ∂P = (M ^ 2 - 2 * M) * P.real {y} + 1 := fun y => by
      have e1 : ∀ x : Fin M, ((M:ℝ) * (if x = y then 1 else 0) - 1) ^ 2 = (M ^ 2 - 2 * M) * (if x = y then 1 else 0) + 1 := fun x => by
        split_ifs <;> ring
      simp_rw [e1]
      rw [integral_fintype .of_finite]
      simp only [smul_eq_mul, mul_add, mul_one, Finset.sum_add_distrib, s1]
      simp [mul_comm]
    simp_rw [e]
    rw [integral_fintype .of_finite]
    simp only [smul_eq_mul, mul_add, mul_one, Finset.sum_add_distrib, s1]
    have : ∑ x, P.real {x} * (((M:ℝ) ^ 2 - 2 * M) * P.real {x}) = (M - 2) * (M * ∑ x, P.real {x} ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, s2]; nlinarith
  · rw [integral_fintype .of_finite]
    simp only [smul_eq_mul]
    have b : ∀ x, P.real {x} ≤ (1 + Real.sqrt (M * B)) / M := fun x => by
      rw [le_div_iff₀ M0]
      have : (M:ℝ) * P.real {x} - 1 ≤ Real.sqrt (M * B) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [hB']; exact Finset.single_le_sum (f := fun x : Fin M => ((M:ℝ) * P.real {x} - 1) ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ x)
      linarith
    calc _ ≤ ∑ x, (1 + Real.sqrt (M * B)) / M * ((M:ℝ) * P.real {x} - 1) ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (b x) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, ← hB']; field_simp

end Full
