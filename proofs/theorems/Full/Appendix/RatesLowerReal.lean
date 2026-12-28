import Full.Appendix.Procedures

noncomputable section
namespace Full

theorem rl_pow_le {x : ℝ} {k : ℕ} (hx : |k * x| ≤ 1) (h1 : -1 ≤ x) : (1 + x) ^ k - 1 ≤ k * x + (k * x) ^ 2 := by
  have h2 : (1 + x) ^ k ≤ Real.exp (k * x) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k
  have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

theorem rl_moment {y t : ℝ} {k : ℕ} (hk : 1 ≤ k) (y0 : 0 ≤ y) (hy : 4 * (k * y) ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ((1 + t) * (1 + t) * ((1 + y * ((t - 1) * (t - 1))) ^ k - 1) + (1 + t) * (1 - t) * ((1 + y * ((t - 1) * (t + 1))) ^ k - 1) +
      ((1 - t) * (1 + t) * ((1 + y * ((t + 1) * (t - 1))) ^ k - 1) + (1 - t) * (1 - t) * ((1 + y * ((t + 1) * (t + 1))) ^ k - 1))) / 4
      ≤ (k * y) ^ 2 := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ky0 : 0 ≤ k * y := by positivity
  have yle : y ≤ k * y := by nlinarith
  have b : ∀ D : ℝ, |D| ≤ 4 → (1 + y * D) ^ k - 1 ≤ k * y * D + (k * y * D) ^ 2 := fun D hD => by
    have h1 : |k * (y * D)| ≤ 1 := by
      rw [← mul_assoc, abs_mul, abs_of_nonneg ky0]
      nlinarith [abs_nonneg D]
    have h2 : -1 ≤ y * D := by
      have := (abs_le.1 hD).1
      nlinarith
    have := rl_pow_le h1 h2
    rw [← mul_assoc] at this; exact this
  have b1 := b ((t - 1) * (t - 1)) (by rw [abs_le]; constructor <;> nlinarith)
  have b2 := b ((t - 1) * (t + 1)) (by rw [abs_le]; constructor <;> nlinarith)
  have b3 := b ((t + 1) * (t - 1)) (by rw [abs_le]; constructor <;> nlinarith)
  have b4 := b ((t + 1) * (t + 1)) (by rw [abs_le]; constructor <;> nlinarith)
  have p1 : 0 ≤ 1 + t := by linarith
  have p2 : 0 ≤ 1 - t := by linarith
  have c1 := mul_le_mul_of_nonneg_left b1 (mul_nonneg p1 p1)
  have c2 := mul_le_mul_of_nonneg_left b2 (mul_nonneg p1 p2)
  have c3 := mul_le_mul_of_nonneg_left b3 (mul_nonneg p2 p1)
  have c4 := mul_le_mul_of_nonneg_left b4 (mul_nonneg p2 p2)
  have e : ((1 + t) * (1 + t) * (k * y * ((t - 1) * (t - 1)) + (k * y * ((t - 1) * (t - 1))) ^ 2)
      + (1 + t) * (1 - t) * (k * y * ((t - 1) * (t + 1)) + (k * y * ((t - 1) * (t + 1))) ^ 2)
      + ((1 - t) * (1 + t) * (k * y * ((t + 1) * (t - 1)) + (k * y * ((t + 1) * (t - 1))) ^ 2)
      + (1 - t) * (1 - t) * (k * y * ((t + 1) * (t + 1)) + (k * y * ((t + 1) * (t + 1))) ^ 2))) / 4
      = (k * y) ^ 2 * (1 - t ^ 2) ^ 2 := by ring
  have t2 : (1 - t ^ 2) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 - t ^ 2 := by nlinarith
    exact pow_le_one₀ this (by nlinarith)
  calc _ ≤ (k * y) ^ 2 * (1 - t ^ 2) ^ 2 := by rw [← e]; linarith
    _ ≤ (k * y) ^ 2 * 1 := mul_le_mul_of_nonneg_left t2 (sq_nonneg _)
    _ = _ := mul_one _

theorem rl_quart {n : ℕ} (hn : 1 ≤ n) : 0 < quart n ∧ quart n ≤ 1 ∧ n * quart n ^ 4 = 1 := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have s1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 n1
  have s2 : 1 ≤ Real.sqrt (Real.sqrt n) := Real.one_le_sqrt.2 s1
  have s0 : 0 < Real.sqrt (Real.sqrt n) := by linarith
  refine ⟨one_div_pos.2 s0, (div_le_one s0).2 s2, ?_⟩
  unfold quart
  have : Real.sqrt (Real.sqrt n) ^ 4 = n := by
    rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  rw [div_pow, this, one_pow, mul_one_div, div_self (by linarith)]

end Full
