import Mathlib

noncomputable section
namespace Full

theorem tl_arith {D : ℕ} (hD : 1 ≤ D) {g K lg : ℝ} (hg : 0 < g) (hK : 0 < K) (hlg : 0 < lg) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (ε : ℝ), 1 ≤ M → 0 < ε → ε ≤ ε₀ → 1 ≤ M * ε ^ 2 →
      ∃ k : ℕ, k ≤ M / D ∧ M * ε < k * g ∧ ∀ n : ℕ, (n:ℝ) < c * (Real.sqrt M / ε) →
        (k:ℝ) ^ 2 / ((M / D : ℕ) : ℝ) * (Real.exp (K * (n:ℝ) ^ 2 * (D:ℝ) ^ 2 / (M:ℝ) ^ 2) - 1) ≤ lg := by
  have D0 : (1:ℝ) ≤ D := by exact_mod_cast hD
  set κ : ℝ := 2 / g + 1 with hκ
  have κ1 : 1 ≤ κ := by rw [hκ]; linarith [div_pos two_pos hg]
  set X₀ : ℝ := K * (D:ℝ) ^ 2 with hX₀
  set K' : ℝ := 2 * κ ^ 2 * (D:ℝ) ^ 3 * K * Real.exp X₀ with hK'
  have K'0 : 0 < K' := by positivity
  refine ⟨min 1 (lg / K'), 1 / (2 * κ * D), lt_min one_pos (by positivity), by positivity, fun M ε hM hε hε₀ hMε => ?_⟩
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have e1 : ε * (2 * κ * D) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hε₀
  have κD : 1 ≤ κ * D := by nlinarith
  have ε1 : ε ≤ 1 := by nlinarith
  have Mε1 : 1 ≤ M * ε := by nlinarith [mul_pos M0 hε]
  have D2 : 2 * (D:ℝ) ≤ M := by
    have h1 : 2 * (D:ℝ) * ε ≤ 1 := by nlinarith [mul_pos hε (by linarith : (0:ℝ) < D)]
    have h2 : 2 * (D:ℝ) * ε * (M * ε) ≤ 1 * (M * ε) := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : 2 * (D:ℝ) * (M * ε ^ 2) ≤ M * ε := by linarith
    have h4 : 2 * (D:ℝ) * 1 ≤ 2 * (D:ℝ) * (M * ε ^ 2) := mul_le_mul_of_nonneg_left hMε (by linarith)
    have h5 : (M:ℝ) * ε ≤ M := by nlinarith
    linarith
  set k := ⌈2 * (M * ε) / g⌉₊ with hk
  have k1 : 2 * (M * ε) / g ≤ k := Nat.le_ceil _
  have k2 : (k:ℝ) ≤ κ * (M * ε) := by
    have := (Nat.ceil_lt_add_one (a := 2 * (M * ε) / g) (by positivity)).le
    rw [← hk] at this
    have e : κ * (M * ε) = 2 * (M * ε) / g + M * ε := by rw [hκ]; ring
    rw [e]; linarith
  have kM : k ≤ M / D := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : (k:ℝ) * D ≤ M := by
      have h2 := mul_le_mul_of_nonneg_right k2 (by linarith : (0:ℝ) ≤ D)
      have h3 : M * (ε * (2 * κ * D)) ≤ M * 1 := mul_le_mul_of_nonneg_left e1 M0.le
      have h4 : 0 ≤ κ * (M * ε) * D := by positivity
      nlinarith
    exact_mod_cast h1
  have B1 : (M:ℝ) / (2 * D) ≤ ((M / D : ℕ) : ℝ) := by
    have h1 : M < D * (M / D + 1) := Nat.lt_mul_div_succ M (by omega)
    have h2 : (M:ℝ) < D * (((M / D : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have B0 : (0:ℝ) < ((M / D : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) B1
  refine ⟨k, kM, ?_, fun n hn => ?_⟩
  · rw [div_le_iff₀ hg] at k1; nlinarith
  · set c := min 1 (lg / K') with hc
    have c0 : 0 < c := lt_min one_pos (by positivity)
    have c1 : c ≤ 1 := min_le_left _ _
    have c2 : c * K' ≤ lg := by
      have : c ≤ lg / K' := min_le_right _ _
      rwa [le_div_iff₀ K'0] at this
    have n2 : (n:ℝ) ^ 2 ≤ c ^ 2 * M / ε ^ 2 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn.le 2
      rw [mul_pow, div_pow, Real.sq_sqrt M0.le] at h1
      calc _ ≤ _ := h1
        _ = _ := by ring
    set X := K * (n:ℝ) ^ 2 * (D:ℝ) ^ 2 / (M:ℝ) ^ 2 with hX
    have X0 : 0 ≤ X := by positivity
    have X1 : X ≤ K * (D:ℝ) ^ 2 * c ^ 2 / (M * ε ^ 2) := by
      calc X = K * (D:ℝ) ^ 2 * (n:ℝ) ^ 2 / (M:ℝ) ^ 2 := by rw [hX]; ring
        _ ≤ K * (D:ℝ) ^ 2 * (c ^ 2 * M / ε ^ 2) / (M:ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left n2 (by positivity)) (by positivity)
        _ = _ := by field_simp
    have csq : c ^ 2 ≤ c := by nlinarith
    have X2 : X ≤ X₀ := by
      refine X1.trans ?_
      rw [div_le_iff₀ (by positivity), hX₀]
      have h1 : c ^ 2 ≤ M * ε ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have ex : Real.exp X - 1 ≤ X * Real.exp X₀ := by
      have h1 : 1 - X ≤ Real.exp (-X) := by linarith [Real.add_one_le_exp (-X)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos X).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 X2) X0
      linarith
    have ex0 : 0 ≤ Real.exp X - 1 := by linarith [Real.one_le_exp X0]
    have kB : (k:ℝ) ^ 2 / ((M / D : ℕ) : ℝ) ≤ 2 * κ ^ 2 * D * (M * ε ^ 2) := by
      rw [div_le_iff₀ B0]
      have h1 : (k:ℝ) ^ 2 ≤ (κ * (M * ε)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) k2 2
      have h2 : 2 * κ ^ 2 * D * (M * ε ^ 2) * ((M:ℝ) / (2 * D)) ≤ 2 * κ ^ 2 * D * (M * ε ^ 2) * ((M / D : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left B1 (by positivity)
      have h3 : 2 * κ ^ 2 * D * (M * ε ^ 2) * ((M:ℝ) / (2 * D)) = (κ * (M * ε)) ^ 2 := by field_simp
      linarith
    calc _ ≤ 2 * κ ^ 2 * D * (M * ε ^ 2) * (K * (D:ℝ) ^ 2 * c ^ 2 / (M * ε ^ 2) * Real.exp X₀) :=
          mul_le_mul kB (ex.trans (mul_le_mul_of_nonneg_right X1 (Real.exp_pos _).le)) ex0 (by positivity)
      _ = c ^ 2 * K' := by rw [hK']; field_simp
      _ ≤ c * K' := mul_le_mul_of_nonneg_right csq K'0.le
      _ ≤ lg := c2

end Full
