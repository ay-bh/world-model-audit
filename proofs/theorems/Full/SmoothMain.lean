import Full.SmoothLow
import Full.SmoothUp

/-! Combine the upper and lower bounds for smooth dynamics. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

theorem smooth_lower {m : ℕ} {W : Target (Cub m) Single} {ω : ℝ → ℝ → ℝ → ℝ} (h : IsVal m W ω) (κ : Cst) (hm : 1 ≤ m) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hM : 4 * n ^ 2 ≤ 2 ^ m) :
    κ.A ^ 2 / 3200 * rate n k ≤ shortfall (SmoothClass m) W 0.05 0.05 n k volume (pT κ m) (πT κ m) := by
  have A0 := κ.A_pos
  have q := sq_nonneg κ.A
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hk.trans hkn
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have s1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 n1
  have s2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have a := sample_smooth h κ hm (hk.trans hkn) hkn
  have b : κ.A ^ 2 / 1600 * (1 / (k:ℝ)) ≤ shortfall (SmoothClass m) W 0.05 0.05 n k volume (pT κ m) (πT κ m) := by
    by_cases hc : 40 * k ≤ n
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (inspect_smooth h κ hm hk hc hM)
      linarith
    · refine le_trans ?_ a
      push Not at hc
      have hc' : (n:ℝ) ≤ 40 * k := by exact_mod_cast hc.le
      have h1 : 1 / (k:ℝ) ≤ 40 * (1 / Real.sqrt n) := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ κ.A ^ 2 / 1600)
      linarith
  have c := combine a b
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (rate_nonneg n k)) c
  rw [min_eq_right (by linarith)]; linarith

theorem smoothRates : SmoothRates := by
  obtain ⟨K, hK, hd⟩ := trans_deriv
  let κ : Cst := ⟨K, hK, hd⟩
  have A0 := κ.A_pos
  have vV : ∀ m, ValidFor (V .recorded (qS m)) θV := fun m => thV_valid (fun ν h => by cases h) (fun _ => rfl) m0
  have vD : ∀ m, ValidFor (Loss (S := Report) (K := fun _ => 0) (advice (qS m))) θD := fun m => by
    rw [qS_advice]; exact thL_valid (fun _ => 0) m0
  have uV : 0 < upC θV.2.2 (1/2) 0.05 0.05 := upC_pos (vV 0).b0 (by norm_num) (by norm_num) (by norm_num)
  have uD : 0 < upC θD.2.2 (1/2) 0.05 0.05 := upC_pos (vD 0).b0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨κ.A ^ 2 / 3200, max (upC θV.2.2 (1/2) 0.05 0.05) (upC θD.2.2 (1/2) 0.05 0.05), by positivity, lt_max_of_lt_left uV, fun m hm => ?_⟩
  refine ⟨qS m, pT κ m, πT κ m, qS_entries, inClass κ _ _ 0 _ _, fun n k hk hkn hM W hW => ?_⟩
  rcases hW with rfl | rfl
  · exact ⟨smooth_lower (isV m) κ (by omega) hk hkn hM, (smooth_upper (isV m) κ (vV m) θV_G (θV_mean κ m) hk hkn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (rate_nonneg n k))⟩
  · exact ⟨smooth_lower (isD m) κ (by omega) hk hkn hM, (smooth_upper (isD m) κ (vD m) θD_G (θD_mean κ m) hk hkn).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (rate_nonneg n k))⟩

end Full
