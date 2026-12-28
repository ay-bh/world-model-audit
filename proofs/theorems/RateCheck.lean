import Full.Defs
noncomputable section
namespace RateCheck
open Full

theorem sqrt_budget {n : ℕ} (hn : 1 ≤ n) :
    let k := ⌈Real.sqrt (n : ℝ)⌉₊
    1 ≤ k ∧ k ≤ n ∧ 1 / Real.sqrt n ≤ rate n k ∧ rate n k ≤ 2 / Real.sqrt n := by
  let k := ⌈Real.sqrt (n : ℝ)⌉₊
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have sp : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have ceil : Real.sqrt n ≤ (k:ℝ) := Nat.le_ceil _
  have pos : 0 < k := by exact_mod_cast lt_of_lt_of_le sp ceil
  have le : k ≤ n := by
    apply Nat.ceil_le.mpr
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ⟨pos, le, ?_, ?_⟩
  · change 1 / Real.sqrt n ≤ 1 / Real.sqrt n + 1 / (k:ℝ)
    exact le_add_of_nonneg_right (by positivity)
  · have x : 1 / (k:ℝ) ≤ 1 / Real.sqrt n := one_div_le_one_div_of_le sp ceil
    change 1 / Real.sqrt n + 1 / (k:ℝ) ≤ 2 / Real.sqrt n
    calc
      _ ≤ 1 / Real.sqrt n + 1 / Real.sqrt n := add_le_add le_rfl x
      _ = 2 / Real.sqrt n := by ring

theorem sampling_requires_sqrt {n k : ℕ} {c A d : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (pc : 0 < c) (lo : c * rate n k ≤ d) (hi : d ≤ A / Real.sqrt n) :
    c * Real.sqrt n ≤ A * (k : ℝ) := by
  have sp : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have b : c / (k:ℝ) ≤ c * rate n k := by
    unfold rate
    simp only [mul_add, mul_one_div]
    exact le_add_of_nonneg_left (by positivity : 0 ≤ c / Real.sqrt n)
  exact (div_le_div_iff₀ kp sp).mp (b.trans (lo.trans hi))
#print axioms sqrt_budget
#print axioms sampling_requires_sqrt
end RateCheck
