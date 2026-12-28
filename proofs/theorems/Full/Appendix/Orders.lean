import Full.Appendix.Procedures

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem order_of {N : Set ℕ} {c C C' r : ℝ} (up : ∃ n ∈ N, (n:ℝ) ≤ C * r) (lo : ∀ n ∈ N, c * r ≤ n) (hC : C ≤ C')
    (r0 : 0 ≤ r) {c' : ℝ} (hc : c' ≤ c) : Order c' C' N r := by
  obtain ⟨n, hn, h⟩ := up
  have ne : N.Nonempty := ⟨n, hn⟩
  refine ⟨ne, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hc r0).trans (lo _ (Nat.sInf_mem ne))
  · have : ((sInf N : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sInf_le hn
    exact this.trans (h.trans (mul_le_mul_of_nonneg_right hC r0))

theorem tri_assemble {N N' : (M : ℕ) → 1 ≤ M → ℝ → Set ℕ} {v P H : ℝ} (hHP : H ≤ P)
    (sub : ∀ M hM ε, N' M hM ε ⊆ N M hM ε)
    (up1 : ∃ C : ℝ, 0 < C ∧ ∀ M hM ε, 0 < ε → ε ≤ 1 → ∃ n ∈ N' M hM ε, (n:ℝ) ≤ C * (1 / ε^2 + Real.sqrt M / ε))
    (up2 : v = P → ∃ C : ℝ, 0 < C ∧ ∀ M hM ε, 0 < ε → ε ≤ 1 → ∃ n ∈ N M hM ε, (n:ℝ) ≤ C / ε^2)
    (up3 : v = H → ∃ C : ℝ, 0 < C ∧ ∀ M hM ε, 0 < ε → ε ≤ 1 → ∃ n ∈ N M hM ε, (n:ℝ) ≤ C / ε)
    (lo1 : P < v → ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) hM (ε : ℝ), 0 < ε → ε ≤ ε₀ → 1 ≤ M * ε^2 →
      ∀ n ∈ N M hM ε, c * (Real.sqrt M / ε) ≤ n)
    (lo2 : H < v → ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) hM (ε : ℝ), 0 < ε → ε ≤ ε₀ → ∀ n ∈ N M hM ε, c * (1 / ε^2) ≤ n)
    (lo3 : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) hM (ε : ℝ), 0 < ε → ε ≤ ε₀ → ∀ n ∈ N M hM ε, c * (1 / ε) ≤ n) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      (P < v → Order c C (N M hM ε) (1 / ε ^ 2 + Real.sqrt M / ε) ∧
        Order c C (N' M hM ε) (1 / ε ^ 2 + Real.sqrt M / ε)) ∧
      (v = P → H < v → Order c C (N M hM ε) (1 / ε ^ 2)) ∧
      (v = H → Order c C (N M hM ε) (1 / ε)) := by
  obtain ⟨C1, C10, u1⟩ := up1
  obtain ⟨c3, e3, c30, e30, l3⟩ := lo3
  have r2 : ∀ ε : ℝ, 0 < ε → 0 ≤ 1 / ε^2 := fun ε h => by positivity
  have r3 : ∀ ε : ℝ, 0 < ε → 0 ≤ 1 / ε := fun ε h => by positivity
  have r1 : ∀ (M : ℕ) (ε : ℝ), 0 < ε → 0 ≤ 1 / ε^2 + Real.sqrt M / ε := fun M ε h => by positivity
  by_cases h1 : P < v
  · obtain ⟨c1, e1, c10, e10, l1⟩ := lo1 h1
    obtain ⟨c2, e2, c20, e20, l2⟩ := lo2 (hHP.trans_lt h1)
    refine ⟨min (c1/2) (c2/2), C1, min 1 (min e1 e2), by positivity, C10, by positivity, fun M hM ε ε0 hε => ?_⟩
    have b1 : ε ≤ 1 := hε.trans (min_le_left _ _)
    have b2 : ε ≤ e1 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
    have b3 : ε ≤ e2 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
    have lo : ∀ n ∈ N M hM ε, min (c1/2) (c2/2) * (1 / ε^2 + Real.sqrt M / ε) ≤ n := fun n hn => by
      have k2 := l2 M hM ε ε0 b3 n hn
      have sq0 : 0 ≤ Real.sqrt M / ε := by positivity
      have m1 : min (c1/2) (c2/2) ≤ c1/2 := min_le_left _ _
      have m2 : min (c1/2) (c2/2) ≤ c2/2 := min_le_right _ _
      by_cases hM2 : 1 ≤ M * ε^2
      · have k1 := l1 M hM ε ε0 b2 hM2 n hn
        have a1 := mul_le_mul_of_nonneg_right m2 (r2 ε ε0)
        have a2 := mul_le_mul_of_nonneg_right m1 sq0
        rw [mul_add]; linarith
      ·
        have small : Real.sqrt M / ε ≤ 1 / ε^2 := by
          have : Real.sqrt M ≤ 1 / ε := by
            rw [Real.sqrt_le_left (by positivity), div_pow, one_pow, le_div_iff₀ (by positivity)]
            exact (not_le.1 hM2).le
          calc Real.sqrt M / ε ≤ (1/ε) / ε := div_le_div_of_nonneg_right this ε0.le
            _ = 1 / ε^2 := by rw [div_div, sq]
        have a1 := mul_le_mul_of_nonneg_right m2 (r2 ε ε0)
        have a2 := mul_le_mul_of_nonneg_right m2 sq0
        have a3 := mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ c2/2)
        rw [mul_add]; linarith
    obtain ⟨n, hn, hn'⟩ := u1 M hM ε ε0 b1
    refine ⟨fun _ => ⟨order_of ⟨n, sub M hM ε hn, hn'⟩ lo le_rfl (r1 M ε ε0) le_rfl,
      order_of ⟨n, hn, hn'⟩ (fun n hn => lo n (sub M hM ε hn)) le_rfl (r1 M ε ε0) le_rfl⟩, fun h => absurd h h1.ne', fun h => ?_⟩
    exact absurd h (hHP.trans_lt h1).ne'
  · by_cases h2 : v = H
    · obtain ⟨C3, C30, u3⟩ := up3 h2
      refine ⟨c3, C3, min 1 e3, c30, C30, by positivity, fun M hM ε ε0 hε => ⟨fun h => absurd h h1, fun _ h => absurd h2 h.ne', fun _ => ?_⟩⟩
      obtain ⟨n, hn, hn'⟩ := u3 M hM ε ε0 (hε.trans (min_le_left _ _))
      exact order_of ⟨n, hn, by rwa [mul_one_div]⟩ (l3 M hM ε ε0 (hε.trans (min_le_right _ _))) le_rfl (r3 ε ε0) le_rfl
    · by_cases h3 : v = P ∧ H < v
      · obtain ⟨C2, C20, u2⟩ := up2 h3.1
        obtain ⟨c2, e2, c20, e20, l2⟩ := lo2 h3.2
        refine ⟨c2, C2, min 1 e2, c20, C20, by positivity, fun M hM ε ε0 hε => ⟨fun h => absurd h h1, fun _ _ => ?_, fun h => absurd h h2⟩⟩
        obtain ⟨n, hn, hn'⟩ := u2 M hM ε ε0 (hε.trans (min_le_left _ _))
        exact order_of ⟨n, hn, by rwa [mul_one_div]⟩ (l2 M hM ε ε0 (hε.trans (min_le_right _ _))) le_rfl (r2 ε ε0) le_rfl
      · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, fun M hM ε _ _ => ⟨fun h => absurd h h1, fun h h' => absurd ⟨h, h'⟩ h3, fun h => absurd h h2⟩⟩

end Full
