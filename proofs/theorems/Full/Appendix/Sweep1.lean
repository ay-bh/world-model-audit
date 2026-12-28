import Full.Appendix.Defs

open scoped BigOperators

noncomputable section
namespace Full

def sw_u (n j : ℕ) : ℝ := if j = 0 then 0 else (n:ℝ) ^ (((j:ℝ) - n) / ((n:ℝ) - 1))

theorem sw_thr (n : ℕ) (i : Fin n) : sweepThr n i = sw_u n i.1 := rfl

def sw_k (g t : ℝ) : ℝ := if t = 0 then 1 else min 1 (g / t)

def sw_d (n i : ℕ) (g : ℝ) : ℝ := sw_k g (sw_u n i) - sw_k g (sw_u n (i+1))

def sw_b (n : ℕ) : ℝ := 1 - (n:ℝ) ^ (-(1 / ((n:ℝ) - 1)))

section
variable {n : ℕ} (hn : 2 ≤ n)
include hn

theorem sw_n2 : (2:ℝ) ≤ n := by exact_mod_cast hn

theorem sw_u_pos {j : ℕ} (hj : j ≠ 0) : 0 < sw_u n j := by
  have := sw_n2 hn
  unfold sw_u; rw [ite_eq_right hj]; exact Real.rpow_pos_of_pos (by linarith) _

theorem sw_u_nonneg (j : ℕ) : 0 ≤ sw_u n j := by
  by_cases h : j = 0
  · simp [sw_u, h]
  · exact (sw_u_pos hn h).le

theorem sw_u_step {j : ℕ} (hj : j ≠ 0) : sw_u n j = (1 - sw_b n) * sw_u n (j+1) := by
  have h2 := sw_n2 hn
  have n0 : (0:ℝ) < n := by linarith
  have n1 : (n:ℝ) - 1 ≠ 0 := by linarith
  unfold sw_u sw_b; rw [ite_eq_right hj, ite_eq_right (Nat.succ_ne_zero j), sub_sub_cancel, ← Real.rpow_add n0]
  congr 1; push_cast; field_simp; ring

theorem sw_b_mem : 0 ≤ sw_b n ∧ sw_b n < 1 := by
  have h2 := sw_n2 hn
  have h3 : (n:ℝ) ^ (-(1 / ((n:ℝ) - 1))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
    rw [neg_nonpos]; exact div_nonneg zero_le_one (by linarith))
  have h4 : 0 < (n:ℝ) ^ (-(1 / ((n:ℝ) - 1))) := Real.rpow_pos_of_pos (by linarith) _
  unfold sw_b; constructor <;> linarith

theorem sw_b_le : (n:ℝ) * sw_b n ≤ 2 * Real.log n := by
  have h2 := sw_n2 hn
  have n0 : (0:ℝ) < n := by linarith
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h1 : sw_b n ≤ Real.log n / ((n:ℝ) - 1) := by
    unfold sw_b
    rw [Real.rpow_def_of_pos n0]
    have := Real.add_one_le_exp (Real.log n * -(1 / ((n:ℝ) - 1)))
    have e : Real.log n * -(1 / ((n:ℝ) - 1)) = -(Real.log n / ((n:ℝ) - 1)) := by ring
    rw [e] at this ⊢; linarith
  refine (mul_le_mul_of_nonneg_left h1 n0.le).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

theorem sw_u_one : sw_u n 1 = 1 / n := by
  have h2 := sw_n2 hn
  unfold sw_u; rw [ite_eq_right one_ne_zero]
  have : ((1:ℕ):ℝ) - n = -((n:ℝ) - 1) := by push_cast; ring
  rw [this, neg_div, div_self (by linarith), Real.rpow_neg_one, one_div]

theorem sw_u_last : sw_u n n = 1 := by
  unfold sw_u; rw [ite_eq_right (by omega), sub_self, zero_div, Real.rpow_zero]

theorem sw_u_succ (j : ℕ) : sw_u n j ≤ sw_u n (j+1) := by
  by_cases h : j = 0
  · subst h; exact (le_of_eq (by simp [sw_u])).trans (sw_u_nonneg hn _)
  · rw [sw_u_step hn h]
    have := sw_b_mem hn
    exact mul_le_of_le_one_left (sw_u_nonneg hn _) (by linarith)

theorem sw_u_mono : Monotone (sw_u n) := monotone_nat_of_le_succ (sw_u_succ hn)

theorem sw_k_pos {g : ℝ} {j : ℕ} (hj : j ≠ 0) : sw_k g (sw_u n j) = min 1 (g / sw_u n j) :=
  ite_eq_right (sw_u_pos hn hj).ne'

theorem sw_d_zero {g : ℝ} (hg : 1 / (n:ℝ) ≤ g) : sw_d n 0 g = 0 := by
  have h2 := sw_n2 hn
  unfold sw_d
  rw [zero_add, sw_k_pos hn one_ne_zero, sw_u_one hn]
  have : 1 ≤ g / (1 / (n:ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
  rw [min_eq_left this]; simp [sw_k, sw_u]

theorem sw_d_nonneg {g : ℝ} (hg : 0 ≤ g) (i : ℕ) : 0 ≤ sw_d n i g := by
  unfold sw_d
  rw [sw_k_pos hn (Nat.succ_ne_zero i), sub_nonneg]
  by_cases h : i = 0
  · subst h; exact (min_le_left _ _).trans (le_of_eq (by simp [sw_k, sw_u]))
  · rw [sw_k_pos hn h]
    exact min_le_min le_rfl (div_le_div_of_nonneg_left hg (sw_u_pos hn h) (sw_u_succ hn i))

theorem sw_d_le {g : ℝ} (hg : 1 / (n:ℝ) ≤ g) (i : ℕ) : sw_d n i g ≤ sw_b n := by
  have h2 := sw_n2 hn
  have hb := sw_b_mem hn
  by_cases h : i = 0
  · subst h; rw [sw_d_zero hn hg]; exact hb.1
  have g0 : 0 ≤ g := le_trans (by positivity) hg
  have p1 := sw_u_pos hn h
  have p2 := sw_u_pos hn (Nat.succ_ne_zero i)
  unfold sw_d
  rw [sw_k_pos hn h, sw_k_pos hn (Nat.succ_ne_zero i)]
  have e : g / sw_u n (i+1) = (1 - sw_b n) * (g / sw_u n i) := by
    rw [sw_u_step hn h]; have : 1 - sw_b n ≠ 0 := by linarith
    field_simp
  rw [e]
  have y0 : 0 ≤ g / sw_u n i := by positivity
  generalize g / sw_u n i = y at *
  rcases le_total 1 y with h1 | h1
  · rw [min_eq_left h1]
    have : 1 - sw_b n ≤ min 1 ((1 - sw_b n) * y) := le_min (by linarith) (by nlinarith)
    linarith
  · rw [min_eq_right h1, min_eq_right (by nlinarith)]; nlinarith

theorem sw_sum {D : ℝ} (D0 : 0 < D) (D1 : D ≤ 1) : ∃ j, j ≠ 0 ∧ j ≤ n ∧ sw_u n (j-1) < D ∧ D ≤ sw_u n j ∧
    ∀ g, ∑ i ∈ Finset.range n, (if sw_u n i < D then sw_d n i g else 0) = 1 - sw_k g (sw_u n j) := by
  classical
  have ex : ∃ j, D ≤ sw_u n j := ⟨n, by rw [sw_u_last hn]; exact D1⟩
  let j := Nat.find ex
  have hj : D ≤ sw_u n j := Nat.find_spec ex
  have hlt : ∀ i < j, sw_u n i < D := fun i hi => not_le.1 (Nat.find_min ex hi)
  have j0 : j ≠ 0 := fun h => by rw [h] at hj; simp [sw_u] at hj; linarith
  have jn : j ≤ n := Nat.find_min' ex (by rw [sw_u_last hn]; exact D1)
  refine ⟨j, j0, jn, hlt _ (by omega), hj, fun g => ?_⟩
  have e : ∑ i ∈ Finset.range n, (if sw_u n i < D then sw_d n i g else 0) = ∑ i ∈ Finset.range j, sw_d n i g := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => by
      by_contra hc
      exact absurd (hj.trans (sw_u_mono hn (not_lt.1 hc))) (not_le.2 h.2), fun h => ⟨h.trans_le jn, hlt i h⟩⟩
  rw [e]; unfold sw_d
  rw [Finset.sum_range_sub' (fun i => sw_k g (sw_u n i))]
  simp [sw_k, sw_u]

end

def sw_c (n : ℕ) (D g : ℝ) : ℝ := 1 - ∑ i ∈ Finset.range n, (if sw_u n i < D then sw_d n i g else 0)

section
variable {n : ℕ} (hn : 2 ≤ n) {D g : ℝ} (D0 : 0 ≤ D) (D1 : D ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1)
include hn

include D1 g0 in
theorem sw_c_mem : 0 ≤ sw_c n D g ∧ sw_c n D g ≤ 1 := by
  unfold sw_c
  constructor
  · rcases lt_or_ge 0 D with h | h
    · obtain ⟨j, j0, _, _, _, e⟩ := sw_sum hn h D1
      rw [e, sub_sub_cancel, sw_k_pos hn j0]
      exact le_min zero_le_one (div_nonneg g0 (sw_u_nonneg hn j))
    · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (not_lt.2 (h.trans (sw_u_nonneg hn i)))]; norm_num
  · have : 0 ≤ ∑ i ∈ Finset.range n, (if sw_u n i < D then sw_d n i g else 0) :=
      Finset.sum_nonneg fun i _ => by split_ifs; exacts [sw_d_nonneg hn g0 i, le_rfl]
    linarith

include D0 D1 g0 in
theorem sw_c_le : D * sw_c n D g ≤ g := by
  rcases D0.lt_or_eq with h | h
  · obtain ⟨j, j0, _, _, hj, e⟩ := sw_sum hn h D1
    unfold sw_c
    rw [e, sub_sub_cancel, sw_k_pos hn j0]
    have p := sw_u_pos hn j0
    calc D * min 1 (g / sw_u n j) ≤ sw_u n j * (g / sw_u n j) :=
          mul_le_mul hj (min_le_right _ _) (le_min zero_le_one (div_nonneg g0 p.le)) p.le
      _ = g := by field_simp
  · rw [← h, zero_mul]; exact g0

include D0 D1 g0 g1 in
theorem sw_c_ge : min D g - sw_b n - 1 / n ≤ D * sw_c n D g := by
  have h2 := sw_n2 hn
  have hb := sw_b_mem hn
  have i0 : (0:ℝ) < 1 / n := by positivity
  have c0 := sw_c_mem hn D1 g0
  rcases D0.lt_or_eq with h | h
  · obtain ⟨j, j0, _, hj', hj, e⟩ := sw_sum hn h D1
    by_cases j1 : j = 1
    · subst j1
      rw [sw_u_one hn] at hj
      have := mul_nonneg D0 c0.1
      have := min_le_left D g
      linarith
    · have p := sw_u_pos hn j0
      have st := sw_u_step hn (j := j - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at st
      rw [st] at hj'
      unfold sw_c
      rw [e, sub_sub_cancel, sw_k_pos hn j0]
      have k : g * (1 - sw_b n) ≤ D * (g / sw_u n j) := by
        rw [← mul_div_assoc, le_div_iff₀ p]; nlinarith
      rw [mul_min_of_nonneg _ _ D0, mul_one]
      refine le_min ?_ ?_
      · have := min_le_left D g; linarith
      · have := min_le_right D g; nlinarith
  · rw [← h, zero_mul]
    have := min_le_left (0:ℝ) g; linarith

include D1 in

theorem sw_c_self (hD : 1 / (n:ℝ) ≤ D) : 1 - sw_b n ≤ sw_c n D D := by
  have h2 := sw_n2 hn
  have hb := sw_b_mem hn
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  obtain ⟨j, j0, _, hj', hj, e⟩ := sw_sum hn D0 D1
  unfold sw_c
  have p := sw_u_pos hn j0
  rw [e, sub_sub_cancel, sw_k_pos hn j0]
  refine le_min (by linarith) ?_
  rw [le_div_iff₀ p]
  by_cases j1 : j = 1
  · subst j1; rw [sw_u_one hn] at hj ⊢
    have i0 : (0:ℝ) < 1 / n := by positivity
    nlinarith
  · have st := sw_u_step hn (j := j - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at st
    rw [← st]; exact hj'.le

end

theorem sw_log_le {n : ℕ} (hn : 2 ≤ n) : Real.log n / n ≤ 2 * (1 / Real.sqrt n) := by
  have h2 := sw_n2 hn
  have n0 : (0:ℝ) < n := by linarith
  have s0 := Real.sqrt_pos.2 n0
  have h1 : Real.log n = 2 * Real.log (Real.sqrt n) := by
    rw [Real.log_sqrt n0.le]; ring
  have h3 := Real.log_le_sub_one_of_pos s0
  have h4 := Real.mul_self_sqrt n0.le
  rw [div_le_iff₀ n0, h1]
  have : 2 * (1 / Real.sqrt n) * n = 2 * Real.sqrt n := by
    nth_rewrite 2 [← h4]; field_simp
  rw [this]; linarith

end Full
