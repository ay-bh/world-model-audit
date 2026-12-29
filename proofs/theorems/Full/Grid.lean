import Mathlib

open scoped BigOperators

noncomputable section
namespace Full

def up (k : ℕ) (d : ℝ) : ℝ := ⌈(k:ℝ) * d⌉₊ / k

def chg (k : ℕ) (G : ℝ) (i : ℕ) (χ : Bool) : ℝ :=
  if χ = true ∧ G ≤ (i:ℝ) / k then G * ((k:ℝ) / i - k / (i+1)) else 0

theorem le_up {k : ℕ} (hk : 0 < k) (d : ℝ) : d ≤ up k d := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  unfold up; rw [le_div_iff₀ k0, mul_comm]; exact Nat.le_ceil _

theorem up_le {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 0 ≤ d) : up k d ≤ d + 1 / k := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  unfold up; rw [div_le_iff₀ k0, add_mul, one_div_mul_cancel k0.ne', mul_comm d]
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem up_nonneg (k : ℕ) (d : ℝ) : 0 ≤ up k d := by unfold up; positivity

theorem up_pos {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 0 < d) : 0 < up k d := hd.trans_le (le_up hk d)

theorem tele (u : ℕ → ℝ) {a e : ℕ} (h : a ≤ e) : ∑ i ∈ Finset.Ico a e, (u i - u (i+1)) = u a - u e := by
  induction e, h using Nat.le_induction with
  | base => simp
  | succ e h ih => rw [Finset.sum_Ico_succ_top h, ih]; ring

-- Only thresholds in [G, D) contribute, so the reciprocal differences telescope.
theorem chg_sum {k : ℕ} (hk : 0 < k) {G D : ℝ} (hD1 : D ≤ 1) :
    ∑ i ∈ Finset.range k, chg k G i (decide ((i:ℝ) / k < D))
      = G * ∑ i ∈ Finset.Ico ⌈(k:ℝ) * G⌉₊ ⌈(k:ℝ) * D⌉₊, ((k:ℝ) / i - k / ((i+1 : ℕ):ℝ)) := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  have c1 : ∀ i : ℕ, (i:ℝ) / k < D ↔ i < ⌈(k:ℝ) * D⌉₊ := fun i => by
    rw [div_lt_iff₀ k0, Nat.lt_ceil, mul_comm]
  have c2 : ∀ i : ℕ, G ≤ (i:ℝ) / k ↔ ⌈(k:ℝ) * G⌉₊ ≤ i := fun i => by
    rw [le_div_iff₀ k0, Nat.ceil_le, mul_comm]
  have ek : ⌈(k:ℝ) * D⌉₊ ≤ k := by
    rw [Nat.ceil_le]; nlinarith
  have ef : (Finset.range k).filter (fun i : ℕ => (i:ℝ) / k < D ∧ G ≤ (i:ℝ) / k) = Finset.Ico ⌈(k:ℝ) * G⌉₊ ⌈(k:ℝ) * D⌉₊ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, c1, c2]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.trans_le ek, h2, h1⟩
  unfold chg
  simp only [decide_eq_true_eq]
  rw [← Finset.sum_filter, ef, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by push_cast; rfl

theorem grid_eq {k : ℕ} (hk : 0 < k) {G D : ℝ} (hG : 0 < G) (hD1 : D ≤ 1) :
    G / up k G - ∑ i ∈ Finset.range k, chg k G i (decide ((i:ℝ) / k < D)) = G / max (up k D) (up k G) := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  rw [chg_sum hk hD1]
  have inv : ∀ d : ℝ, (k:ℝ) / (⌈(k:ℝ) * d⌉₊ : ℕ) = 1 / up k d := fun d => by unfold up; rw [one_div_div]
  rcases le_total ⌈(k:ℝ) * G⌉₊ ⌈(k:ℝ) * D⌉₊ with h | h
  · rw [tele (fun i : ℕ => (k:ℝ) / i) h, inv, inv, max_eq_left (by unfold up; gcongr)]; ring
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, mul_zero, sub_zero, max_eq_right (by unfold up; gcongr)]

theorem chg_nonneg (k : ℕ) {G : ℝ} (hG : 0 < G) (i : ℕ) (χ : Bool) : 0 ≤ chg k G i χ := by
  unfold chg
  split_ifs with h
  · refine mul_nonneg hG.le (sub_nonneg.2 ?_)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have := h.2; simp at this; linarith
    · have : (0:ℝ) < i := Nat.cast_pos.2 hi
      gcongr; linarith
  · exact le_rfl

theorem chg_le {k : ℕ} (hk : 0 < k) {G : ℝ} (hG : 0 < G) (i : ℕ) (χ : Bool) : k * chg k G i χ * G ≤ 1 := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  unfold chg
  split_ifs with h
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · have := h.2; simp at this; linarith
    · have i0 : (0:ℝ) < i := Nat.cast_pos.2 hi
      have h2 := h.2
      rw [le_div_iff₀ k0] at h2
      have e : (k:ℝ) * (G * ((k:ℝ) / i - k / (i+1))) * G = (G * k) * (G * k) / (i * (i+1)) := by
        field_simp; ring
      rw [e, div_le_one (by positivity)]
      have : 0 < G * k := by positivity
      nlinarith
  · simp

theorem weight_le {k : ℕ} (hk : 0 < k) {G D : ℝ} (hG : 0 < G) (hD : 0 ≤ D) :
    0 ≤ D * (G / max (up k D) (up k G)) ∧ D * (G / max (up k D) (up k G)) ≤ D ∧ D * (G / max (up k D) (up k G)) ≤ G := by
  have m0 : 0 < max (up k D) (up k G) := lt_max_of_lt_right (up_pos hk hG)
  refine ⟨by positivity, ?_, ?_⟩
  · refine mul_le_of_le_one_right hD ((div_le_one m0).2 ((le_up hk G).trans (le_max_right _ _)))
  · rw [mul_div_assoc', div_le_iff₀ m0, mul_comm D]
    exact mul_le_mul_of_nonneg_left ((le_up hk D).trans (le_max_left _ _)) hG.le

theorem chg_small {k : ℕ} (hk : 0 < k) {G D : ℝ} (hG : 0 < G) (hD : 0 < D) (hD1 : D ≤ 1) :
    ∑ i ∈ Finset.range k, chg k G i (decide ((i:ℝ) / k < D)) ≤ (|G - D| + 1 / k) / D := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  have h := grid_eq hk hG hD1
  have hs : ∑ i ∈ Finset.range k, chg k G i (decide ((i:ℝ) / k < D)) = G / up k G - G / max (up k D) (up k G) := by linarith
  rw [hs]
  have g1 := up_pos hk hG
  have d1 := up_pos hk hD
  have r0 : 0 ≤ (|G - D| + 1 / k) / D := by positivity
  rcases le_total (up k D) (up k G) with h1 | h1
  · rw [max_eq_right h1, sub_self]; exact r0
  · rw [max_eq_left h1]
    have e : G / up k G - G / up k D = (G / up k G) * ((up k D - up k G) / up k D) := by field_simp
    rw [e]
    have a1 : G / up k G ≤ 1 := (div_le_one g1).2 (le_up hk G)
    have a2 : 0 ≤ (up k D - up k G) / up k D := div_nonneg (by linarith) d1.le
    refine (mul_le_of_le_one_left a2 a1).trans ?_
    refine div_le_div₀ (by positivity) ?_ hD (le_up hk D)
    have := up_le hk hD.le
    have := le_up hk G
    have := neg_abs_le (G - D)
    linarith

theorem ratio_near {k : ℕ} (hk : 0 < k) {G : ℝ} (hG : 0 < G) : 1 - 1 / (k * G) ≤ G / up k G := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  have g1 := up_pos hk hG
  have e : G / up k G = 1 - (up k G - G) / up k G := by field_simp; ring
  rw [e]
  have h1 : (up k G - G) / up k G ≤ (1 / k) / G :=
    div_le_div₀ (by positivity) (by linarith [up_le hk hG.le]) hG (le_up hk G)
  rw [div_div] at h1
  linarith

theorem ratio_unit {k : ℕ} (hk : 0 < k) {G : ℝ} (hG : 0 < G) : 0 ≤ G / up k G ∧ G / up k G ≤ 1 :=
  ⟨div_nonneg hG.le (up_nonneg _ _), (div_le_one (up_pos hk hG)).2 (le_up hk G)⟩

end Full
