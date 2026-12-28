import Budget

namespace Revision
noncomputable section
open Credit.Budget Credit.Sweep Finset

def correction (t : ℕ → ℝ) (k : ℕ) (g d f : ℝ) (i : ℕ) : ℝ :=
  if (t i < d ∧ 0 < g ∧ g ≤ t i)
  then (k:ℝ) * f * g * (1/t i - 1/t (i+1))
  else 0

theorem split_size {n k : ℕ} (hk : 1 ≤ k) (h : k ≤ n) :
    1 ≤ min k (n - n/2) ∧ min k (n - n/2) ≤ k ∧ k ≤ 2 * min k (n - n/2) := by
  omega

theorem zero_first {t : ℕ → ℝ} (h : t 0 = 0) (k : ℕ) (g d f : ℝ) :
    correction t k g d f 0 = 0 := by
  unfold correction
  exact ite_eq_right (fun p => (not_le_of_gt p.2.1) (p.2.2.trans h.le))

theorem agrees {t : ℕ → ℝ} (ht : Monotone t) (k : ℕ) {g : ℝ} (hg : 0 ≤ g)
    (d f : ℝ) (i : ℕ) :
    correction t k g d f i = (k:ℝ) * f * step t g d i := by
  rcases eq_or_lt_of_le hg with z | gp
  · subst g
    simp [correction,step,clip]
  by_cases yes : g ≤ t i ∧ t i < d
  · have h1 := gp.trans_le yes.1
    have h2 := yes.1.trans (ht (Nat.le_succ i))
    have eq1 : clip g (t i) = g / t i := min_eq_right ((div_le_one h1).mpr yes.1)
    have eq2 : clip g (t (i+1)) = g / t (i+1) :=
      min_eq_right ((div_le_one (gp.trans_le h2)).mpr h2)
    rw [correction,ite_eq_left ⟨yes.2,gp,yes.1⟩,step,ite_eq_left yes,eq1,eq2]
    ring
  · rw [correction,ite_eq_right (fun p => yes ⟨p.2.2,p.1⟩),step,ite_eq_right yes,mul_zero]

theorem average {t : ℕ → ℝ} (ht : Monotone t) {g d : ℝ} {a b k : ℕ}
    (ha : bracket t g a) (hb : bracket t d b) (han : a ≤ k) (hbn : b ≤ k)
    (hg : 0 < g) (hk : 0 < (k:ℝ)) (f : ℝ) :
    f*(g/t a) - (∑ i ∈ range k, correction t k g d f i)/(k:ℝ)
      = f*(g/max (t a) (t b)) := by
  simp_rw [agrees ht k hg.le]
  rw [Credit.Budget.rounded ht ha hb han hbn hg hk f, ← ht.map_max]
  have hga := ha.2.trans (ht (le_max_left a b))
  rw [clip, min_eq_right ((div_le_one (hg.trans_le hga)).mpr hga)]

theorem general_cap {t : ℕ → ℝ} (ht : Monotone t) {g d f : ℝ} (k i : ℕ)
    (hg : 0 ≤ g) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    correction t k g d f i ≤ (k:ℝ) := by
  rw [agrees ht k hg]
  have less : step t g d i ≤ 1 := by
    unfold step
    split
    · rename_i h
      have nz := (hg.trans h.1).trans (ht (Nat.le_succ i))
      have lower : 0 ≤ clip g (t (i+1)) := le_min zero_le_one (div_nonneg hg nz)
      exact (sub_le_self _ lower).trans (min_le_left _ _)
    · exact zero_le_one
  exact (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hf) less).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hf')

theorem uniform_cap {t : ℕ → ℝ} (ht : Monotone t) {a g d f : ℝ} {k : ℕ} (i : ℕ)
    (ha : 0 < a) (hg : a ≤ g) (hk : 0 < (k:ℝ)) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (h : t (i+1)-t i ≤ 1/(k:ℝ)) :
    0 ≤ correction t k g d f i ∧ correction t k g d f i ≤ 1/a := by
  have hs := step_bounds (d:=d) ht i ha hg (by positivity) h
  rw [agrees ht k (ha.le.trans hg)]
  constructor
  · exact mul_nonneg (mul_nonneg hk.le hf) hs.1
  calc
    _ ≤ (k:ℝ)*1*((1/(k:ℝ))/a) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf' hk.le) hs.2 hs.1 (by positivity)
    _ = 1/a := by field_simp

theorem floor_implication {r p eta : ℝ} (hr : 0 ≤ r)
    (hp : eta ≤ p) (he : 0 < eta) : eta*r ≤ p*r ∧ r ≤ (p*r)/eta := by
  have h := mul_le_mul_of_nonneg_right hp hr
  exact ⟨h,(le_div_iff₀ he).mpr (by rw [mul_comm r];exact h)⟩

theorem tremble_bound {e : ℝ} (he1 : e ≤ 1) (n : ℕ) :
    1-(1-e)^n ≤ (n:ℝ)*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr he1)
    have q : 0 ≤ (n:ℝ)*e^2 := by positivity
    rw [pow_succ, Nat.cast_succ]
    nlinarith

#print axioms split_size
#print axioms zero_first
#print axioms agrees
#print axioms average
#print axioms general_cap
#print axioms uniform_cap
#print axioms floor_implication
#print axioms tremble_bound
end
end Revision
