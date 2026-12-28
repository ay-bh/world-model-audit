import Logged

namespace Credit.Sweep
noncomputable section
open Finset

def debit (v : ℕ → ℝ) (k i : ℕ) :=
  if i < k then v i - v (i+1) else 0

theorem telescopes (v : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) :
    (∑ i ∈ range n, debit v k i) = v 0 - v k := by
  induction n with
  | zero =>
    have e : k = 0 := Nat.eq_zero_of_le_zero h
    subst k
    simp
  | succ n ih =>
    rw [sum_range_succ]
    rcases eq_or_lt_of_le h with e|e
    · subst k
      have less (i : ℕ) (hi : i ∈ range n) : i < n+1 :=
        Nat.lt_succ_of_lt (mem_range.mp hi)
      have step : (∑ i ∈ range n, debit v (n+1) i) = v 0 - v n := by
        calc
          _ = ∑ i ∈ range n, -(v (i+1) - v i) := by
            refine sum_congr rfl ?_
            intro i hi
            rw [debit, ite_eq_left (less i hi)]
            ring
          _ = _ := by rw [sum_neg_distrib, sum_range_sub]; ring
      rw [step,debit,ite_eq_left (Nat.lt_succ_self n)]
      ring
    · have he : k ≤ n := Nat.le_of_lt_succ e
      rw [ih he,debit,ite_eq_right (Nat.not_lt.mpr he),add_zero]

theorem average (v : ℕ → ℝ) (f : ℝ) {n k : ℕ} (hn : 0 < (n : ℝ))
    (h : k ≤ n) (h₀ : v 0 = 1) :
    (∑ i ∈ range n, f*(1 - (n : ℝ)*debit v k i))/(n : ℝ) = f*v k := by
  rw [← mul_sum,sum_sub_distrib,← mul_sum,telescopes v h,h₀,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

def clip (g t : ℝ) := min 1 (g/t)

theorem upper_round {g d u : ℝ} (h : d ≤ u) (hd : 0 < d) (hg : 0 ≤ g) :
    clip g u ≤ clip g d := by
  exact min_le_min le_rfl (div_le_div_of_nonneg_left hg hd h)

theorem price {g d u f : ℝ} (hu : d ≤ u) (hd : 0 < d) (hg : 0 ≤ g)
    (hf : 0 ≤ f) : d * (f * clip g u) ≤ g * f := by
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (upper_round hu hd hg) hf) hd.le).trans
        (Credit.Logged.clipped_cost d g f hd.le hg hf)

theorem drop {g t u : ℝ} (ht : 0 < t) (h : t ≤ u) (hg : 0 ≤ g) :
    0 ≤ clip g t - clip g u ∧ clip g t - clip g u ≤ 1 - t/u := by
  have hu := ht.trans_le h
  refine ⟨sub_nonneg.mpr (upper_round h ht hg),?_⟩
  rcases le_total t g with r|r
  · have h1 := div_le_div_of_nonneg_right r hu.le
    have h2 : t/u ≤ 1 := (div_le_one hu).mpr h
    exact sub_le_sub (min_le_left _ _) (le_min h2 h1)
  · have h1 : g/t ≤ 1 := (div_le_one ht).mpr r
    have h2 : g/u ≤ 1 := (div_le_one hu).mpr (r.trans h)
    rw [clip,clip,min_eq_right h1,min_eq_right h2]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h)]

theorem floor (g f c d B : ℝ) (hg : g = 1-d) (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (hB : 1 ≤ B) (hc : c ≤ 1) (hd : d ≤ B) : -B ≤ f*g-c := by
  rw [hg]
  nlinarith [mul_nonneg hf (sub_nonneg.mpr hd),
             mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr hB)]

theorem mixture (b r l h : ℝ) (hb : 0 < b) (hh : b < 1) :
    b * (r/(2*b)) + (1-b)*((1-r)/(2*(1-b))) = 1/2 ∧
    b * (r/(2*b))*h + (1-b)*((1-r)/(2*(1-b)))*l = (r*h+(1-r)*l)/2 := by
  have hz : 0 < 1-b := sub_pos.mpr hh
  constructor <;> field_simp
  ring

theorem improvement (r e a b : ℝ) :
    ((r+e)*b + (1-r-e)*a)/4 - (r*b+(1-r)*a)/4 = e*(b-a)/4 := by
  ring
end
end Credit.Sweep
#print axioms Credit.Sweep.telescopes
#print axioms Credit.Sweep.average
#print axioms Credit.Sweep.upper_round
#print axioms Credit.Sweep.price
#print axioms Credit.Sweep.drop
#print axioms Credit.Sweep.floor
#print axioms Credit.Sweep.mixture
#print axioms Credit.Sweep.improvement
