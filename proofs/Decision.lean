import Loss

namespace Credit.Decision
noncomputable section
open Finset

theorem charge {d g m r F : ℝ} (hd : m ≤ d) (hg : m ≤ g)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hF : 1 ≤ F) :
    (g-d)*r ≤ (g-m)*F := by
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hd g) hr).trans
    (mul_le_mul_of_nonneg_left (hr'.trans hF) (sub_nonneg.mpr hg))

theorem rounded {d g t : ℝ} (hd : 0 ≤ d) (hg : 0 ≤ g) (ht : max d g ≤ t) :
    d*g/t ≤ d ∧ d*g/t ≤ g := by
  have h := Credit.Loss.rounding (p:=1) (f:=1) (δ:=t-max d g)
    zero_le_one zero_le_one le_rfl hd hg ht le_rfl
  have hs : 0 ≤ min d g - d*g/t := by simpa [Credit.Loss.discretize] using h.1
  exact le_min_iff.mp (sub_nonneg.mp hs)

theorem augmented {p d g m r F : ℝ} (hp : 0 ≤ p) (hd : m ≤ d) (hg : m ≤ g)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hF : 1 ≤ F) :
    p*(m*F-d*r) ≤ p*(g*F-g*r) := by
  apply mul_le_mul_of_nonneg_left _ hp
  linarith [charge hd hg hr hr' hF]

theorem binary_payoff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : a + b = 1)
    (s v : ℝ) : a*(1+s/a) + b*(1+(1-v)/b) - 2 = s-v := by
  rw [mul_add,mul_add,mul_one,mul_one,mul_div_cancel₀ _ ha.ne',
       mul_div_cancel₀ _ hb.ne']
  linarith

theorem decision_bound {ι : Type} (z : Finset ι) (p d g m r F : ι → ℝ)
    (hp : ∀ i ∈ z, 0 ≤ p i)
    (hd : ∀ i ∈ z, m i ≤ d i) (hg : ∀ i ∈ z, m i ≤ g i)
    (hr : ∀ i ∈ z, 0 ≤ r i) (hr' : ∀ i ∈ z, r i ≤ 1) (hF : ∀ i ∈ z, 1 ≤ F i)
    (hpilot : (∑ i ∈ z, p i * (g i * F i)) - 2 ≤ ∑ i ∈ z, p i * (g i * r i)) :
    (∑ i ∈ z, p i * (m i * F i)) - 2 ≤ ∑ i ∈ z, p i * (d i * r i) := by
  have hs : (∑ i ∈ z, p i * (m i * F i - d i * r i)) ≤
             ∑ i ∈ z, p i * (g i * F i - g i * r i) := by
    apply sum_le_sum
    intro i hi
    exact augmented (hp i hi) (hd i hi) (hg i hi) (hr i hi) (hr' i hi) (hF i hi)
  simp_rw [mul_sub, sum_sub_distrib] at hs
  linarith

theorem aligned {x y : ℝ} (h : 0 < x → 0 ≤ y) (k : 0 < y → 0 ≤ x) :
    max x 0 + max y 0 = max (x+y) 0 := by
  rcases le_or_gt x 0 with hx | hx
  · rcases le_or_gt y 0 with hy | hy
    · rw [max_eq_right hx,max_eq_right hy,max_eq_right (by linarith : x+y ≤ 0),zero_add]
    · rw [max_eq_left (k hy),max_eq_left hy.le,max_eq_left (add_nonneg (k hy) hy.le)]
  · rw [max_eq_left hx.le,max_eq_left (h hx),max_eq_left (add_nonneg hx.le (h hx))]

end
end Credit.Decision
#print axioms Credit.Decision.charge
#print axioms Credit.Decision.rounded
#print axioms Credit.Decision.augmented
#print axioms Credit.Decision.binary_payoff
#print axioms Credit.Decision.decision_bound
#print axioms Credit.Decision.aligned
