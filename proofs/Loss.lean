import Budget

namespace Credit.Loss
noncomputable section

def regret (p q f : ℝ) := max (p - q) 0 - f * (p - q)
def mismatch (p q f d g : ℝ) :=
  max (d-g) 0 * max (p-q) 0 + max (g-d) 0 * f * q
def discretize (p f d g t : ℝ) := f*p*(min d g - d*g/t)
def target (p q d : ℝ) := d * max (p-q) 0
def value (p q f d g t : ℝ) := f*(d*g/t*p - g*q)

theorem three_losses (p q f d g t : ℝ) :
    target p q d - value p q f d g t =
    min d g * regret p q f + mismatch p q f d g + discretize p f d g t := by
  unfold target value regret mismatch discretize
  rcases le_total d g with h | h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring

theorem sign_regret {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) (p q : ℝ) :
    0 ≤ regret p q f := by
  unfold regret
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hf (sub_nonpos.mpr h))
  · rw [max_eq_left (sub_nonneg.mpr h)]
    exact sub_nonneg.mpr (mul_le_of_le_one_left (sub_nonneg.mpr h) hf')

theorem sign_mismatch {q f : ℝ} (hq : 0 ≤ q) (hf : 0 ≤ f) (p d g : ℝ) :
    0 ≤ mismatch p q f d g := by
  unfold mismatch
  exact add_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    (mul_nonneg (mul_nonneg (le_max_right _ _) hf) hq)

theorem control_policy {p q f : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf' : f ≤ 1) (d g : ℝ) :
    min d g * regret p q f + mismatch p q f d g ≤
      g * regret p q f + |d-g| * p := by
  have hh : max (p-q) 0 ≤ p := max_le (sub_le_self p hq) hp
  unfold mismatch
  rcases le_total d g with h | h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
         abs_of_nonpos (sub_nonpos.mpr h)]
    have h' : f*q ≤ regret p q f + p := by
      unfold regret
      linarith [mul_le_of_le_one_left hp hf', le_max_right (p-q) (0:ℝ)]
    linarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
         abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)]

theorem gap {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    0 ≤ a - a*b/t ∧ a - a*b/t ≤ t-b := by
  rcases (ha.trans (hab.trans hb)).eq_or_lt with ht | ht
  · have h0 : a = 0 := by linarith
    have h1 : b = 0 := by linarith
    simp [h0,h1,←ht]
  · have h0 : a - a*b/t = (a/t)*(t-b) := by field_simp
    rw [h0]
    exact ⟨mul_nonneg (div_nonneg ha ht.le) (sub_nonneg.mpr hb),
      mul_le_of_le_one_left (sub_nonneg.mpr hb) ((div_le_one ht).mpr (hab.trans hb))⟩

theorem rounding {p f d g t δ : ℝ} (hp : 0 ≤ p) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (ht : max d g ≤ t) (hm : t - max d g ≤ δ) :
    0 ≤ discretize p f d g t ∧ discretize p f d g t ≤ δ*p := by
  have he : d*g = min d g * max d g := by
    rcases le_total d g with h | h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,mul_comm]
  have hs := gap (le_min hd hg) ((min_le_left d g).trans (le_max_left d g)) ht
  unfold discretize
  rw [he]
  refine ⟨mul_nonneg (mul_nonneg hf hp) hs.1, ?_⟩
  rw [mul_comm δ p]
  exact mul_le_mul (mul_le_of_le_one_left hp hf') (hs.2.trans hm) hs.1 hp

theorem integrated {ι : Type} (s : Finset ι) (p q f d g t : ι → ℝ) :
    (∑ i ∈ s, target (p i) (q i) (d i)) - (∑ i ∈ s, value (p i) (q i) (f i) (d i) (g i) (t i)) =
    (∑ i ∈ s, min (d i) (g i) * regret (p i) (q i) (f i)) +
    (∑ i ∈ s, mismatch (p i) (q i) (f i) (d i) (g i)) +
    (∑ i ∈ s, discretize (p i) (f i) (d i) (g i) (t i)) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [three_losses,Finset.sum_add_distrib]

end
end Credit.Loss
#print axioms Credit.Loss.three_losses
#print axioms Credit.Loss.sign_regret
#print axioms Credit.Loss.sign_mismatch
#print axioms Credit.Loss.control_policy
#print axioms Credit.Loss.gap
#print axioms Credit.Loss.rounding
#print axioms Credit.Loss.integrated
