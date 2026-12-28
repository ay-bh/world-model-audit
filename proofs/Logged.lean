import Agreement

namespace Credit.Logged
noncomputable section
open Finset
variable {O A Y I : Type} [Fintype O] [Fintype A] [Fintype Y] [Fintype I]

theorem fixed_budget (q : Prob O) (π : O → Prob A) (w : O → A → Prob Y)
    (g : O × (A × Y) → ℝ) (d : O → ℝ)
    (hd : ∀ o, ((π o).pair (w o)).mean (fun a => g (o,a)) = d o) :
    (q.pair (fun o => (π o).pair (w o))).mean g = q.mean d := by
  rw [Prob.mean_pair]
  simp only [hd]

theorem valid (p : Prob (O × (A × Y))) (q : Prob O) (π : O → Prob A)
    (w : O → A → Prob Y) (g : O × (A × Y) → ℝ) (d : O → ℝ)
    (hg : g ∈ Set.Icc 0 1)
    (hd : ∀ o, ((π o).pair (w o)).mean (fun a => g (o,a)) = d o) :
    p.mean g - q.mean d ≤ p.tv (q.pair (fun o => (π o).pair (w o))) := by
  rw [← fixed_budget q π w g d hd]
  exact Prob.test_le _ _ hg

def Fills (v w g : I → ℝ) (t : ℝ) : Prop :=
  ∀ i, (t*w i < v i → g i = 1) ∧ (v i < t*w i → g i = 0)

theorem optimal (v w : I → ℝ) {g f : I → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h : Fills v w g t) (hf : f ∈ Set.Icc 0 1)
    (budget : cost w f ≤ cost w g) : cost v f ≤ cost v g := by
  have aux (i : I) : v i * f i - v i * g i ≤ t * (w i * f i - w i * g i) := by
    have lo : 0 ≤ f i := hf.1 i
    have hi : f i ≤ 1 := hf.2 i
    rcases lt_trichotomy (v i) (t*w i) with l|e|r
    · rw [(h i).2 l]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l.le) lo]
    · rw [e]
      exact le_of_eq (by ring)
    · rw [(h i).1 r]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr r.le) (sub_nonpos.mpr hi)]
  have step := sum_le_sum (s := univ) (fun i _ => aux i)
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib] at step
  change cost v f - cost v g ≤ t * (cost w f - cost w g) at step
  exact sub_nonpos.mp (step.trans (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr budget)))

theorem clip_dominates (f d : ℝ) (hf : f ≤ 1) :
    f - max 0 (1-d) ≤ f * min 1 d := by
  rcases le_total d 1 with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr h)]
  · rw [max_eq_left (sub_nonpos.mpr h),min_eq_left h]
    simp

theorem clipped_cost (p b f : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b) (hf : 0 ≤ f) :
    p * (f * min 1 (b/p)) ≤ b * f := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact mul_nonneg hb hf
  have aux := (le_div_iff₀ h).mp (min_le_right (1:ℝ) (b/p))
  calc
    _ = (min 1 (b/p) * p) * f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right aux hf

def atom (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def after (p : ℝ) (o : Bool) : ℝ := if o then p else 1/4
def record (u v : ℝ) (o y a b : Bool) : ℝ :=
  atom u o * atom (3/4) y * atom (1/2) a * atom (after v o) b

theorem one_reply (o y a b : Bool) :
    (record (2/5) (2/5) o y a b + record (3/5) (3/20) o y a b)/2 =
    record (1/2) (1/4) o y a b := by
  cases o <;> cases y <;> cases a <;> cases b <;> norm_num [record,atom,after]

def atomGap (u v : ℝ) (o y : Bool) :=
  |atom u o * atom (3/4) y - atom (1/2) o * atom (after v o) y|
def discrepancy (u v : ℝ) :=
  (atomGap u v false false + atomGap u v false true +
   atomGap u v true false + atomGap u v true true)/2

theorem design_error : discrepancy (1/2) (1/4) = 1/2 := by
  norm_num [discrepancy,atomGap,atom,after]
theorem mixture_error :
    (discrepancy (2/5) (2/5) + discrepancy (3/5) (3/20))/2 = 39/80 := by
  norm_num [discrepancy,atomGap,atom,after]
theorem two_replies :
    ((2/5)*(2/5)^2+(3/5)*(3/20)^2)/2 - (1/2:ℝ)*(1/4)^2 = 3/400 := by
  norm_num

theorem pair_identity (realMean : ℝ) (b a m d : O → ℝ)
    (hd : ∀ i, 0 < d i) :
    realMean - (∑ i, b i) + (∑ i, (b i - a i)*m i*(2 / d i - m i / (d i)^2)) =
    realMean - (∑ i, a i) - (∑ i, (b i - a i) * (1 - m i/d i)^2) := by
  have row (i : O) :
      (b i-a i)*m i*(2/d i-m i/(d i)^2) = b i-a i-(b i-a i)*(1-m i/d i)^2 := by
    have h := (hd i).ne'
    field_simp
    ring
  simp only [row,sum_sub_distrib]
  ring

theorem pair_safe (realMean : ℝ) (b a m d : O → ℝ)
    (hd : ∀ i, 0 < d i) (hb : ∀ i, a i ≤ b i) :
    realMean - (∑ i, b i) + (∑ i, (b i - a i)*m i*(2 / d i - m i / (d i)^2)) ≤
    realMean - (∑ i, a i) := by
  rw [pair_identity _ _ _ _ _ hd]
  exact sub_le_self _ (sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hb i)) (sq_nonneg _))

theorem pair_tight (realMean : ℝ) (b a m : O → ℝ)
    (hm : ∀ i, 0 < m i) :
    realMean - (∑ i, b i) + (∑ i, (b i - a i)*m i*(2 / m i - m i / (m i)^2)) =
    realMean - (∑ i, a i) := by
  rw [pair_identity _ _ _ _ _ hm]
  have zero (i : O) : (b i - a i)*(1 - m i/m i)^2 = 0 := by
    simp [div_self (hm i).ne']
  simp only [zero,sum_const_zero,sub_zero]

theorem shrink {d m f : ℝ} (hd : 0 ≤ d) (hdm : d ≤ m) (hm : 0 < m)
    (f0 : 0 ≤ f) (f1 : f ≤ 1) :
    0 ≤ f * (d/m) ∧ f * (d/m) ≤ 1 ∧ m * (d/m) = d := by
  have h := div_nonneg hd hm.le
  have h1 := (div_le_one hm).mpr hdm
  refine ⟨mul_nonneg f0 h, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right f1 h).trans (by rwa [one_mul])
  · field_simp

def residual (y d u : ℝ) := (y-u)*(d+1-2*u)
theorem bracket (y d a b t : ℝ) :
    (1-t)*residual y d a + t*residual y d b -
      residual y d ((1-t)*a+t*b) = 2*t*(1-t)*(b-a)^2 := by
  unfold residual
  ring

theorem bracket_bound (y d a b t : ℝ) :
    (1-t)*residual y d a + t*residual y d b - (b-a)^2/2 ≤
      residual y d ((1-t)*a+t*b) := by
  have h := bracket y d a b t
  have ht : 2*t*(1-t) ≤ 1/2 := by nlinarith [sq_nonneg (t-1/2)]
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (b-a))]

theorem residual_floor {y d t : ℝ} (lo : 0 ≤ y) (hi : y ≤ 1)
    (dl : -1 ≤ d) (dh : d ≤ 1) (tl : 0 ≤ t) (th : t ≤ 1) :
    -1/2 ≤ residual y d t := by
  unfold residual
  have sq : -1/2 ≤ -2*t*(1-t) := by nlinarith [sq_nonneg (t-1/2)]
  rcases le_total y t with h|h
  · have a := mul_le_mul_of_nonpos_left (show d+1-2*t ≤ 2*(1-t) by linarith) (sub_nonpos.mpr h)
    nlinarith [mul_nonneg lo (sub_nonneg.mpr th)]
  · have a := mul_le_mul_of_nonneg_left (show -2*t ≤ d+1-2*t by linarith) (sub_nonneg.mpr h)
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) tl]

end
end Credit.Logged

#print axioms Credit.Logged.fixed_budget
#print axioms Credit.Logged.valid
#print axioms Credit.Logged.optimal
#print axioms Credit.Logged.clip_dominates
#print axioms Credit.Logged.clipped_cost
#print axioms Credit.Logged.one_reply
#print axioms Credit.Logged.design_error
#print axioms Credit.Logged.mixture_error
#print axioms Credit.Logged.two_replies

#print axioms Credit.Logged.pair_identity
#print axioms Credit.Logged.pair_safe
#print axioms Credit.Logged.pair_tight
#print axioms Credit.Logged.shrink
#print axioms Credit.Logged.bracket
#print axioms Credit.Logged.bracket_bound
#print axioms Credit.Logged.residual_floor
