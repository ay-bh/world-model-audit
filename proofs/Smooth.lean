import Decision

namespace Credit.Smooth
noncomputable section
open Finset

structure Row where
  d0 : ℝ
  d1 : ℝ
  s0 : ℝ
  s1 : ℝ

def put (p e a b : ℝ) : Row :=
  ⟨p*(1-e)*(1-a),p*(1-e)*a,p*e*(1-b),p*e*b⟩
def avg (v w : Row) : Row :=
  ⟨(v.d0+w.d0)/2,(v.d1+w.d1)/2,(v.s0+w.s0)/2,(v.s1+w.s1)/2⟩
def tvPart (v w : Row) : ℝ :=
  max (v.d0-w.d0) 0 + max (v.d1-w.d1) 0 +
  max (v.s0-w.s0) 0 + max (v.s1-w.s1) 0
def gain (v w : Row) : ℝ := v.d0 - w.d0 + v.s1 - w.s1
def report (u : ℝ) := (3+u)/6
def cmd (u : ℝ) := (8-3*u+u^2)/16
def value (u c : ℝ) := 3/4 - 3*u/20 + c
def ref (t c : ℝ) := 3/4 - t*(17-t)/160 + c
def other (t c : ℝ) := 3/4 + t*(1-t)/160 + c
def model (t e : ℝ) := put (1/2) e (19/20) (11/20-t/10)
def alt (u c : ℝ) := put (report u) (cmd u) (value u c) (value u c)
def original (t c : ℝ) := put (1/2) (1/2) (ref t c) (other t c)

theorem mixture (u c : ℝ) :
    avg (alt u c) (alt (-u) c) = original (u^2) c := by
  unfold avg alt original put other ref value report cmd
  simp only
  congr 1 <;> ring

theorem common_mix (u : ℝ) :
    avg (model (u^2) (cmd u)) (model (u^2) (cmd (-u))) =
      model (u^2) (1/2+u^2/16) := by
  unfold avg model put cmd
  simp only
  congr 1 <;> ring

theorem row_ranges {u c : ℝ} (hu : -1 ≤ u) (hu' : u ≤ 1)
    (hc : -(1/100) ≤ c) (hc' : c ≤ 1/100) :
    1/3 ≤ report u ∧ report u ≤ 2/3 ∧ 1/4 ≤ cmd u ∧ cmd u ≤ 3/4 ∧
    59/100 ≤ value u c ∧ value u c ≤ 91/100 := by
  unfold report cmd value
  have h : u^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hu)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg u]

theorem cmd_lipschitz {u v : ℝ} (hu : -1 ≤ u) (hu' : u ≤ 1)
    (hv : -1 ≤ v) (hv' : v ≤ 1) :
    |cmd u - cmd v| ≤ (5/16)*|u-v| := by
  have eq : cmd u - cmd v = ((u+v-3)/16)*(u-v) := by unfold cmd; ring
  rw [eq,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith

theorem sign_rule (p e a b t : ℝ)
    (he : 0 ≤ e) (he' : e ≤ 1)
    (h0 : 1/40 ≤ p*(1-a)) (h1 : p*a ≤ 19/40)
    (h2 : p*(1-b) ≤ 9/40+t/20) (h3 : 11/40-t/20 ≤ p*b) :
    tvPart (put p e a b) (model t e) = gain (put p e a b) (model t e) := by
  have hn := sub_nonneg.mpr he'
  have h0' := mul_nonneg hn (sub_nonneg.mpr h0)
  have h1' := mul_nonneg hn (sub_nonneg.mpr h1)
  have h2' := mul_nonneg he (sub_nonneg.mpr h2)
  have h3' := mul_nonneg he (sub_nonneg.mpr h3)
  unfold tvPart gain model put
  simp only
  rw [max_eq_left (by linarith only [h0']),max_eq_right (by linarith only [h1']),
      max_eq_right (by linarith only [h2']),max_eq_left (by linarith only [h3'])]
  ring

theorem alt_sign {u c : ℝ} (hu : -1 ≤ u) (hu' : u ≤ 1)
    (hc : -(1/100) ≤ c) (hc' : c ≤ 1/100) :
    tvPart (alt u c) (model (u^2) (cmd u)) = gain (alt u c) (model (u^2) (cmd u)) := by
  obtain ⟨hp,_,he,he',_,_⟩ := row_ranges hu hu' hc hc'
  have hlo := mul_nonneg (by linarith : 0 ≤ report u) (sub_nonneg.mpr hc)
  have hhi := mul_nonneg (by linarith : 0 ≤ report u) (sub_nonneg.mpr hc')
  unfold alt
  apply sign_rule _ _ _ _ _ (by linarith) (by linarith)
  all_goals
    unfold report value at *
    nlinarith [sq_nonneg (u-1),sq_nonneg (u+1),sq_nonneg u]

theorem true_sign {t c : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : -(1/100) ≤ c) (hc' : c ≤ 1/100) :
    tvPart (original t c) (model t (1/2)) = gain (original t c) (model t (1/2)) := by
  unfold original
  apply sign_rule _ _ _ _ _ (by norm_num) (by norm_num)
  all_goals
    simp only [ref, other]
    nlinarith [sq_nonneg t,mul_nonneg ht (sub_nonneg.mpr ht')]

theorem alt_tv {u c : ℝ} (hu : -1 ≤ u) (hu' : u ≤ 1)
    (hc : -(1/100) ≤ c) (hc' : c ≤ 1/100) :
    tvPart (alt u c) (model (u^2) (cmd u)) +
    tvPart (alt (-u) c) (model (u^2) (cmd (-u))) = 1/5+3*(u^2)/40 := by
  have h := alt_sign (u := -u) (by linarith) (by linarith) hc hc'
  rw [neg_sq] at h
  rw [alt_sign hu hu' hc hc',h]
  unfold gain model alt put cmd value report
  simp only
  ring

theorem true_tv {t c : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : -(1/100) ≤ c) (hc' : c ≤ 1/100) :
    2*tvPart (original t c) (model t (1/2)) = 1/5+t*(17-t)/160 := by
  rw [true_sign ht ht' hc hc']
  unfold gain model original put ref other
  simp only
  ring

theorem loss {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (c : ℝ) :
    max (ref t c) (other t c) - ref t c = t*(9-t)/80 ∧
    t/10 ≤ t*(9-t)/80 := by
  have h : t/10 ≤ t*(9-t)/80 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  have eq : other t c - ref t c = t*(9-t)/80 := by unfold other ref; ring
  rw [max_eq_right (by linarith : ref t c ≤ other t c)]
  exact ⟨eq,h⟩

theorem calibration (t c : ℝ) :
    (ref t c + other t c)/2 = (19/20 + (11/20-t/10))/2 + c := by
  unfold ref other
  ring

theorem delta {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/5+3*t/40 ≤ 11/40 ∧
    1/5+t/10 ≤ 1/5+t*(17-t)/160 ∧
    t/40 ≤ (1/5+t*(17-t)/160) - (1/5+3*t/40) := by
  refine ⟨?_,?_,?_⟩ <;> nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]

theorem collision_number : (1:ℝ)/20 + (262144:ℝ)*262143/(2*2^48) < 50123/1000000 := by
  norm_num

end
end Credit.Smooth
#print axioms Credit.Smooth.mixture
#print axioms Credit.Smooth.common_mix
#print axioms Credit.Smooth.row_ranges
#print axioms Credit.Smooth.cmd_lipschitz
#print axioms Credit.Smooth.sign_rule
#print axioms Credit.Smooth.alt_sign
#print axioms Credit.Smooth.true_sign
#print axioms Credit.Smooth.alt_tv
#print axioms Credit.Smooth.true_tv
#print axioms Credit.Smooth.loss
#print axioms Credit.Smooth.calibration
#print axioms Credit.Smooth.delta
#print axioms Credit.Smooth.collision_number
