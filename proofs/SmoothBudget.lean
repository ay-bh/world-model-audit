import Stratification

namespace Credit.SmoothBudget
noncomputable section
open Finset Credit.Many Credit.Smooth
open scoped Classical

variable {Key Reply Tag : Type} [Fintype Tag] [Nonempty Tag]

theorem tagged_reply (tag : Key → Tag) (ref : Key → Reply) (alt : Tag → Key → Reply)
    (h : ∀ t a, t ≠ tag a → alt t a = ref a) (a : Key) :
    (Prob.uniform Tag).mean (fun t => Credit.Budget.neq (ref a) (alt t a))
       ≤ 1/(Fintype.card Tag : ℝ) := by
  have e (t : Tag) : Credit.Budget.neq (ref a) (alt t a)
      ≤ if t = tag a then (1:ℝ) else 0 := by
    by_cases ht : t = tag a
    · rw [ite_eq_left ht]
      unfold Credit.Budget.neq
      split <;> norm_num
    · rw [h t a ht,ite_eq_right ht]
      simp [Credit.Budget.neq]
  refine le_trans ((Prob.uniform Tag).mono e) ?_
  simp [Prob.mean,cost,Prob.uniform]

theorem adaptive_tag (tag : Key → Tag) (ref : Key → Reply) (alt : Tag → Key → Reply)
    (h : ∀ t a, t ≠ tag a → alt t a = ref a)
    (ask : List Reply → Key) (k : ℕ) (f : List Reply → ℝ)
    (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) :
    f (Credit.Budget.answers ask ref k) ≤
      (Prob.uniform Tag).mean (fun t => f (Credit.Budget.answers ask (alt t) k)) +
         (k : ℝ) / Fintype.card Tag := by
  simpa only [mul_one_div] using
    Credit.Budget.transfer (Prob.uniform Tag) ask ref alt _ (tagged_reply tag ref alt h) k f hf

theorem conditional_transfer {I : Type} [Fintype I] [Nonempty I] {n : ℕ}
    (g h : (Fin n → I) → ℝ) {a r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ x, g x ≤ 1) (hh : ∀ x, 0 ≤ h x)
    (he : ∀ x, Function.Injective x → g x ≤ h x + r)
    (ha : ((Prob.uniform I).iid n).mean h ≤ a) :
    ((Prob.uniform I).iid n).mean g ≤ a + r + (n.choose 2:ℝ) / Fintype.card I := by
  have hi (x : Fin n → I) : g x ≤ (h x + r) + clash x := by
    by_cases d : Function.Injective x
    · simpa [clash,d] using he x d
    · rw [show clash x = 1 by simp [clash,d]]
      linarith [hh x,hg x]
  have hk := birthday (Prob.uniform I) n
  rw [uniform_concentration,mul_one_div] at hk
  refine le_trans (((Prob.uniform I).iid n).mono hi) ?_
  rw [Prob.mean_add,Prob.mean_add,Prob.const]
  linarith

theorem joint_gap {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t/40 ≤ (1/5+t*(17-t)/160) - (1/5+3*t/40) ∧ t/40 ≤ t*(9-t)/80 := by
  constructor
  · exact (delta ht ht').2.2
  · nlinarith

theorem dyadic {k s m g : ℝ} (hk : 0 < k) (hs : 2*k ≤ s) (hu : s ≤ 4*k)
    (hm : 0 ≤ m) (hg : m/40 ≤ g) :
    k/s ≤ 1/2 ∧ m/(160*k) ≤ g/s := by
  have hp : 0 < s := by linarith
  constructor
  · rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ)<2)]
    linarith
  · rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith [mul_le_mul_of_nonneg_left hu hm,mul_le_mul_of_nonneg_right hg hk.le]

theorem nonrejection {a b collision touched : ℝ} (ha : a ≤ 1/20) (hb : b ≤ 1/20)
    (hc : collision ≤ 1/8) (ht : touched ≤ 1/2) :
    a + touched + collision < 1-b := by linarith

theorem amplitude {b d : ℝ} (hd : 0 < d) (hb : b = 32*d/3) :
    2*d/b*(1/16+2/3) = 70/512 ∧ 5/16*b = 10*d/3 := by
  subst b
  constructor
  · field_simp
    ring
  · ring

def moved0 (t e : ℝ) := ref t 0 + e*t
def moved1 (t e : ℝ) := other t 0 - e*t

theorem perturb {t e : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1/20) :
    3/5 ≤ moved0 t e ∧ moved0 t e ≤ moved1 t e ∧ moved1 t e ≤ 4/5 ∧
    (moved0 t e + moved1 t e)/2 = (ref t 0 + other t 0)/2 ∧
    max (moved0 t e) (moved1 t e) - moved0 t e = t*(9-t)/80 - 2*e*t ∧
    2*tvPart (put (1/2) (1/2) (moved0 t e) (moved1 t e)) (model t (1/2))
       = 1/5+t*(17-t)/160 - e*t := by
  have h0 : 3/5 ≤ moved0 t e := by
    unfold moved0 ref
    nlinarith [mul_nonneg he ht]
  have h1 : moved1 t e ≤ 4/5 := by
    unfold moved1 other
    nlinarith [mul_nonneg he ht,sq_nonneg t]
  have h : moved0 t e ≤ moved1 t e := by
    unfold moved0 moved1 other ref
    nlinarith [mul_le_mul_of_nonneg_right he' ht]
  refine ⟨h0,h,h1,?_,?_,?_⟩
  · unfold moved0 moved1
    ring
  · rw [max_eq_right h]
    unfold moved0 moved1 other ref
    ring
  · rw [sign_rule _ _ _ _ _ (by norm_num) (by norm_num)
          (by linarith) (by linarith) (by linarith) (by linarith)]
    unfold gain Credit.Smooth.model
    simp only [put,moved0,moved1,other,ref]
    ring

theorem bernoulli_chi {v t e : ℝ} (hv : 64/100 ≤ v) (hv' : v ≤ 77/100)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (e*t)^2/v + (e*t)^2/(1-v) ≤ 6*e^2 := by
  have p : 0 < v := by linarith
  have q : 0 < 1-v := by linarith
  have z : 1 ≤ 6*(v*(1-v)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hv')]
  have h : (e*t)^2 ≤ e^2 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (show t^2 ≤ 1 by nlinarith) (sq_nonneg e)]
  have eq : (e*t)^2/v + (e*t)^2/(1-v) = (e*t)^2/(v*(1-v)) := by
    field_simp
    ring
  rw [eq,div_le_iff₀ (mul_pos p q)]
  nlinarith [mul_le_mul_of_nonneg_left z (sq_nonneg e)]

theorem precision {n k m u : ℝ} (hn : 0 < n) (hk : 0 < k)
    (h0 : m/(20*n) ≤ u) (h1 : m/(160*k) ≤ u) :
    m/180*(1/n+1/k) ≤ u := by
  have a : m/(20*n) = (m/n)/20 := by field_simp
  have b : m/(160*k) = (m/k)/160 := by field_simp
  have z : m/180*(1/n+1/k) = (m/n+m/k)/180 := by ring
  rw [z]
  linarith

end
end Credit.SmoothBudget
#print axioms Credit.SmoothBudget.tagged_reply
#print axioms Credit.SmoothBudget.adaptive_tag
#print axioms Credit.SmoothBudget.conditional_transfer
#print axioms Credit.SmoothBudget.joint_gap
#print axioms Credit.SmoothBudget.dyadic
#print axioms Credit.SmoothBudget.nonrejection
#print axioms Credit.SmoothBudget.amplitude
#print axioms Credit.SmoothBudget.perturb
#print axioms Credit.SmoothBudget.bernoulli_chi
#print axioms Credit.SmoothBudget.precision
