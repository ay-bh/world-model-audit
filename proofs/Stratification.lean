import SmoothTransfer

namespace Credit.Stratification
noncomputable section
variable {I : Type} [Fintype I]

theorem chord {a b u v p : ℝ} (hab : a ≤ b) (ha : a ≤ u) (hb : u ≤ b)
    (hp : a ≤ p) (hq : p ≤ b) (hv : 0 ≤ v) (hw : v ≤ 1) :
    (b-a)*(u*v-p*v) ≤ (b-p)*(u-a) := by
  rcases le_total u p with h | h
  · have z := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hv)
    linarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ha)]
  · have z := mul_nonneg (sub_nonneg.mpr hab)
      (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hw))
    linarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hb)]

theorem covariance (P : Prob I) (u v : I → ℝ) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ i, a ≤ u i ∧ u i ≤ b) (g : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    P.mean (fun i => u i*v i) - P.mean u * P.mean v ≤ (b-a)/4 := by
  have ha : a ≤ P.mean u := (P.const a).symm.trans_le (P.mono (fun i => (h i).1))
  have hb : P.mean u ≤ b := (P.mono (fun i => (h i).2)).trans_eq (P.const b)
  rcases hab.eq_or_lt with rfl | lt
  · have e : u = fun _ => a := funext fun i => le_antisymm (h i).2 (h i).1
    rw [e,P.mean_mul,P.const]
    linarith
  · have e := P.mono (fun i => chord hab (h i).1 (h i).2 ha hb (g i).1 (g i).2)
    rw [P.mean_mul,P.mean_sub,P.mean_mul,P.mean_mul,P.mean_sub,P.const] at e
    apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    linarith [sq_nonneg (2*P.mean u-a-b)]

theorem assignment_bias {p s d a b r : ℝ}
    (hp : 0 < p) (h1 : p < 1)
    (u : a-p*s ≤ r/4) (v : b-p*d ≤ r/4) :
    a/p - (d-b)/(1-p) - (s-d) ≤ r/(4*p*(1-p)) := by
  have ht := sub_pos.mpr h1
  have w := mul_le_mul_of_nonneg_right u ht.le
  have z := mul_le_mul_of_nonneg_right v hp.le
  field_simp
  linarith

theorem contrast (P : Prob I) (u v w : I → ℝ) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ i, a ≤ u i ∧ u i ≤ b)
    (g : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (k : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hp : 0 < P.mean u) (hq : P.mean u < 1) :
    P.mean (fun i => u i * v i) / P.mean u -
      (P.mean w - P.mean (fun i => u i * w i))/(1-P.mean u)
      - (P.mean v-P.mean w) ≤ (b-a)/(4*P.mean u*(1-P.mean u)) := by
  have h1 := covariance P u v hab h g
  have h2 := covariance P u w hab h k
  have e : P.mean (fun i => u i * w i) - P.mean u * P.mean w ≤ (b-a)/4 := h2
  exact assignment_bias hp hq h1 e

end
end Credit.Stratification
#print axioms Credit.Stratification.chord
#print axioms Credit.Stratification.covariance
#print axioms Credit.Stratification.assignment_bias
#print axioms Credit.Stratification.contrast
