import DimensionFree

namespace Credit.OneBit
noncomputable section
open Finset Real
variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A]

def moment (p : H → ℝ) (r : H → A → ℝ) :=
  ∑ h, p h * ∑ a, (r h a)^2

def discrepancy (w : I → ℝ) (p : I → H → ℝ) (r : I → H → A → ℝ)
    (q : H → A → ℝ) :=
  ∑ i, w i * ∑ h, p i h * ∑ a, (r i h a-q h a)^2

structure Marginals (w : I → ℝ) (p : I → H → ℝ) (r : I → H → A → ℝ)
    (p₀ : H → ℝ) (q : H → A → ℝ) : Prop where
  reach : ∀ h, (∑ i, w i*p i h) = p₀ h
  row : ∀ h a, (∑ i, w i*p i h*r i h a) = p₀ h*q h a

variable {w : I → ℝ} {p : I → H → ℝ} {r : I → H → A → ℝ}
  {p₀ : H → ℝ} {q : H → A → ℝ}

theorem order_sums (w : I → ℝ) (p : I → H → ℝ) (u : I → H → A → ℝ) :
    (∑ i, w i * ∑ h, p i h * ∑ a, u i h a) =
    ∑ h, ∑ a, ∑ i, w i*p i h*u i h a := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl (fun h _ => sum_comm)

omit [Fintype H] [Fintype A] in
theorem Marginals.at_symbol (m : Marginals w p r p₀ q) (h : H) (a : A) :
    (∑ i, w i*p i h*(r i h a-q h a)^2) =
      (∑ i, w i*p i h*(r i h a)^2)-p₀ h*(q h a)^2 := by
  have e (i : I) : w i*p i h*(r i h a-q h a)^2 =
      w i*p i h*(r i h a)^2-2*q h a*(w i*p i h*r i h a)+(q h a)^2*(w i*p i h) := by
    ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,m.row,m.reach]
  ring

theorem Marginals.identity (m : Marginals w p r p₀ q) :
    (∑ i, w i*moment (p i) (r i))-moment p₀ q = discrepancy w p r q := by
  unfold moment discrepancy
  rw [order_sums w p (fun i h a => (r i h a)^2),
    order_sums w p (fun i h a => (r i h a-q h a)^2)]
  simp only [m.at_symbol,sum_sub_distrib,mul_sum]

theorem discrepancy_nonneg (hw : 0 ≤ w) (hp : ∀ i h, 0 ≤ p i h) (r : I → H → A → ℝ)
    (q : H → A → ℝ) : 0 ≤ discrepancy w p r q :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (sum_nonneg fun h _ => mul_nonneg
    (hp i h) (sum_nonneg fun _ _ => sq_nonneg _))

theorem Marginals.upper (m : Marginals w p r p₀ q) {δ : ℝ}
    (h : (∑ i, w i*moment (p i) (r i)) ≤ moment p₀ q+δ) :
    discrepancy w p r q ≤ δ := by
  rw [← m.identity]
  exact sub_le_iff_le_add'.mpr h

theorem Marginals.row_error (m : Marginals w p r p₀ q)
    (hw : 0 ≤ w) (hp : ∀ i h, 0 ≤ p i h) {δ : ℝ}
    (h : (∑ i, w i*moment (p i) (r i)) ≤ moment p₀ q+δ) (i : I) (j : H) :
    w i*p i j*(∑ a, (r i j a-q j a)^2) ≤ δ := by
  let L (i : I) (j : H) := ∑ a, (r i j a-q j a)^2
  have u (k : I) (t : H) : 0 ≤ p k t*L k t :=
    mul_nonneg (hp k t) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left
    (single_le_sum (s:=univ) (fun t _ => u i t) (mem_univ j)) (hw i)) ?_
  exact (single_le_sum (s:=univ)
    (fun k _ => mul_nonneg (hw k) (sum_nonneg (fun t _ => u k t))) (mem_univ i)).trans
      (m.upper h)

theorem Marginals.identify (m : Marginals w p r p₀ q)
    (hw : 0 ≤ w) (hp : ∀ i h, 0 ≤ p i h)
    (h : (∑ i, w i*moment (p i) (r i)) ≤ moment p₀ q)
    {i : I} {j : H} (a : 0 < w i) (b : 0 < p i j) : r i j = q j := by
  have v := m.row_error hw hp (δ:=0) (by simpa using h) i j
  have z : (∑ t, (r i j t-q j t)^2) ≤ 0 := nonpos_of_mul_nonpos_right v (mul_pos a b)
  funext t
  have e := (single_le_sum (s:=univ) (f:=fun y => (r i j y-q j y)^2)
    (fun y _ => sq_nonneg _) (mem_univ t)).trans z
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _)))

theorem Marginals.equal_iff (m : Marginals w p r p₀ q)
    (hw : 0 ≤ w) (hp : ∀ i h, 0 ≤ p i h) :
    (∑ i, w i*moment (p i) (r i)) = moment p₀ q ↔
    ∀ i h, 0 < w i → 0 < p i h → r i h = q h := by
  constructor
  · exact fun e _ _ a b => m.identify hw hp e.le a b
  · intro e
    apply sub_eq_zero.mp
    rw [m.identity]
    apply sum_eq_zero
    intro i _
    by_cases a : 0 < w i
    · apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro j _
      by_cases b : 0 < p i j
      · simp [e i j a b]
      · rw [le_antisymm (not_lt.mp b) (hp i j),zero_mul]
    · rw [le_antisymm (not_lt.mp a) (hw i),zero_mul]

end
end Credit.OneBit

namespace Credit.OneBit
noncomputable section
open Finset Real
open scoped Classical
variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A]

theorem weighted_cs (w f : I → ℝ) (h : 0 ≤ w) :
    (∑ i, w i*|f i|)^2 ≤ (∑ i, w i)*(∑ i, w i*(f i)^2) := by
  have e := sum_mul_sq_le_sq_mul_sq univ (fun i => √(w i))
    (fun i => √(w i)*|f i|)
  simp only [← mul_assoc,← sq,sq_sqrt (h _),mul_pow,sq_abs] at e
  exact e

def variation (w : I → ℝ) (p : I → H → ℝ) (r : I → H → A → ℝ)
    (q : H → A → ℝ) :=
  (∑ i, w i * ∑ h, p i h * ∑ a, |r i h a-q h a|)/2

theorem variation_sq {w : I → ℝ} {p : I → H → ℝ}
    (hw : 0 ≤ w) (hp : ∀ i h, 0 ≤ p i h)
    (r : I → H → A → ℝ) (q : H → A → ℝ) :
    (2*variation w p r q)^2 ≤
      Fintype.card A * (∑ i, w i * ∑ h, p i h) * discrepancy w p r q := by
  let u := fun x : I × H × A => w x.1*p x.1 x.2.1
  let f := fun x : I × H × A => r x.1 x.2.1 x.2.2-q x.2.1 x.2.2
  have l := weighted_cs u f (fun x => mul_nonneg (hw _) (hp _ _))
  have e : (∑ x, u x) = Fintype.card A * (∑ i, w i * ∑ h, p i h) := by
    simp only [Fintype.sum_prod_type,u,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    simp only [mul_left_comm (w _) (Fintype.card A:ℝ),← mul_sum]
  rw [e] at l
  unfold variation discrepancy
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simpa only [Fintype.sum_prod_type,u,f,mul_assoc,← mul_sum] using l

theorem Marginals.variation_le {w : I → ℝ} {p : I → H → ℝ} {r : I → H → A → ℝ}
    {p₀ : H → ℝ} {q : H → A → ℝ} (m : Marginals w p r p₀ q)
    (hw : 0 ≤ w) (hp : ∀ i h, 0 ≤ p i h) {δ : ℝ}
    (h : (∑ i, w i*moment (p i) (r i)) ≤ moment p₀ q+δ) :
    variation w p r q ≤ √(Fintype.card A * (∑ j, p₀ j) * δ)/2 := by
  have e : (∑ i, w i * ∑ j, p i j) = ∑ j, p₀ j := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [m.reach]
  have z : 0 ≤ ∑ j, p₀ j := by
    rw [← e]
    exact sum_nonneg fun i _ => mul_nonneg (hw _) (sum_nonneg fun j _ => hp _ _)
  have u := variation_sq hw hp r q
  rw [e] at u
  have v := le_sqrt_of_sq_le (u.trans
    (mul_le_mul_of_nonneg_left (m.upper h) (mul_nonneg (Nat.cast_nonneg _) z)))
  linarith only [v]

theorem variation_tv (w : I → ℝ) (p : I → H → ℝ) (r : I → H → Prob A)
    (q : H → Prob A) :
    variation w p (fun i h => (r i h).p) (fun h => (q h).p) =
      ∑ i, w i * ∑ h, p i h * (r i h).tv (q h) := by
  simp only [variation,Prob.tv_abs]
  have t (i : I) (h : H) : p i h * (2*(r i h).tv (q h)) =
      2*(p i h * (r i h).tv (q h)) := mul_left_comm _ _ _
  simp only [t,← mul_sum,mul_left_comm (w _) 2]
  ring

def matchBit (a b : A) : ℝ := if a = b then 1 else 0

theorem match_mean (r : Prob A) :
    r.mean (fun a => r.mean (matchBit a)) = ∑ a, (r.p a)^2 := by
  simp [Prob.mean,cost,matchBit,sq]

def score (q : Prob A) (a : A) (bit : ℝ) := bit-2*q.p a+∑ t, (q.p t)^2

theorem score_identity (r q : Prob A) :
    r.mean (fun a => r.mean (fun b => score q a (matchBit a b))) =
      ∑ t, (r.p t-q.p t)^2 := by
  simp only [score,Prob.mean_add,Prob.mean_sub,Prob.const,match_mean]
  simp only [Prob.mean,cost,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem score_bounds (q : Prob A) (a b : A) :
    -1 ≤ score q a (matchBit a b) ∧ score q a (matchBit a b) ≤ 2 := by
  have k : 0 ≤ matchBit a b ∧ matchBit a b ≤ 1 := by unfold matchBit; split <;> norm_num
  have h := single_le_sum (s:=univ) (f:=fun x => (q.p x)^2) (fun _ _ => sq_nonneg _)
    (mem_univ a)
  have e : (∑ t, (q.p t)^2) ≤ 1 :=
    (sum_le_sum (s:=univ) fun i _ => (sq (q.p i)).trans_le
      (mul_le_of_le_one_right (q.nn i) (q.le_one i))).trans_eq q.sum
  unfold score
  constructor
  · linarith only [h,k.1,sq_nonneg (1-q.p a)]
  · linarith only [e,k.2,q.nn a]

end
end Credit.OneBit

namespace Credit.OneBit
noncomputable section
open Finset Real Hidden
variable {Y : Type} [Fintype Y] {n : ℕ}

theorem one_step {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -(x*(a-min a b)) ≤ min (x*a) (y*b) - min (x*a) (y*a) ∧
    min (x*a) (y*b) - min (x*a) (y*a) ≤ x*(b-min a b) := by
  let c := min a b
  have ca : c ≤ a := min_le_left a b
  have cb : c ≤ b := min_le_right a b
  have h : min x y * c ≤ min (x*a) (y*b) := by
    rw [min_mul_of_nonneg _ _ (le_min ha hb)]
    exact min_le_min (mul_le_mul_of_nonneg_left ca hx) (mul_le_mul_of_nonneg_left cb hy)
  have k : min (x*a) (y*b) ≤ min x y * (a+b-c) := by
    rw [min_mul_of_nonneg _ _ (by linarith only [ha,cb])]
    exact min_le_min (mul_le_mul_of_nonneg_left (by linarith only [cb]) hx)
      (mul_le_mul_of_nonneg_left (by linarith only [ca]) hy)
  rw [← min_mul_of_nonneg _ _ ha]
  have l := min_le_left x y
  change -(x*(a-c)) ≤ _ ∧ _ ≤ x*(b-c)
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr ca)]
  · linarith only [k,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr cb)]

def overlap (P Q : Kernel Y n) (x y : ℝ) :=
  ∑ w, min (x*P.law.p w) (y*Q.law.p w)

theorem overlap_step (P Q : Kernel Y (n+1)) (x y : ℝ) :
    overlap P Q x y = ∑ j, overlap (P.next j) (Q.next j)
      (x*P.row.p j) (y*Q.row.p j) := by
  rw [overlap,sum_path]
  simp only [overlap,Kernel.law_step,mul_assoc]

theorem shift_symbol (P Q : Kernel Y n) {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -(x*(a-min a b)) ≤ overlap P Q (x*a) (y*b) - overlap P Q (x*a) (y*a) ∧
    overlap P Q (x*a) (y*b) - overlap P Q (x*a) (y*a) ≤ x*(b-min a b) := by
  let F (w : Path Y n) := min (x*a*P.law.p w) (y*b*Q.law.p w)
    - min (x*a*P.law.p w) (y*a*Q.law.p w)
  have e (w) : -(x*(a-min a b)*P.law.p w) ≤ F w ∧ F w ≤ x*(b-min a b)*P.law.p w := by
    unfold F
    rw [mul_right_comm x a,mul_right_comm y b,mul_right_comm y a,
      mul_right_comm x (a-min a b),mul_right_comm x (b-min a b)]
    exact one_step (mul_nonneg hx (P.law.nn _)) (mul_nonneg hy (Q.law.nn _)) ha hb
  have l := sum_le_sum (s:=univ) (fun w _ => (e w).1)
  have u := sum_le_sum (s:=univ) (fun w _ => (e w).2)
  rw [sum_neg_distrib,← mul_sum,P.law.sum,mul_one] at l
  rw [← mul_sum,P.law.sum,mul_one] at u
  simp only [overlap,← sum_sub_distrib]
  exact ⟨l,u⟩

theorem shift_action (P Q : Y → Kernel Y n) (p q : Prob Y)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(∑ j, overlap (P j) (Q j) (x*p.p j) (y*q.p j)) -
      (∑ j, overlap (P j) (Q j) (x*p.p j) (y*p.p j))| ≤ x*p.tv q := by
  have e (j : Y) := shift_symbol (P j) (Q j) hx hy (p.nn j) (q.nn j)
  have l := sum_le_sum (s:=univ) (fun j _ => (e j).1)
  have u := sum_le_sum (s:=univ) (fun j _ => (e j).2)
  rw [sum_neg_distrib,← mul_sum,sum_sub_distrib,p.sum] at l
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,q.sum,← sum_sub_distrib] at u
  rw [abs_le,← sum_sub_distrib]
  exact ⟨l,u⟩

end
end Credit.OneBit

namespace Credit.OneBit
noncomputable section
open Finset Real Hidden
variable {Y : Type} [Fintype Y] {n : ℕ}

def actionLoss : {n : ℕ} → Mask Y n → Kernel Y n → Kernel Y n → ℝ
  | 0,_,_,_ => 0
  | _+1,b,P,T =>
      (if hidden b then P.row.tv T.row else 0) +
        P.row.mean (fun j => actionLoss (rest b j) (P.next j) (T.next j))

theorem weighted_overlap {b : Mask Y n} {P Q T : Kernel Y n}
    (h : Common b P Q) (l : Match b Q T) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |overlap P T x y - overlap P Q x y| ≤ x * actionLoss b P T := by
  induction n generalizing x y with
  | zero =>
    have e : Q = T := Subsingleton.elim (α:=Unit) _ _
    simp [e,actionLoss]
  | succ n ih =>
    let R := ∑ j, overlap (P.next j) (Q.next j) (x*P.row.p j) (y*T.row.p j)
    rw [overlap_step,overlap_step,actionLoss,mul_add,add_comm (x*_) (x*_)]
    refine (abs_sub_le _ R _).trans (add_le_add ?_ ?_)
    · unfold R
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [Prob.mean,cost,mul_sum]
      apply sum_le_sum
      intro j _
      rw [← mul_assoc]
      exact ih (h.2 j) (l.2 j) (mul_nonneg hx (P.row.nn j)) (mul_nonneg hy (T.row.nn j))
    · unfold R
      cases e : hidden b with
      | false => simp [l.1 e]
      | true =>
        rw [ite_eq_left rfl,← h.1 e]
        exact shift_action _ _ _ _ hx hy

theorem trajectory {b : Mask Y n} {P Q T : Kernel Y n}
    (h : Common b P Q) (l : Match b Q T) :
    |P.law.tv Q.law - P.law.tv T.law| ≤ actionLoss b P T := by
  have t := weighted_overlap h l (x:=1) (y:=1) zero_le_one zero_le_one
  simp only [overlap,one_mul] at t
  unfold Prob.tv
  rw [sub_sub_sub_cancel_left]
  exact t

theorem excess_overlap {b : Mask Y n} {P Q T : Kernel Y n}
    (h : Common b P Q) (l : Match b Q T) :
    (∑ w, min (P.law.p w) (T.law.p w)) ≤
      (∑ w, min (P.law.p w) (Q.law.p w)) + actionLoss b P T := by
  have t := weighted_overlap h l (x:=1) (y:=1) zero_le_one zero_le_one
  simp only [overlap,one_mul] at t
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) t)

theorem fitted_policy (b : Mask Y n) (P T : Kernel Y n) :
    |P.law.tv (masked b P T).law - P.law.tv T.law| ≤ actionLoss b P T :=
  trajectory (masked_common b P T) (masked_match b P T)

end
end Credit.OneBit

namespace Credit.OneBit
noncomputable section
open Finset Real Hidden
variable {Y : Type} [Fintype Y] {n : ℕ}

def rowRisk (p q : Prob Y) := ∑ a, (p.p a-q.p a)^2

def risk : {n : ℕ} → Kernel Y n → Kernel Y n → Kernel Y n → ℝ
  | 0,_,_,_ => 0
  | _+1,P,Q,T => rowRisk Q.row T.row +
      P.row.mean (fun j => risk (P.next j) (Q.next j) (T.next j))

theorem row_nonneg (p q : Prob Y) : 0 ≤ rowRisk p q :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem risk_nonneg (P Q T : Kernel Y n) : 0 ≤ risk P Q T := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (row_nonneg _ _) (Prob.mean_nn _ fun j => ih _ _ _)

theorem row_tv_sq (p q : Prob Y) :
    (2*p.tv q)^2 ≤ Fintype.card Y * rowRisk p q := by
  have t := weighted_cs (fun _ : Y => 1) (fun a => p.p a-q.p a) (fun _ => zero_le_one)
  simpa only [one_mul,Prob.tv_abs,sum_const,card_univ,nsmul_eq_mul,mul_one,rowRisk] using t

theorem row_tangent (p q : Prob Y) (ε : ℝ) :
    8*ε*p.tv q ≤ Fintype.card Y*rowRisk p q+4*ε^2 := by
  linarith only [row_tv_sq p q,sq_nonneg (2*p.tv q-2*ε)]

theorem action_tangent {b : Mask Y n} {P Q T : Kernel Y n}
    (h : Common b P Q) (ε : ℝ) :
    8*ε*actionLoss b P T ≤ Fintype.card Y * risk P Q T + 4*n*ε^2 := by
  induction n with
  | zero => simp [actionLoss,risk]
  | succ n ih =>
    have t : 8*ε*(if hidden b then P.row.tv T.row else 0) ≤
        Fintype.card Y * rowRisk Q.row T.row + 4*ε^2 := by
      cases a : hidden b with
      | true =>
        rw [ite_eq_left rfl,h.1 a]
        exact row_tangent _ _ _
      | false =>
        simp only [Bool.false_eq_true,ite_false,mul_zero]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (row_nonneg _ _))
          (mul_nonneg (by norm_num) (sq_nonneg _))
    have u := P.row.mono (fun j => ih (T:=T.next j) (h.2 j))
    rw [Prob.mean_mul,Prob.mean_add,Prob.mean_mul,Prob.const] at u
    rw [actionLoss,risk,Nat.cast_succ]
    linarith only [t,u]

theorem policy_tangent {b : Mask Y n} {P Q T : Kernel Y n}
    (h : Common b P Q) (l : Match b Q T) {ε : ℝ} (e : 0 ≤ ε) :
    8*ε*|P.law.tv Q.law - P.law.tv T.law| ≤
      Fintype.card Y* risk P Q T + 4*n*ε^2 :=
  (mul_le_mul_of_nonneg_left (trajectory h l)
    (mul_nonneg (by norm_num) e)).trans (action_tangent h _)

theorem square_close {X D : ℝ} (a : 0 ≤ X) (p : 0 < n)
    (h : ∀ ε : ℝ, 0 ≤ ε → 8*ε*X ≤ D+4*n*ε^2) :
    4*X^2 ≤ n*D := by
  have k : (0:ℝ) < n := by exact_mod_cast p
  have v := h (X/n) (div_nonneg a k.le)
  field_simp at v
  linarith only [v]

theorem policy_error {b : Mask Y n} {P Q T : Kernel Y n}
    (h : Common b P Q) (l : Match b Q T) :
    4*|P.law.tv Q.law - P.law.tv T.law|^2 ≤
      n*(Fintype.card Y * risk P Q T) := by
  cases n with
  | zero =>
    have e : Q = T := Subsingleton.elim (α:=Unit) _ _
    simp [e]
  | succ n =>
    exact square_close (abs_nonneg _) (Nat.succ_pos _)
      (fun _ e => policy_tangent h l e)

end
end Credit.OneBit

#print axioms Credit.OneBit.order_sums
#print axioms Credit.OneBit.Marginals.at_symbol
#print axioms Credit.OneBit.Marginals.identity
#print axioms Credit.OneBit.discrepancy_nonneg
#print axioms Credit.OneBit.Marginals.upper
#print axioms Credit.OneBit.Marginals.row_error
#print axioms Credit.OneBit.Marginals.identify
#print axioms Credit.OneBit.Marginals.equal_iff
#print axioms Credit.OneBit.weighted_cs
#print axioms Credit.OneBit.variation_sq
#print axioms Credit.OneBit.Marginals.variation_le
#print axioms Credit.OneBit.variation_tv
#print axioms Credit.OneBit.match_mean
#print axioms Credit.OneBit.score_identity
#print axioms Credit.OneBit.score_bounds
#print axioms Credit.OneBit.one_step
#print axioms Credit.OneBit.overlap_step
#print axioms Credit.OneBit.shift_symbol
#print axioms Credit.OneBit.shift_action
#print axioms Credit.OneBit.weighted_overlap
#print axioms Credit.OneBit.trajectory
#print axioms Credit.OneBit.excess_overlap
#print axioms Credit.OneBit.fitted_policy
#print axioms Credit.OneBit.row_nonneg
#print axioms Credit.OneBit.risk_nonneg
#print axioms Credit.OneBit.row_tv_sq
#print axioms Credit.OneBit.row_tangent
#print axioms Credit.OneBit.action_tangent
#print axioms Credit.OneBit.policy_tangent
#print axioms Credit.OneBit.square_close
#print axioms Credit.OneBit.policy_error
