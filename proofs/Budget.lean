import Sweep

namespace Credit.Budget
noncomputable section
open Finset Credit.Sweep

def slice (v : ℕ → ℝ) (a b i : ℕ) : ℝ :=
  if a ≤ i ∧ i < b then v i - v (i+1) else 0

theorem remove_prefix (v : ℕ → ℝ) (a b i : ℕ) :
    slice v a b i = debit v (max a b) i - debit v a i := by
  unfold slice debit
  by_cases h : i < a
  · rw [ite_eq_right (fun e => Nat.not_le_of_lt h e.1), ite_eq_left (h.trans_le (le_max_left _ _)),
         ite_eq_left h, sub_self]
  · have e : a ≤ i := le_of_not_gt h
    simp [e,h,lt_max_iff]

theorem sum_slice (v : ℕ → ℝ) {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (∑ i ∈ range n, slice v a b i) = v a - v (max a b) := by
  simp_rw [remove_prefix]
  rw [sum_sub_distrib,telescopes _ (max_le ha hb),telescopes _ ha]
  ring

def bracket (t : ℕ → ℝ) (x : ℝ) (a : ℕ) : Prop :=
  t (a-1) < x ∧ x ≤ t a

theorem grid_order {t : ℕ → ℝ} (ht : Monotone t) {g : ℝ} {a : ℕ}
    (ha : bracket t g a) (i : ℕ) : g ≤ t i ↔ a ≤ i := by
  constructor
  · intro h
    by_contra hl
    have hi : i ≤ a - 1 := by omega
    exact (not_le_of_gt ha.1) (h.trans (ht hi))
  · exact fun h => ha.2.trans (ht h)

def step (t : ℕ → ℝ) (g d : ℝ) (i : ℕ) : ℝ :=
  if g ≤ t i ∧ t i < d then clip g (t i) - clip g (t (i+1)) else 0

theorem active_slice {t : ℕ → ℝ} (ht : Monotone t) {g d : ℝ} {a b : ℕ}
    (ha : bracket t g a) (hb : bracket t d b) (i : ℕ) :
    step t g d i = slice (fun j => clip g (t j)) a b i := by
  have e : t i < d ↔ i < b := by
    rw [← not_le,grid_order ht hb,not_le]
  simp only [step,slice,grid_order ht ha i,e]

theorem rounded {t : ℕ → ℝ} (ht : Monotone t) {g d : ℝ} {a b n : ℕ}
    (ha : bracket t g a) (hb : bracket t d b) (han : a ≤ n) (hbn : b ≤ n)
    (hg : 0 < g) (hn : 0 < (n : ℝ)) (f : ℝ) :
    f*(g/t a) - (∑ i ∈ range n, (n : ℝ)*f*step t g d i)/(n : ℝ)
       = f*clip g (t (max a b)) := by
  have eq : clip g (t a) = g / t a :=
    min_eq_right ((div_le_one (hg.trans_le ha.2)).mpr ha.2)
  simp_rw [active_slice ht ha hb]
  rw [← mul_sum,sum_slice _ han hbn,eq]
  field_simp
  ring

theorem path_price {t : ℕ → ℝ} (ht : Monotone t) {g d f : ℝ} {a b n : ℕ}
    (ha : bracket t g a) (hb : bracket t d b) (han : a ≤ n) (hbn : b ≤ n)
    (hg : 0 < g) (hd : 0 < d) (hn : 0 < (n : ℝ)) (hf : 0 ≤ f) :
    d * (f*(g/t a) - (∑ i ∈ range n, (n : ℝ)*f*step t g d i)/(n : ℝ)) ≤ g*f := by
  rw [rounded ht ha hb han hbn hg hn f]
  exact Credit.Sweep.price (hb.2.trans (ht (le_max_right a b))) hd hg.le hf

theorem step_bounds {t : ℕ → ℝ} (ht : Monotone t) {g d c δ : ℝ} (i : ℕ)
    (hc : 0 < c) (hcg : c ≤ g) (hδ : 0 ≤ δ) (h : t (i+1)-t i ≤ δ) :
    0 ≤ step t g d i ∧ step t g d i ≤ δ / c := by
  unfold step
  split
  · rename_i e
    have hp := hc.trans_le (hcg.trans e.1)
    have hle := ht (Nat.le_succ i)
    have hp' := hp.trans_le hle
    have s := drop hp hle (hc.le.trans hcg)
    refine ⟨s.1,s.2.trans ?_⟩
    calc
     _ = (t (i+1)-t i)/t (i+1) := by field_simp
     _ ≤ δ / t (i+1) := div_le_div_of_nonneg_right h hp'.le
     _ ≤ δ / c := div_le_div_of_nonneg_left hδ hc (hcg.trans (e.1.trans hle))
  · exact ⟨le_rfl,div_nonneg hδ hc.le⟩

theorem exact_pilot (t : ℕ → ℝ) (d : ℝ) (i : ℕ) : step t d d i = 0 := by
  exact ite_eq_right (fun e => (not_le_of_gt e.2) e.1)

section Reader
variable {Key Response Ω : Type} [Fintype Ω]
open scoped Classical

def answers (ask : List Response → Key) (oracle : Key → Response) :
    ℕ → List Response
  | 0 => []
  | j+1 =>
      let past := answers ask oracle j
      oracle (ask past) :: past

def neq {V : Type} (u v : V) : ℝ := if u = v then 0 else 1

theorem bad_step (ask : List Response → Key) (ref alt : Key → Response) (j : ℕ) :
    neq (answers ask ref (j+1)) (answers ask alt (j+1)) ≤
      neq (answers ask ref j) (answers ask alt j) +
        neq (ref (ask (answers ask ref j))) (alt (ask (answers ask ref j))) := by
  by_cases e : answers ask ref j = answers ask alt j
  · simp [answers,neq,e]
  · have hs : ∀ a b : Response, 0 ≤ neq a b := by
      intro a b
      unfold neq
      split <;> norm_num
    have ht : ∀ a b : List Response, neq a b ≤ 1 := by
      intro a b
      unfold neq
      split <;> norm_num
    refine le_trans (ht _ _) ?_
    have he : neq (answers ask ref j) (answers ask alt j) = 1 :=
      ite_eq_right e
    rw [he]
    exact le_add_of_nonneg_right (hs _ _)

theorem adaptive (P : Prob Ω) (ask : List Response → Key) (ref : Key → Response)
    (alt : Ω → Key → Response) (r : ℝ)
    (h : ∀ a, P.mean (fun x => neq (ref a) (alt x a)) ≤ r) (k : ℕ) :
    P.mean (fun x => neq (answers ask ref k) (answers ask (alt x) k)) ≤ (k : ℝ)*r := by
  induction k with
  | zero => simp [answers,neq,Prob.const]
  | succ k ih =>
    have a := P.mono (fun x => bad_step ask ref (alt x) k)
    rw [P.mean_add] at a
    refine le_trans a ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (h _)

theorem transfer (P : Prob Ω) (ask : List Response → Key) (ref : Key → Response)
    (alt : Ω → Key → Response) (r : ℝ)
    (h : ∀ a, P.mean (fun x => neq (ref a) (alt x a)) ≤ r) (k : ℕ)
    (f : List Response → ℝ) (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) :
    f (answers ask ref k) ≤
      P.mean (fun x => f (answers ask (alt x) k)) + (k : ℝ)*r := by
  have point (l m : List Response) : f l ≤ f m + neq l m := by
    by_cases e : l=m
    · simp [neq,e]
    · rw [neq,ite_eq_right e]
      linarith [(hf l).2,(hf m).1]
  have a := P.mono (fun x => point (answers ask ref k) (answers ask (alt x) k))
  rw [P.const,P.mean_add] at a
  exact le_trans a (add_le_add le_rfl (adaptive P ask ref alt r h k))

end Reader

theorem mix_posterior (r u v z : ℝ) (h : (u+v)/2=z) :
    (r/2)*(u+v)=r*z ∧ (1-r)*z + r/2*(u+v)=z := by
  rw [← h]
  constructor <;> ring

theorem mix_gap (r w cost : ℝ) :
    (1-r)*w + r*(w-cost)=w-r*cost := by ring

theorem rare_choice (k : ℕ) (hk : 0 < (k : ℝ)) :
    (k : ℝ)*(1/(4*(k : ℝ)))=1/4 := by field_simp

theorem risk_bound (α β : ℝ) (ha : α ≤ 1/4) (hb : β ≤ 1/4) :
    α+1/4 < 1-β := by linarith

section FiniteTest
variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]

def joint (P : I → Prob Y) : Prob (I → Y) where
  p := fun y => ∏ i, (P i).p (y i)
  nn := fun _ => prod_nonneg fun i _ => (P i).nn _
  sum := by
    change (∑ y : I → Y, ∏ i, (P i).p (y i)) = 1
    rw [← Fintype.prod_sum (κ := fun _ : I => Y) (fun i a => (P i).p a)]
    simp [Prob.sum]

theorem factorization (P : I → Prob Y) (f : I → Y → ℝ) :
    (joint P).mean (fun y => ∏ i, f i (y i)) = ∏ i, (P i).mean (f i) := by
  simp only [Prob.mean,cost,joint, ← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : I => Y) (fun i a => (P i).p a * f i a)).symm

omit [DecidableEq I] in
theorem product_of_means (u : I → ℝ) (hu : ∀ i, 0 < u i)
    (h : ∑ i, (u i-1) ≤ 0) : (∏ i, u i) ≤ 1 := by
  apply (Real.log_le_log_iff (prod_pos (fun i _ => hu i)) one_pos).mp
  rw [Real.log_prod (fun i _ => (hu i).ne'),Real.log_one]
  exact le_trans (sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hu i)) h

theorem mean_pos {Ω : Type} [Fintype Ω] (P : Prob Ω) (f : Ω → ℝ)
    (hf : ∀ y, 0 < f y) : 0 < P.mean f := by
  obtain ⟨x,hx⟩ : ∃ x, 0 < P.p x := by
    by_contra! h
    have e := sum_nonpos (s := univ) (fun i _ => h i)
    rw [P.sum] at e
    exact one_pos.not_ge e
  exact lt_of_lt_of_le (mul_pos hx (hf x)) (single_le_sum
    (f := fun i => P.p i * f i) (fun i _ => mul_nonneg (P.nn i) (hf i).le) (mem_univ x))

theorem product_test (P : I → Prob Y) (f : I → Y → ℝ)
    (hf : ∀ i y, 0 < f i y) (h : ∑ i, ((P i).mean (f i) - 1) ≤ 0)
    (α : ℝ) (hα : 0 < α) :
    (joint P).mean (fun y => if 1 ≤ α * (∏ i, f i (y i)) then 1 else 0) ≤ α := by
  have a : ∀ y : I → Y, (if 1 ≤ α * (∏ i, f i (y i)) then (1:ℝ) else 0)
        ≤ α * (∏ i, f i (y i)) := by
    intro y
    split
    · assumption
    · exact (mul_pos hα (prod_pos (fun i _ => hf i (y i)))).le
  refine le_trans ((joint P).mono a) ?_
  rw [Prob.mean_mul,factorization]
  exact mul_le_of_le_one_right hα.le
    (product_of_means _ (fun i => mean_pos (P i) (f i) (hf i)) h)

theorem centered (P : Prob Y) (s : Y → ℝ) (d t : ℝ)
    (h : 0 < 1 + d*t) :
    P.mean (fun y => (1+d*s y)/(1+d*t)) - 1 = (d/(1+d*t))*(P.mean s-t) := by
  have eq : ∀ y, (1+d*s y)/(1+d*t) = 1 + d/(1+d*t)*(s y-t) := by
    intro y
    field_simp
    ring
  simp_rw [eq]
  rw [P.mean_add,P.const,P.mean_mul,P.mean_sub,P.const]
  ring

theorem signed_test (P : I → Prob Y) (s : I → Y → ℝ) (d t α : ℝ)
    (h : 0 < 1 + d*t) (hs : ∀ i y, 0 < 1 + d*s i y) (hα : 0 < α)
    (null : d * ∑ i, ((P i).mean (s i)-t) ≤ 0) :
    (joint P).mean (fun y =>
        if 1 ≤ α * (∏ i, ((1+d*s i (y i))/(1+d*t))) then 1 else 0) ≤ α := by
  apply product_test P (fun i a => (1+d*s i a)/(1+d*t))
    (fun i y => div_pos (hs i y) h) _ α hα
  simp_rw [centered _ _ d t h]
  rw [← mul_sum,div_mul_eq_mul_div]
  exact div_nonpos_of_nonpos_of_nonneg null h.le
end FiniteTest

section Multiplicative
variable {Key Y : Type} [Fintype Key] [DecidableEq Key] [Fintype Y] [DecidableEq Y]

def path (ask : List Y → Key) (ref : Key → Y) : ℕ → Finset Key
  | 0 => ∅
  | j+1 => insert (ask (answers ask ref j)) (path ask ref j)

omit [Fintype Key] [Fintype Y] [DecidableEq Y] in
theorem path_size (ask : List Y → Key) (ref : Key → Y) (n : ℕ) :
    (path ask ref n).card ≤ n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ih)

omit [Fintype Key] [Fintype Y] [DecidableEq Y] in
theorem same_responses (ask : List Y → Key) (ref alt : Key → Y) (n : ℕ)
    (h : ∀ i ∈ path ask ref n, alt i = ref i) :
    answers ask alt n = answers ask ref n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path] at h
    have hs := ih (fun i hi => h _ (mem_insert_of_mem hi))
    rw [answers,answers,hs]
    simp only [h _ (mem_insert_self _ _)]

def check (q : Finset Key) (ref : Key → Y) (i : Key) (v : Y) : ℝ :=
  if i ∈ q then (if v = ref i then 1 else 0) else 1

omit [Fintype Key] [Fintype Y] in
theorem check_range (q : Finset Key) (ref : Key → Y) (i : Key) (v : Y) :
    0 ≤ check q ref i v ∧ check q ref i v ≤ 1 := by
  unfold check
  split_ifs <;> norm_num

omit [Fintype Key] in
theorem check_mean (q : Finset Key) (ref : Key → Y) (P : Key → Prob Y) (i : Key) :
    (P i).mean (check q ref i) = if i ∈ q then (P i).p (ref i) else 1 := by
  by_cases e : i ∈ q
  · simp [check,Prob.mean,cost,e]
  · simp [check,Prob.mean,cost,e,Prob.sum]

theorem probability_match (q : Finset Key) (ref : Key → Y) (P : Key → Prob Y)
    (p : ℝ) (hp : 0 ≤ p) (h : ∀ i, p ≤ (P i).p (ref i)) :
    p^q.card ≤ (joint P).mean (fun x => ∏ i, check q ref i (x i)) := by
  rw [factorization]
  simp_rw [check_mean]
  rw [← Finset.prod_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hp) (fun i _ => h i)

theorem retain (ask : List Y → Key) (ref : Key → Y) (P : Key → Prob Y)
    (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (h : ∀ i, p ≤ (P i).p (ref i))
    (f : List Y → ℝ) (hf : ∀ l, 0 ≤ f l) :
    p^n * f (answers ask ref n) ≤
      (joint P).mean (fun alt => f (answers ask alt n)) := by
  let q := path ask ref n
  have card : q.card ≤ n := path_size ask ref n
  have cover : p^n ≤ (joint P).mean (fun x => ∏ i, check q ref i (x i)) :=
    le_trans (pow_le_pow_of_le_one hp h1 card) (probability_match q ref P p hp h)
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left cover (hf _)) ?_
  rw [← Prob.mean_mul]
  apply Prob.mono
  intro x
  by_cases same : ∀ i ∈ q, x i = ref i
  · have eq : ∀ i, check q ref i (x i) = 1 := by
      intro i
      by_cases inq : i ∈ q
      · simp [check,inq,same i inq]
      · simp [check,inq]
    simp [eq,same_responses ask ref x n same]
  · push Not at same
    obtain ⟨i,hi,ne⟩ := same
    have zero : check q ref i (x i) = 0 := by simp [check,hi,ne]
    rw [prod_eq_zero (mem_univ i) zero,mul_zero]
    exact hf _

end Multiplicative

end
end Credit.Budget

#print axioms Credit.Budget.remove_prefix
#print axioms Credit.Budget.sum_slice
#print axioms Credit.Budget.grid_order
#print axioms Credit.Budget.active_slice
#print axioms Credit.Budget.rounded
#print axioms Credit.Budget.path_price
#print axioms Credit.Budget.step_bounds
#print axioms Credit.Budget.exact_pilot
#print axioms Credit.Budget.bad_step
#print axioms Credit.Budget.adaptive
#print axioms Credit.Budget.transfer
#print axioms Credit.Budget.mix_posterior
#print axioms Credit.Budget.mix_gap
#print axioms Credit.Budget.rare_choice
#print axioms Credit.Budget.risk_bound
#print axioms Credit.Budget.factorization
#print axioms Credit.Budget.product_of_means
#print axioms Credit.Budget.mean_pos
#print axioms Credit.Budget.product_test
#print axioms Credit.Budget.centered
#print axioms Credit.Budget.signed_test
#print axioms Credit.Budget.path_size
#print axioms Credit.Budget.same_responses
#print axioms Credit.Budget.check_range
#print axioms Credit.Budget.check_mean
#print axioms Credit.Budget.probability_match
#print axioms Credit.Budget.retain
