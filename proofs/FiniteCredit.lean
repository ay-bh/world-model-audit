import Mathlib.Topology.Sion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Credit
noncomputable section
open Finset Real

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

def mass (u : Ω → ℝ) := ∑ i, u i

def cost (u f : Ω → ℝ) := ∑ i, u i * f i

theorem linear_mass (u v : Ω → ℝ) (a b : ℝ) :
    mass (a • u + b • v) = a*mass u + b*mass v := by
  simp only [mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,mul_sum]

theorem linear_left (u v f : Ω → ℝ) (a b : ℝ) :
    cost (a • u + b • v) f = a*cost u f + b*cost v f := by
  simp only [cost,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem linear_right (u f g : Ω → ℝ) (a b : ℝ) :
    cost u (a • f + b • g) = a*cost u f + b*cost u g := by
  simp only [cost,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
  exact congrArg₂ (·+·) (sum_congr rfl (fun _ _ => mul_left_comm _ _ _))
    (sum_congr rfl (fun _ _ => mul_left_comm _ _ _))

theorem mass_mono {u v : Ω → ℝ} (h : ∀ i, u i ≤ v i) : mass u ≤ mass v :=
  sum_le_sum (fun i _ => h i)

structure Prob (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nn : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

namespace Prob

def mean (P : Prob Ω) (f : Ω → ℝ) := cost P.p f

theorem mono (P : Prob Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    P.mean f ≤ P.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nn x)

theorem mean_nn (P : Prob Ω) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.mean f :=
  sum_nonneg fun x _ => mul_nonneg (P.nn x) (h x)

theorem const (P : Prob Ω) (a : ℝ) : P.mean (fun _ => a) = a := by
  rw [mean,cost,← sum_mul,P.sum,one_mul]

theorem mean_mul (P : Prob Ω) (a : ℝ) (f : Ω → ℝ) :
    P.mean (fun x => a*f x) = a*P.mean f := by
  simp only [mean,cost,mul_sum]
  exact sum_congr rfl (fun x _ => mul_left_comm _ _ _)

theorem mean_add (P : Prob Ω) (f g : Ω → ℝ) :
    P.mean (fun x => f x + g x) = P.mean f + P.mean g := by
  simp only [mean,cost,mul_add,sum_add_distrib]

theorem mean_sub (P : Prob Ω) (f g : Ω → ℝ) :
    P.mean (fun x => f x - g x) = P.mean f - P.mean g := by
  simp only [mean,cost,mul_sub,sum_sub_distrib]

theorem mean_sum (P : Prob Ω) (f : Ω → Γ → ℝ) :
    P.mean (fun x => ∑ i, f x i) = ∑ i, P.mean (fun x => f x i) := by
  simp only [mean,cost,mul_sum]
  rw [sum_comm]

theorem le_one (P : Prob Ω) (i : Ω) : P.p i ≤ 1 :=
  (single_le_sum (fun j _ => P.nn j) (mem_univ i)).trans_eq P.sum

def point (i : Ω) : Prob Ω := by
  classical
  exact ⟨fun j => if i=j then 1 else 0,fun _ => by split <;> norm_num,by simp⟩

theorem mean_point (i : Ω) (f : Ω → ℝ) : (point i).mean f = f i := by
  classical
  simp [point,mean,cost]

def pair (P : Prob Ω) (Q : Ω → Prob Γ) : Prob (Ω × Γ) where
  p x := P.p x.1 * (Q x.1).p x.2
  nn x := mul_nonneg (P.nn _) ((Q _).nn _)
  sum := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,Prob.sum,mul_one]

theorem mean_pair (P : Prob Ω) (Q : Ω → Prob Γ) (f : Ω × Γ → ℝ) :
    (P.pair Q).mean f = P.mean (fun i => (Q i).mean (fun j => f (i,j))) := by
  rw [mean,cost,Fintype.sum_prod_type]
  simp only [pair,mean,cost,mul_assoc,← mul_sum]

def tv (P Q : Prob Ω) := 1 - ∑ i, min (P.p i) (Q.p i)

theorem tv_abs (P Q : Prob Ω) : ∑ x, |P.p x - Q.p x| = 2 * P.tv Q := by
  have one : ∀ x, |P.p x - Q.p x| = P.p x + Q.p x - 2 * min (P.p x) (Q.p x) := by
    intro x
    rcases le_total (P.p x) (Q.p x) with e|e
    · rw [min_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)]; ring
    · rw [min_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)]; ring
  rw [sum_congr rfl (fun x _ => one x),sum_sub_distrib,sum_add_distrib,P.sum,Q.sum,← mul_sum]
  unfold tv
  ring

theorem tv_nn (P Q : Prob Ω) : 0 ≤ P.tv Q := by
  have h := sum_nonneg (s := univ) (fun x _ => abs_nonneg (P.p x-Q.p x))
  rw [P.tv_abs Q] at h
  linarith

theorem tv_one (P Q : Prob Ω) : P.tv Q ≤ 1 :=
  sub_le_self _ (sum_nonneg fun i _ => le_min (P.nn i) (Q.nn i))

theorem test_le (P Q : Prob Ω) {f : Ω → ℝ} (hf : f ∈ Set.Icc 0 1) :
    P.mean f - Q.mean f ≤ P.tv Q := by
  have h (i : Ω) : P.p i * f i - Q.p i * f i ≤ P.p i - min (P.p i) (Q.p i) := by
    have a : 0 ≤ f i := hf.1 i
    have b : f i ≤ 1 := hf.2 i
    rcases le_total (P.p i) (Q.p i) with e|e
    · rw [min_eq_left e]; nlinarith
    · rw [min_eq_right e]; nlinarith
  have s := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_sub_distrib,sum_sub_distrib,P.sum] at s
  exact s

theorem best_test (P Q : Prob Ω) :
    ∃ f : Ω → ℝ, f ∈ Set.Icc 0 1 ∧ P.mean f - Q.mean f = P.tv Q ∧
      ∀ i, f i = 0 ∨ f i = 1 := by
  let f := fun i => if Q.p i ≤ P.p i then (1:ℝ) else 0
  have h (i : Ω) : P.p i * f i - Q.p i * f i = P.p i - min (P.p i) (Q.p i) := by
    unfold f
    split
    · next k => rw [min_eq_right k]; ring
    · next k => rw [min_eq_left (le_of_not_ge k)]; ring
  refine ⟨f,⟨fun i => ?_,fun i => ?_⟩,?_,?_⟩
  · change 0 ≤ f i
    unfold f
    split <;> norm_num
  · change f i ≤ 1
    unfold f
    split <;> norm_num
  · have s := sum_congr (s₁ := univ) rfl (fun i _ => h i)
    rw [sum_sub_distrib,sum_sub_distrib,P.sum] at s
    exact s
  · intro i; unfold f; split <;> simp

end Prob
end
end Credit

namespace Credit
noncomputable section
open Finset Real

def Trace (B Y : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => B × Y × Trace B Y n

variable {B Y : Type} [Fintype B] [Fintype Y] {n : ℕ}

instance traceFinite : (n : ℕ) → Fintype (Trace B Y n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := traceFinite n
    inferInstanceAs (Fintype (B × Y × Trace B Y n))

def cell (f : Trace B Y (n+1) → ℝ) (b : B) (y : Y) : Trace B Y n → ℝ :=
  fun z => f (b,y,z)

theorem sum_trace (f : Trace B Y (n+1) → ℝ) :
    ∑ z, f z = ∑ b, ∑ y, ∑ t : Trace B Y n, f (b,y,t) := by
  apply Eq.trans (Fintype.sum_prod_type (fun z : B × Y × Trace B Y n => f z))
  exact sum_congr rfl (fun b _ => Fintype.sum_prod_type (fun x : Y × Trace B Y n => f (b,x)))

theorem sum_end (f : Trace B Y 0 → ℝ) : ∑ z, f z = f () :=
  Fintype.sum_unique (fun u : Unit => f u)

def bag (u : Trace B Y (n+1) → ℝ) (b : B) := ∑ y, mass (cell u b y)

theorem mass_step (u : Trace B Y (n+1) → ℝ) : mass u = ∑ b, bag u b := sum_trace u

theorem cost_step (u f : Trace B Y (n+1) → ℝ) :
    cost u f = ∑ b, ∑ y, cost (cell u b y) (cell f b y) :=
  sum_trace (fun z => u z*f z)

theorem bag_nn {u : Trace B Y (n+1) → ℝ} (h : 0 ≤ u) (b : B) : 0 ≤ bag u b :=
  sum_nonneg fun y _ => sum_nonneg (fun z _ => h (b,y,z))

def Flow (r : B → Prob Y) : {n : ℕ} → (Trace B Y n → ℝ) → Prop
  | 0, _ => True
  | _+1, u => ∀ b y, Flow r (cell u b y) ∧ mass (cell u b y) = bag u b * (r b).p y

theorem flow_linear (r : B → Prob Y) {u v : Trace B Y n → ℝ} (hu : Flow r u) (hv : Flow r v)
    (a b : ℝ) : Flow r (a • u + b • v) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have c (g : B) (y : Y) : cell (a • u + b • v) g y =
        a • cell u g y + b • cell v g y := rfl
    intro g y
    refine ⟨ih (hu g y).1 (hv g y).1,?_⟩
    have eq : bag (a • u+b • v) g = a*bag u g+b*bag v g := by
      simp only [bag,c,linear_mass,sum_add_distrib,← mul_sum]
    rw [c,linear_mass,eq,(hu g y).2,(hv g y).2]
    ring

theorem continuous_mass {X : Type} [Fintype X] : Continuous (mass (Ω := X)) :=
  continuous_finsetSum _ fun i _ => continuous_apply i

omit [Fintype B] [Fintype Y] in
theorem continuous_cell (b : B) (y : Y) :
    Continuous (fun u : Trace B Y (n+1) → ℝ => cell u b y) :=
  continuous_pi fun z => continuous_apply (b,y,z)

theorem continuous_bag (b : B) : Continuous (fun u : Trace B Y (n+1) → ℝ => bag u b) :=
  continuous_finsetSum _ fun y _ => continuous_mass.comp (continuous_cell b y)

theorem closed_flow (r : B → Prob Y) : IsClosed {u : Trace B Y n → ℝ | Flow r u} := by
  induction n with
  | zero => exact isClosed_univ
  | succ n ih =>
    change IsClosed {u : Trace B Y (n+1) → ℝ | ∀ b y,
      Flow r (cell u b y) ∧ mass (cell u b y) = bag u b * (r b).p y}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun y =>
      (ih.preimage (continuous_cell b y)).inter
        (isClosed_eq (continuous_mass.comp (continuous_cell b y))
          ((continuous_bag b).mul continuous_const))

def nulls (r : B → Prob Y) (n : ℕ) : Set (Trace B Y n → ℝ) :=
  Set.Icc 0 1 ∩ {u | mass u = 1} ∩ {u | Flow r u}

theorem convex_nulls (r : B → Prob Y) (n : ℕ) : Convex ℝ (nulls r n) := by
  refine ((convex_Icc _ _).inter ?_).inter ?_
  · intro u hu v hv a b _ _ e
    change mass (a • u + b • v) = 1
    rw [linear_mass,show mass u = 1 from hu,show mass v = 1 from hv,mul_one,mul_one,e]
  · intro u hu v hv a b _ _ _
    exact flow_linear r hu hv a b

theorem compact_nulls (r : B → Prob Y) (n : ℕ) : IsCompact (nulls r n) :=
  (isCompact_Icc.inter_right (isClosed_eq continuous_mass continuous_const)).inter_right
    (closed_flow r)

theorem mem_nulls {r : B → Prob Y} {V : Prob (Trace B Y n)} (h : Flow r V.p) :
    V.p ∈ nulls r n := ⟨⟨⟨V.nn,V.le_one⟩,V.sum⟩,h⟩

def splice (r : B → Prob Y) (p : Prob B) (V : B → Y → Prob (Trace B Y n)) :
    Prob (Trace B Y (n+1)) := p.pair (fun b => (r b).pair (V b))

theorem splice_cell (r : B → Prob Y) (p : Prob B) (V : B → Y → Prob (Trace B Y n))
    (b : B) (y : Y) : cell (splice r p V).p b y = (p.p b * (r b).p y) • (V b y).p := by
  funext z
  exact (mul_assoc _ _ _).symm

theorem splice_mass (r : B → Prob Y) (p : Prob B) (V : B → Y → Prob (Trace B Y n))
    (b : B) (y : Y) : mass (cell (splice r p V).p b y) = p.p b * (r b).p y := by
  rw [splice_cell]
  simp only [mass,Pi.smul_apply,smul_eq_mul,← mul_sum,Prob.sum,mul_one]

theorem splice_flow (r : B → Prob Y) (p : Prob B) {V : B → Y → Prob (Trace B Y n)}
    (h : ∀ b y, Flow r (V b y).p) : Flow r (splice r p V).p := by
  intro b y
  constructor
  · rw [splice_cell]
    simpa only [zero_smul,add_zero] using
      flow_linear r (h b y) (h b y) (p.p b * (r b).p y) 0
  · rw [splice_mass]
    simp only [bag,splice_mass,← mul_sum,Prob.sum,mul_one]

theorem mean_splice (r : B → Prob Y) (p : Prob B) (V : B → Y → Prob (Trace B Y n))
    (f : Trace B Y (n+1) → ℝ) :
    (splice r p V).mean f = p.mean (fun b => (r b).mean (fun y => (V b y).mean (cell f b y))) := by
  change (p.pair (fun b => (r b).pair (V b))).mean (fun x => f x) = _
  rw [Prob.mean_pair]
  simp only [Prob.mean_pair]
  rfl

end
end Credit

namespace Credit
noncomputable section
open Finset Real

def Book (B Y : Type) : ℕ → Type
  | 0 => ℝ
  | n+1 => ℝ × (B → Y → Book B Y n)

namespace Book
variable {B Y : Type} {n : ℕ}

def start : {n : ℕ} → Book B Y n → ℝ
  | 0, s => s
  | _+1, s => Prod.fst s

def next (s : Book B Y (n+1)) : B → Y → Book B Y n := Prod.snd s

def out : {n : ℕ} → Book B Y n → Trace B Y n → ℝ
  | 0, s, _ => s
  | _+1, s, z => (s.next (Prod.fst z) (Prod.fst (Prod.snd z))).out (Prod.snd (Prod.snd z))

theorem out_cell (s : Book B Y (n+1)) (b : B) (y : Y) :
    cell s.out b y = (s.next b y).out := rfl

def clip : {n : ℕ} → Book B Y n → Book B Y n
  | 0, s => show ℝ from min s.start 1
  | _+1, s => (min s.start 1,fun b y => (s.next b y).clip)

theorem clip_start (s : Book B Y n) : s.clip.start = min s.start 1 := by cases n <;> rfl

theorem clip_out (s : Book B Y n) (z : Trace B Y n) : s.clip.out z = min (s.out z) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,y,z⟩ := (show B × Y × Trace B Y n from z)
    exact ih (s.next b y) z

variable [Fintype Y]

def Fair (r : B → Prob Y) : {n : ℕ} → Book B Y n → Prop
  | 0, s => 0 ≤ s.start
  | _+1, s => 0 ≤ s.start ∧ ∀ b, (r b).mean (fun y => (s.next b y).start) ≤ s.start ∧
      ∀ y, Fair r (s.next b y)

def Limited : {n : ℕ} → Book B Y n → Prop
  | 0, s => s.start ≤ 1
  | _+1, s => s.start ≤ 1 ∧ ∀ b y, (s.next b y).Limited

omit [Fintype Y] in
theorem Limited.start {s : Book B Y n} (h : s.Limited) : s.start ≤ 1 := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem Fair.start {r : B → Prob Y} {s : Book B Y n} (h : s.Fair r) : 0 ≤ s.start := by
  cases n with
  | zero => exact h
  | succ => exact h.1

omit [Fintype Y] in
theorem limited_clip (s : Book B Y n) : s.clip.Limited := by
  induction n with
  | zero => exact min_le_right _ _
  | succ n ih => exact ⟨min_le_right _ _,fun _ _ => ih _⟩

theorem Fair.clip {r : B → Prob Y} {s : Book B Y n} (h : s.Fair r) : s.clip.Fair r := by
  induction n with
  | zero => exact le_min h.start zero_le_one
  | succ n ih =>
    refine ⟨le_min h.start zero_le_one,fun b => ⟨?_,fun y => ih ((h.2 b).2 y)⟩⟩
    change (r b).mean (fun y => (s.next b y).clip.start) ≤ min s.start 1
    apply le_min
    · apply le_trans _ (h.2 b).1
      exact (r b).mono (fun y => by rw [clip_start]; exact min_le_left _ _)
    · exact ((r b).mono (fun y => (limited_clip (s.next b y)).start)).trans_eq ((r b).const 1)

theorem out_unit {r : B → Prob Y} {s : Book B Y n} (h : s.Fair r) (hl : s.Limited) :
    s.out ∈ Set.Icc 0 1 := by
  have bounds : ∀ z, 0 ≤ s.out z ∧ s.out z ≤ 1 := by
    intro z
    induction n with
    | zero => exact ⟨h.start,hl.start⟩
    | succ n ih =>
      obtain ⟨b,y,z⟩ := (show B × Y × Trace B Y n from z)
      exact ih ((h.2 b).2 y) (hl.2 b y) z
  exact ⟨fun z => (bounds z).1,fun z => (bounds z).2⟩

variable [Fintype B]

theorem safe {r : B → Prob Y} {s : Book B Y n} (h : s.Fair r)
    {u : Trace B Y n → ℝ} (hu : 0 ≤ u) (flow : Flow r u) :
    cost u s.out ≤ mass u * s.start := by
  induction n with
  | zero =>
    rw [cost,mass,sum_end,sum_end]
    exact le_rfl
  | succ n ih =>
    rw [cost_step,mass_step,sum_mul]
    apply sum_le_sum
    intro b _
    have step (y : Y) : cost (cell u b y) (cell s.out b y) ≤
        bag u b * ((r b).p y * (s.next b y).start) := by
      have nn : 0 ≤ cell u b y := fun z => hu (b,y,z)
      rw [out_cell,← mul_assoc,← (flow b y).2]
      exact ih ((h.2 b).2 y) nn (flow b y).1
    apply (sum_le_sum (fun y _ => step y)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2 b).1 (bag_nn hu b)

theorem mean_safe {r : B → Prob Y} {s : Book B Y n} (h : s.Fair r)
    {V : Prob (Trace B Y n)} (flow : Flow r V.p) : V.mean s.out ≤ s.start := by
  have h' := safe h V.nn flow
  rw [mass,V.sum,one_mul] at h'
  exact h'

def gain (s : Book B Y n) (U : Prob (Trace B Y n)) := U.mean s.out - s.start

theorem gain_le {r : B → Prob Y} {s : Book B Y n} (h : s.Fair r) (hl : s.Limited)
    (U V : Prob (Trace B Y n)) (flow : Flow r V.p) : s.gain U ≤ U.tv V :=
  (sub_le_sub_left (mean_safe h flow) _).trans (U.test_le V (out_unit h hl))

end Book
end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {B Y : Type} [Fintype B] [Nonempty B] [Fintype Y] {n : ℕ}

def price (r : B → Prob Y) : {n : ℕ} → (Trace B Y n → ℝ) → ℝ
  | 0, f => f ()
  | _+1, f => univ.sup' univ_nonempty fun b =>
      (r b).mean (fun y => price r (cell f b y))

theorem price_bag (r : B → Prob Y) (f : Trace B Y (n+1) → ℝ) (b : B) :
    (r b).mean (fun y => price r (cell f b y)) ≤ price r f :=
  le_sup' (fun b => (r b).mean (fun y => price r (cell f b y))) (mem_univ b)

theorem price_attained (r : B → Prob Y) (f : Trace B Y (n+1) → ℝ) :
    ∃ b : B, price r f = (r b).mean (fun y => price r (cell f b y)) := by
  obtain ⟨b,_,eq⟩ := exists_mem_eq_sup' univ_nonempty
    (fun b => (r b).mean (fun y => price r (cell f b y)))
  exact ⟨b,eq⟩

omit [Fintype B] [Nonempty B] [Fintype Y] in
theorem cell_unit {f : Trace B Y (n+1) → ℝ} (h : f ∈ Set.Icc 0 1) (b : B) (y : Y) :
    cell f b y ∈ Set.Icc 0 1 :=
  ⟨fun t => h.1 (b,y,t),fun t => h.2 (b,y,t)⟩

theorem price_range (r : B → Prob Y) {f : Trace B Y n → ℝ} (h : f ∈ Set.Icc 0 1) :
    0 ≤ price r f ∧ price r f ≤ 1 := by
  induction n with
  | zero => exact ⟨h.1 (),h.2 ()⟩
  | succ n ih =>
    obtain ⟨b,eq⟩ := price_attained r f
    rw [eq]
    exact ⟨(r b).mean_nn (fun y => (ih (cell_unit h b y)).1),
      ((r b).mono (fun y => (ih (cell_unit h b y)).2)).trans_eq ((r b).const 1)⟩

def replicate (r : B → Prob Y) : {n : ℕ} → (Trace B Y n → ℝ) → Book B Y n
  | 0, f => f ()
  | _+1, f => (price r f,fun b y => replicate r (cell f b y))

theorem replicate_start (r : B → Prob Y) (f : Trace B Y n → ℝ) :
    (replicate r f).start = price r f := by cases n <;> rfl

theorem replicate_out (r : B → Prob Y) (f : Trace B Y n → ℝ) :
    (replicate r f).out = f := by
  induction n with
  | zero => funext u; cases u; rfl
  | succ n ih =>
    funext z
    obtain ⟨b,y,t⟩ := (show B × Y × Trace B Y n from z)
    exact congrFun (ih (cell f b y)) t

theorem replicate_valid (r : B → Prob Y) {f : Trace B Y n → ℝ}
    (h : f ∈ Set.Icc 0 1) : (replicate r f).Fair r ∧ (replicate r f).Limited := by
  induction n with
  | zero => exact ⟨h.1 (),h.2 ()⟩
  | succ n ih =>
    have lim := price_range r h
    refine ⟨⟨lim.1,fun b => ⟨?_,fun y => (ih (cell_unit h b y)).1⟩⟩,
      ⟨lim.2,fun b y => (ih (cell_unit h b y)).2⟩⟩
    change (r b).mean (fun y => (replicate r (cell f b y)).start) ≤ price r f
    simp only [replicate_start]
    exact price_bag r f b

theorem worst (r : B → Prob Y) (f : Trace B Y n → ℝ) :
    ∃ V : Prob (Trace B Y n), Flow r V.p ∧ V.mean f = price r f := by
  induction n with
  | zero =>
    let V : Prob (Trace B Y 0) := Prob.point ()
    exact ⟨V,trivial,Prob.mean_point _ _⟩
  | succ n ih =>
    have h (b : B) (y : Y) := ih (cell f b y)
    choose V flow eq using h
    obtain ⟨b,hb⟩ := price_attained r f
    refine ⟨splice r (Prob.point b) V,splice_flow r _ flow,?_⟩
    rw [mean_splice,Prob.mean_point,hb]
    simp only [eq]

theorem price_bound (r : B → Prob Y) {f : Trace B Y n → ℝ} (h : f ∈ Set.Icc 0 1)
    {V : Prob (Trace B Y n)} (flow : Flow r V.p) : V.mean f ≤ price r f := by
  have e := Book.mean_safe (replicate_valid r h).1 flow
  rw [replicate_start,replicate_out] at e
  exact e

theorem least (r : B → Prob Y) {f : Trace B Y n → ℝ} {s : Book B Y n}
    (h : s.Fair r) (dominates : ∀ z, f z ≤ s.out z) : price r f ≤ s.start := by
  obtain ⟨V,flow,eq⟩ := worst r f
  exact eq.symm.trans_le ((V.mono dominates).trans (Book.mean_safe h flow))

theorem nulls_exists (r : B → Prob Y) (n : ℕ) : (nulls r n).Nonempty := by
  obtain ⟨V,h,_⟩ := worst r (0 : Trace B Y n → ℝ)
  exact ⟨V.p,mem_nulls h⟩

end
end Credit

namespace Credit
noncomputable section
open Finset Real

variable {B Y : Type} [Fintype B] [Fintype Y] [Nonempty B] {n : ℕ}

theorem saddle (r : B → Prob Y) (U : Prob (Trace B Y n)) :
    ∃ V : Prob (Trace B Y n), Flow r V.p ∧
      ∃ f : Trace B Y n → ℝ, f ∈ Set.Icc 0 1 ∧
        ∀ W : Prob (Trace B Y n), Flow r W.p →
          ∀ g : Trace B Y n → ℝ, g ∈ Set.Icc 0 1 →
          U.mean g - V.mean g ≤ U.mean f - W.mean f := by
  let X := nulls r n
  let Z := Set.Icc (0 : Trace B Y n → ℝ) 1
  let F := fun u f : Trace B Y n → ℝ => cost U.p f - cost u f
  have cx : Convex ℝ X := convex_nulls r n
  have cz : Convex ℝ Z := convex_Icc _ _
  have kx : IsCompact X := compact_nulls r n
  have kz : IsCompact Z := isCompact_Icc
  have nz : Z.Nonempty := ⟨0,le_refl _,fun _ => zero_le_one⟩
  have left (f : Trace B Y n → ℝ) : Continuous (fun u => F u f) :=
    continuous_const.sub (continuous_finsetSum _ fun z _ => (continuous_apply z).mul continuous_const)
  have right (u : Trace B Y n → ℝ) : Continuous (F u) :=
    (continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_apply z)).sub
      (continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_apply z))
  have l (f : Trace B Y n → ℝ) : ConvexOn ℝ X (fun u => F u f) := by
    refine ⟨cx,?_⟩
    intro u _ v _ a b _ _ h
    simp only [F]
    rw [linear_left,smul_eq_mul,smul_eq_mul]
    linarith [congrArg (fun z => z * cost U.p f) h]
  have g (u : Trace B Y n → ℝ) : ConcaveOn ℝ Z (F u) := by
    refine ⟨cz,?_⟩
    intro f _ k _ a b _ _ _
    unfold F
    rw [linear_right,linear_right,smul_eq_mul,smul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨u,hu,f,hf,eq⟩ := Sion.exists_isSaddlePointOn (f := F)
    (nulls_exists r n) cx kx (fun f _ => (left f).continuousOn.lowerSemicontinuousOn)
    (fun f _ => (l f).quasiconvexOn) cz nz kz
    (fun v _ => (right v).continuousOn.upperSemicontinuousOn)
    (fun v _ => (g v).quasiconcaveOn)
  let V : Prob (Trace B Y n) := ⟨u,hu.1.1.1,hu.1.2⟩
  exact ⟨V,hu.2,f,hf,fun W hw g hg => eq W.p (mem_nulls hw) g hg⟩

def Certified (r : B → Prob Y) (U : Prob (Trace B Y n)) (c : ℝ) : Prop :=
  (∃ s : Book B Y n, s.Fair r ∧ s.Limited ∧ s.gain U = c) ∧
    ∀ t : Book B Y n, t.Fair r →
      U.mean (fun z => min (t.out z) 1) - t.start ≤ c

theorem duality (r : B → Prob Y) (U : Prob (Trace B Y n)) :
    ∃ V : Prob (Trace B Y n), Flow r V.p ∧ Certified r U (U.tv V) ∧
      ∀ W : Prob (Trace B Y n), Flow r W.p → U.tv V ≤ U.tv W := by
  obtain ⟨V,v,f,hf,h⟩ := saddle r U
  obtain ⟨W,w,costW⟩ := worst r f
  obtain ⟨g,hg,eq,_⟩ := U.best_test V
  have test : U.tv V ≤ U.mean f - price r f := by
    rw [← eq,← costW]
    exact h W w g hg
  obtain ⟨fair,lim⟩ := replicate_valid r hf
  have high : U.tv V ≤ (replicate r f).gain U := by
    rw [Book.gain,replicate_start,replicate_out]
    exact test
  have hit := high.antisymm (Book.gain_le fair lim U V v)
  refine ⟨V,v,⟨⟨replicate r f,fair,lim,hit.symm⟩,?_⟩,?_⟩
  · intro t ht
    have bound := Book.gain_le ht.clip (Book.limited_clip t) U V v
    simp only [Book.gain,Book.clip_start] at bound
    refine le_trans ?_ bound
    exact sub_le_sub ((U.mono fun z => (t.clip_out z).symm.le)) (min_le_left _ _)
  · intro A flow
    exact high.trans (Book.gain_le fair lim U A flow)

omit [Nonempty B] in
theorem Certified.upper {r : B → Prob Y} {U : Prob (Trace B Y n)} {c : ℝ}
    (h : Certified r U c) {V : Prob (Trace B Y n)} (v : Flow r V.p) : c ≤ U.tv V := by
  obtain ⟨s,hf,lim,eq⟩ := h.1
  exact eq.symm.trans_le (Book.gain_le hf lim U V v)

omit [Nonempty B] in
theorem Certified.lower {r : B → Prob Y} {U : Prob (Trace B Y n)} {c : ℝ}
    (h : Certified r U c) {s : Book B Y n} (v : s.Fair r) (l : s.Limited) :
    s.gain U ≤ c := by
  have e (z : Trace B Y n) : min (s.out z) 1 = s.out z :=
    min_eq_left ((Book.out_unit v l).2 z)
  simpa only [e,Book.gain] using h.2 s v
omit [Nonempty B] in

theorem Certified.unique {r : B → Prob Y} {U : Prob (Trace B Y n)} {c d : ℝ}
    (h : Certified r U c) (k : Certified r U d) : c = d := by
  obtain ⟨s,hf,lim,eq⟩ := h.1
  obtain ⟨t,tf,tl,id⟩ := k.1
  exact (eq.symm.trans_le (k.lower hf lim)).antisymm (id.symm.trans_le (h.lower tf tl))

end
end Credit

namespace Credit
noncomputable section
open Finset
variable {B Y : Type} [Fintype B] [Fintype Y] [Nonempty B] {n : ℕ}

omit [Nonempty B] in
theorem flow_scale (r : B → Prob Y) {u : Trace B Y n → ℝ}
    (h : Flow r u) (c : ℝ) : Flow r (c • u) := by
  simpa only [zero_smul,add_zero] using flow_linear r h h c 0

theorem normalize (r : B → Prob Y) {u : Trace B Y n → ℝ} (hu : 0 ≤ u) (h : Flow r u) :
    ∃ V : Prob (Trace B Y n), Flow r V.p ∧ u = mass u • V.p := by
  have pos : 0 ≤ mass u := sum_nonneg (fun i _ => hu i)
  rcases pos.eq_or_lt with e|e
  · obtain ⟨V,flow,_⟩ := worst r (0 : Trace B Y n → ℝ)
    refine ⟨V,flow,?_⟩
    rw [← e,zero_smul]
    funext z
    exact ((single_le_sum (fun i _ => hu i) (mem_univ z)).trans_eq e.symm).antisymm (hu z)
  · let V : Prob (Trace B Y n) := {
      p := (mass u)⁻¹ • u
      nn := fun i => mul_nonneg (inv_nonneg.mpr pos) (hu i)
      sum := by
        simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
        exact inv_mul_cancel₀ e.ne' }
    refine ⟨V,flow_scale r h _,?_⟩
    funext i
    change u i = mass u * ((mass u)⁻¹ * u i)
    rw [← mul_assoc,mul_inv_cancel₀ e.ne',one_mul]

theorem disintegrate (r : B → Prob Y) {P : Prob (Trace B Y (n+1))} (h : Flow r P.p) :
    ∃ p : Prob B, ∃ V : B → Y → Prob (Trace B Y n),
      (∀ b y, Flow r (V b y).p) ∧ P.p = (splice r p V).p := by
  let p : Prob B := ⟨bag P.p,bag_nn P.nn,(mass_step P.p).symm.trans P.sum⟩
  have d (b : B) (y : Y) :=
    normalize r (u := cell P.p b y) (fun z => P.nn (b,y,z)) (h b y).1
  choose V flow scaled using d
  refine ⟨p,V,flow,?_⟩
  funext x
  obtain ⟨b,y,t⟩ := (show B × Y × Trace B Y n from x)
  have e := scaled b y
  rw [(h b y).2] at e
  change cell P.p b y t = cell (splice r p V).p b y t
  rw [splice_cell,e]

def Generated (r : B → Prob Y) : {n : ℕ} → Prob (Trace B Y n) → Prop
  | 0, _ => True
  | d+1, P => ∃ p : Prob B, ∃ V : B → Y → Prob (Trace B Y d),
      (∀ b y, Generated r (V b y)) ∧ P.p = (splice r p V).p

theorem generated (r : B → Prob Y) (P : Prob (Trace B Y n)) :
    Generated r P ↔ Flow r P.p := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · rintro ⟨p,V,sub,e⟩
      rw [e]
      exact splice_flow r p (fun b y => (ih _).mp (sub b y))
    · intro h
      obtain ⟨p,V,flow,e⟩ := disintegrate r h
      exact ⟨p,V,fun b y => (ih _).mpr (flow b y),e⟩

theorem finite_dual (r : B → Prob Y) (U : Prob (Trace B Y n)) :
    ∃ V : Prob (Trace B Y n), Generated r V ∧ Certified r U (U.tv V) ∧
      ∀ W : Prob (Trace B Y n), Generated r W → U.tv V ≤ U.tv W := by
  obtain ⟨V,h,t,min⟩ := duality r U
  exact ⟨V,(generated _ _).mpr h,t,fun W hw => min W ((generated _ _).mp hw)⟩

end
end Credit

namespace Credit
noncomputable section
open Finset Real

namespace Prob
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

@[ext] theorem ext {P Q : Prob Ω} (h : P.p = Q.p) : P = Q := by
  cases P; cases Q; congr

theorem mean_ext {P Q : Prob Ω} (h : ∀ f, P.mean f = Q.mean f) : P = Q := by
  classical
  ext x
  simpa [mean,cost] using h (fun y => if y=x then 1 else 0)

def push (P : Prob Ω) (g : Ω → Γ) : Prob Γ := by
  classical
  refine ⟨fun z => ∑ x, if g x=z then P.p x else 0,?_,?_⟩
  · intro z
    apply sum_nonneg
    intro x _
    split
    · exact P.nn _
    · exact le_rfl
  · rw [sum_comm]
    simp [P.sum]

theorem push_mean (P : Prob Ω) (g : Ω → Γ) (f : Γ → ℝ) :
    (P.push g).mean f = P.mean (fun x => f (g x)) := by
  classical
  simp only [mean,cost,push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Prob Ω where
  p _ := 1 / (Fintype.card Ω:ℝ)
  nn _ := by positivity
  sum := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    have e : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    field_simp

theorem uniform_mean (f : Fin (Nat.succ n) → ℝ) :
    (uniform _).mean f = (∑ i, f i)/((n:ℝ)+1) := by
  simp only [mean,cost,uniform,← mul_sum,Fintype.card_fin,Nat.cast_succ]
  ring

def iid (P : Prob Ω) (n : ℕ) : Prob (Fin n → Ω) where
  p z := ∏ i, P.p (z i)
  nn z := prod_nonneg fun i _ => P.nn _
  sum := by
    rw [← Fintype.prod_sum (fun _ : Fin n => P.p)]
    simp [P.sum]

theorem iid_cons (P : Prob Ω) (f : (Fin (n+1) → Ω) → ℝ) :
    (P.iid (n+1)).mean f =
      P.mean (fun y => (P.iid n).mean (fun z => f (Fin.cons y z))) := by
  rw [mean,cost,← (Fin.consEquiv (fun _ : Fin (n+1) => Ω)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,mean,cost,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  change (∏ j, P.p (Fin.cons (α := fun _ => Ω) i z j)) * _ =
    P.p i * ((∏ j, P.p (z j)) * _)
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]

def permute (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Ω) where
  toFun x := fun i => x (σ i)
  invFun x := fun i => x (σ.symm i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp

theorem iid_perm (P : Prob Ω) (σ : Equiv.Perm (Fin n)) (f : (Fin n → Ω) → ℝ) :
    (P.iid n).mean (fun x => f (fun i => x (σ i))) = (P.iid n).mean f := by
  apply Fintype.sum_equiv (permute σ)
  intro x
  change (∏ i, P.p (x i)) * _ = (∏ i, P.p (x (σ i))) * f (fun i => x (σ i))
  rw [Equiv.prod_comp σ (fun i => P.p (x i))]

end Prob

variable {Y : Type} [Fintype Y] {m : ℕ}

def empirical (x : Fin (m+1) → Y) := (Prob.uniform _).push x

def Bag (Y : Type) [Fintype Y] (m : ℕ) := Set.range (empirical (m := m) (Y := Y))

def name : (Fin (m+1) → Y) → Bag Y m := Set.rangeFactorization empirical

instance bagFinite : Fintype (Bag Y m) := by
  classical
  exact Fintype.ofSurjective (name (Y := Y) (m := m)) Set.rangeFactorization_surjective

instance bagNonempty [Nonempty Y] : Nonempty (Bag Y m) :=
  ⟨name (fun _ => Classical.arbitrary Y)⟩

def select (b : Bag Y m) : Prob Y := Subtype.val b

theorem select_name (x : Fin (m+1) → Y) (f : Y → ℝ) :
    (select (name x)).mean f = (∑ i, f (x i))/((m:ℝ)+1) :=
  ((Prob.uniform _).push_mean x f).trans (Prob.uniform_mean _)

theorem name_perm (σ : Equiv.Perm (Fin (m+1))) (x : Fin (m+1) → Y) :
    name (fun i => x (σ i)) = name x := by
  apply Subtype.ext
  apply Prob.mean_ext
  intro f
  change (select (name (fun i => x (σ i)))).mean f = (select (name x)).mean f
  rw [select_name,select_name,Equiv.sum_comp σ (fun i => f (x i))]

def insertLaw (m : ℕ) (q : Prob Y) (y : Y) : Prob (Bag Y m) :=
  (q.iid m).push (fun x => name (Fin.cons y x))

def bagLaw (m : ℕ) (q : Prob Y) : Prob (Bag Y m) := (q.iid (m+1)).push name

theorem exchange (q : Prob Y) (f : Bag Y m → Y → ℝ) :
    q.mean (fun y => (insertLaw m q y).mean (fun b => f b y)) =
      (bagLaw m q).mean (fun b => (select b).mean (f b)) := by
  let g := fun x : Fin (m+1) → Y => f (name x) (x 0)
  have ep (i : Fin (m+1)) :
      (q.iid (m+1)).mean (fun x => f (name x) (x i)) = (q.iid (m+1)).mean g := by
    have h := q.iid_perm (Equiv.swap 0 i) g
    simp only [g,name_perm,Equiv.swap_apply_left] at h
    exact h
  have eq : q.mean (fun y => (insertLaw m q y).mean (fun b => f b y)) =
      (q.iid (m+1)).mean g := by
    rw [q.iid_cons g]
    simp only [g,insertLaw,Prob.push_mean,Fin.cons_zero]
  rw [eq,bagLaw,Prob.push_mean]
  simp only [select_name,div_eq_inv_mul]
  rw [Prob.mean_mul,Prob.mean_sum]
  simp only [ep,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_succ]
  have h : 0 < (m:ℝ)+1 := by positivity
  field_simp

theorem bag_identity (q : Prob Y) (b : Bag Y m) (y : Y) :
    q.p y * (insertLaw m q y).p b = (bagLaw m q).p b * (select b).p y := by
  classical
  simpa [Prob.mean,cost] using exchange q
    (fun a z => if z=y then if a=b then 1 else 0 else 0)

end
end Credit

namespace Credit
noncomputable section
open Finset Real

def Path (Y : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Y × Path Y n

variable {Y : Type} [Fintype Y] {n m : ℕ}

instance pathFinite : (n : ℕ) → Fintype (Path Y n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := pathFinite n
    inferInstanceAs (Fintype (Y × Path Y n))

theorem sum_path (f : Path Y (n+1) → ℝ) :
    ∑ t, f t = ∑ y, ∑ z : Path Y n, f (y,z) :=
  Fintype.sum_prod_type (fun x : Y × Path Y n => f x)

theorem sum_path_end (f : Path Y 0 → ℝ) : ∑ z, f z = f () :=
  Fintype.sum_unique (fun u : Unit => f u)

def Kernel (Y : Type) [Fintype Y] : ℕ → Type
  | 0 => Unit
  | n+1 => Prob Y × (Y → Kernel Y n)

def Kernel.row (P : Kernel Y (n+1)) : Prob Y := Prod.fst P
def Kernel.next (P : Kernel Y (n+1)) : Y → Kernel Y n := Prod.snd P

def Kernel.law : {n : ℕ} → Kernel Y n → Prob (Path Y n)
  | 0,_ => {p := fun _ => 1, nn := fun _ => zero_le_one, sum := sum_path_end _}
  | n+1,P => (P.row.pair fun y => (P.next y).law : Prob (Y × Path Y n))

theorem Kernel.law_step (P : Kernel Y (n+1)) (y : Y) (z : Path Y n) :
    P.law.p (y,z) = P.row.p y * (P.next y).law.p z := rfl

theorem Kernel.mean_step (P : Kernel Y (n+1)) (f : Path Y (n+1) → ℝ) :
    P.law.mean f = P.row.mean (fun y => (P.next y).law.mean (fun z => f (y,z))) :=
  P.row.mean_pair (fun y => (P.next y).law) f

abbrev Logs (Y : Type) [Fintype Y] (m n : ℕ) := Trace (Bag Y m) Y n

def step (p q : Prob Y) (U : Y → Prob (Logs Y m n)) : Prob (Logs Y m (n+1)) where
  p z := p.p (Prod.fst (Prod.snd z)) * (insertLaw m q (Prod.fst (Prod.snd z))).p (Prod.fst z) *
    (U (Prod.fst (Prod.snd z))).p (Prod.snd (Prod.snd z))
  nn _ := mul_nonneg (mul_nonneg (p.nn _) (Prob.nn _ _)) (Prob.nn _ _)
  sum := by
    rw [sum_trace,sum_comm]
    simp only [← mul_sum,Prob.sum,mul_one]

theorem step_cell (p q : Prob Y) (U : Y → Prob (Logs Y m n)) (b : Bag Y m) (y : Y) :
    cell (step p q U).p b y = (p.p y * (insertLaw m q y).p b) • (U y).p := rfl

theorem step_mean (p q : Prob Y) (U : Y → Prob (Logs Y m n)) (f : Logs Y m (n+1) → ℝ) :
    (step p q U).mean f =
      p.mean (fun y => (insertLaw m q y).mean (fun b => (U y).mean (cell f b y))) := by
  rw [Prob.mean,cost_step,sum_comm]
  simp only [step_cell,Prob.mean,cost,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]

theorem step_null (q : Prob Y) (U : Y → Prob (Logs Y m n)) :
    (step q q U).p = (splice select (bagLaw m q) (fun _ => U)).p := by
  funext z
  obtain ⟨b,y,t⟩ := (show Bag Y m × Y × Logs Y m n from z)
  change cell (step q q U).p b y t = cell (splice select (bagLaw m q) (fun _ => U)).p b y t
  rw [step_cell,splice_cell,bag_identity]

def observe (m : ℕ) : {n : ℕ} → Kernel Y n → Kernel Y n → Prob (Logs Y m n)
  | 0,_,_ => {p := fun _ => 1,nn := fun _ => zero_le_one,sum := sum_end _}
  | _+1,P,Q => step P.row Q.row (fun y => observe m (P.next y) (Q.next y))

theorem observe_step (m : ℕ) (P Q : Kernel Y (n+1)) :
    observe m P Q = step P.row Q.row (fun y => observe m (P.next y) (Q.next y)) := rfl

theorem actual_null (m : ℕ) (Q : Kernel Y n) : Flow select (observe m Q Q).p := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [observe_step,step_null]
    exact splice_flow _ _ (fun _ _ => ih _)

def common {Γ : Type} [Fintype Γ] (P Q : Prob Γ) (u v : ℝ) :=
  ∑ z, min (u*P.p z) (v*Q.p z)

theorem common_scale {Γ : Type} [Fintype Γ] (P Q : Prob Γ) {c : ℝ} (hc : 0 ≤ c) (u v : ℝ) :
    common P Q (c*u) (c*v) = c*common P Q u v := by
  rw [common,common,mul_sum]
  exact sum_congr rfl (fun z _ => by rw [mul_assoc,mul_assoc,mul_min_of_nonneg _ _ hc])

theorem common_step {p t q : Prob Y} (U V : Y → Prob (Logs Y m n)) (u v : ℝ) :
    common (step p q U) (step t q V) u v =
      ∑ y, common (U y) (V y) (u*p.p y) (v*t.p y) := by
  rw [common,sum_trace,sum_comm]
  apply sum_congr rfl
  intro y _
  have eq (b : Bag Y m) :
      (∑ z : Logs Y m n, min (u*(step p q U).p (b,y,z)) (v*(step t q V).p (b,y,z))) =
        (insertLaw m q y).p b * common (U y) (V y) (u*p.p y) (v*t.p y) := by
    rw [← common_scale _ _ ((insertLaw m q y).nn b)]
    apply sum_congr rfl
    intro z _
    change min (u*(p.p y*(insertLaw m q y).p b*(U y).p z))
      (v*(t.p y*(insertLaw m q y).p b*(V y).p z)) = _
    exact congrArg₂ min (by ring) (by ring)
  rw [sum_congr rfl (fun b _ => eq b),← sum_mul,Prob.sum,one_mul]

theorem observe_common (m : ℕ) (P T Q : Kernel Y n) (u v : ℝ) :
    common (observe m P Q) (observe m T Q) u v = common P.law T.law u v := by
  induction n generalizing u v with
  | zero =>
    rw [common,common,sum_end,sum_path_end]
    rfl
  | succ n ih =>
    rw [observe_step,observe_step,common_step]
    conv_rhs => unfold common
    rw [sum_path]
    apply sum_congr rfl
    intro y _
    rw [ih]
    apply sum_congr rfl
    intro z _
    rw [Kernel.law_step,Kernel.law_step,← mul_assoc,← mul_assoc]

theorem observe_tv (m : ℕ) (P T Q : Kernel Y n) :
    (observe m P Q).tv (observe m T Q) = P.law.tv T.law := by
  have h := observe_common m P T Q 1 1
  simp only [common,one_mul] at h
  rw [Prob.tv,Prob.tv,h]

theorem validity (P Q : Kernel Y n) {s : Book (Bag Y m) Y n} (h : s.Fair select) :
    (observe m P Q).mean (fun z => min (s.out z) 1) - s.start ≤ P.law.tv Q.law := by
  have e := Book.gain_le h.clip (Book.limited_clip s) (observe m P Q) (observe m Q Q)
    (actual_null m Q)
  rw [observe_tv,Book.gain,s.clip_start] at e
  exact le_trans (sub_le_sub ((observe m P Q).mono fun z => (s.clip_out z).symm.le)
    (min_le_left _ _)) e

theorem physical_dual (m : ℕ) (P Q : Kernel Y n) [Nonempty Y] :
    ∃ V : Prob (Logs Y m n), Generated select V ∧ Certified select (observe m P Q)
      ((observe m P Q).tv V) ∧ (observe m P Q).tv V ≤ P.law.tv Q.law ∧
      ∀ W : Prob (Logs Y m n), Generated select W → (observe m P Q).tv V ≤ (observe m P Q).tv W := by
  obtain ⟨V,g,c,least⟩ := finite_dual select (observe m P Q)
  have upper := c.upper (actual_null m Q)
  rw [observe_tv] at upper
  exact ⟨V,g,c,upper,least⟩

end
end Credit

namespace Credit.Prob
noncomputable section
open Finset Real

variable {Ω : Type} [Fintype Ω]

theorem congr (P : Prob Ω) {f g : Ω → ℝ} (h : ∀ x, f x = g x) : P.mean f = P.mean g :=
  congrArg P.mean (funext h)

theorem mul_mean (P : Prob Ω) (f : Ω → ℝ) (c : ℝ) :
    P.mean (fun x => f x*c) = P.mean f*c := by
  simp only [mean,cost,sum_mul,mul_assoc]

theorem div_mean (P : Prob Ω) (f : Ω → ℝ) (c : ℝ) :
    P.mean (fun x => f x/c) = P.mean f/c := by
  simp only [div_eq_mul_inv,mul_mean]

theorem mean_neg (P : Prob Ω) (f : Ω → ℝ) :
    P.mean (fun x => -f x) = -P.mean f := by simp only [mean,cost,mul_neg,sum_neg_distrib]

theorem mean_fin (P : Prob Ω) {ι : Type} (s : Finset ι) (f : Ω → ι → ℝ) :
    P.mean (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, P.mean (fun x => f x i) := by
  simp only [mean,cost,mul_sum]
  rw [sum_comm]

theorem cauchy (P : Prob Ω) (f g : Ω → ℝ) :
    (P.mean (fun x => f x*g x))^2 ≤
      P.mean (fun x => (f x)^2) * P.mean (fun x => (g x)^2) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (P.nn i) (sq_nonneg _))
    (fun i _ => mul_nonneg (P.nn i) (sq_nonneg _))
  intro i _
  exact le_of_eq (by ring)

theorem mean_sq (P : Prob Ω) (f : Ω → ℝ) :
    (P.mean f)^2 ≤ P.mean (fun x => (f x)^2) := by
  simpa only [one_pow,P.const,mul_one] using P.cauchy f (fun _ => 1)

theorem mean_diff_sq (P : Prob Ω) (f g : Ω → ℝ) :
    P.mean (fun x => (f x - g x)^2) =
      P.mean (fun x => (f x)^2) - 2*P.mean (fun x => f x*g x) + P.mean (fun x => (g x)^2) := by
  simp only [sub_sq,mul_assoc,P.mean_add,P.mean_sub,P.mean_mul]

theorem mean_sqrt_sq (P : Prob Ω) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) :
    P.mean (fun x => (√(f x))^2) = P.mean f := P.congr fun x => sq_sqrt (h x)

theorem var_id (P : Prob Ω) (f : Ω → ℝ) (c : ℝ) :
    P.mean (fun x => (f x-c)^2) = P.mean (fun x => (f x)^2)-(P.mean f)^2+(P.mean f-c)^2 := by
  rw [P.mean_diff_sq f (fun _ => c),P.const,P.mul_mean]
  ring

def variance (P : Prob Ω) (f : Ω → ℝ) := P.mean (fun x => (f x - P.mean f)^2)

theorem var_eq (P : Prob Ω) (f : Ω → ℝ) :
    P.variance f = P.mean (fun x => (f x)^2) - (P.mean f)^2 := by
  rw [variance,P.var_id,sub_self]
  ring

theorem var_nn (P : Prob Ω) (f : Ω → ℝ) : 0 ≤ P.variance f :=
  P.mean_nn fun _ => sq_nonneg _

theorem var_le (P : Prob Ω) (f : Ω → ℝ) (c : ℝ) :
    P.variance f ≤ P.mean (fun x => (f x-c)^2) := by
  rw [P.var_eq,P.var_id]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem mean_bound (P : Prob Ω) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ P.mean f ∧ P.mean f ≤ 1 :=
  ⟨P.mean_nn (fun x => (h x).1),(P.mono (fun x => (h x).2)).trans_eq (P.const 1)⟩

theorem sqrt_gap (P : Prob Ω) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) :
    P.mean (fun x => √(f x)) ≤ √(P.mean f) := by
  have t := P.mean_sq (fun x => √(f x))
  rw [P.mean_sqrt_sq h] at t
  exact (le_sqrt (P.mean_nn (fun _ => sqrt_nonneg _)) (P.mean_nn h)).mpr t

theorem sqrt_diff (P : Prob Ω) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) :
    P.mean (fun x => (√(f x)-√(P.mean f))^2) =
    2*√(P.mean f) * (√(P.mean f)-P.mean (fun x => √(f x))) := by
  rw [P.mean_diff_sq (fun x => √(f x)) (fun _ => √(P.mean f)),P.const,P.mul_mean,P.mean_sqrt_sq h]
  nlinarith [sq_sqrt (P.mean_nn h)]

end
end Credit.Prob

namespace Credit.Prob
noncomputable section
open Finset Real
variable {Ω : Type} [Fintype Ω] {n : ℕ}

def swap (i : Fin n) : ((Fin n → Ω) × Ω) ≃ ((Fin n → Ω) × Ω) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv z := by simp
  right_inv z := by simp

theorem swap_mass (P : Prob Ω) (i : Fin n) (x : Fin n → Ω) (y : Ω) :
    (P.iid n).p x * P.p y = (P.iid n).p (Function.update x i y) * P.p (x i) := by
  change (∏ j, P.p (x j)) * P.p y = (∏ j, P.p (Function.update x i y j)) * P.p (x i)
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
    (fun j => P.p (Function.update x i y j)) (mem_univ i),Function.update_self]
  have eq : (∏ j ∈ univ.erase i, P.p (Function.update x i y j)) =
      ∏ j ∈ univ.erase i, P.p (x j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [eq]
  ring

theorem omit_indep (P : Prob Ω) (i : Fin n) (f : Ω → ℝ) (g : (Fin n → Ω) → ℝ)
    (hg : ∀ x y, g (Function.update x i y) = g x) :
    (P.iid n).mean (fun x => f (x i) * g x) = P.mean f * (P.iid n).mean g := by
  let l := fun z : (Fin n → Ω) × Ω => (P.iid n).p z.1 * (f (z.1 i) * g z.1) * P.p z.2
  let r := fun z : (Fin n → Ω) × Ω => (P.iid n).p z.1 * g z.1 * (P.p z.2 * f z.2)
  have e : ∑ z, l z = ∑ z, r z := by
    apply Fintype.sum_equiv (swap i)
    rintro ⟨x,y⟩
    change (P.iid n).p x * (f (x i) * g x) * P.p y =
      (P.iid n).p (Function.update x i y) * g (Function.update x i y) * (P.p (x i) * f (x i))
    rw [hg]
    calc
      _ = (P.iid n).p x * P.p y * (f (x i) * g x) := by ring
      _ = _ := by rw [P.swap_mass i x y]; ring
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [l,r,← mul_sum,P.sum,mul_one] at e
  rw [← sum_mul] at e
  rw [mul_comm]
  exact e

theorem mean_coord (P : Prob Ω) (i : Fin n) (f : Ω → ℝ) :
    (P.iid n).mean (fun x => f (x i)) = P.mean f := by
  simpa only [const,mul_one] using P.omit_indep i f (fun _ => 1) (fun _ _ => rfl)

def blockSum (s : Finset (Fin n)) (f : Ω → ℝ) (x : Fin n → Ω) := ∑ i ∈ s, f (x i)

omit [Fintype Ω] in
theorem block_ignore (f : Ω → ℝ) {s : Finset (Fin n)} {i : Fin n} (h : i ∉ s)
    (x : Fin n → Ω) (y : Ω) : blockSum s f (Function.update x i y) = blockSum s f x := by
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (fun e : j = i => h (e ▸ hj))]

theorem mean_block (P : Prob Ω) (s : Finset (Fin n)) (f : Ω → ℝ) :
    (P.iid n).mean (blockSum s f) = s.card*P.mean f := by
  unfold blockSum
  rw [Prob.mean_fin]
  simp only [P.mean_coord,sum_const,nsmul_eq_mul]

theorem sq_block (P : Prob Ω) (s : Finset (Fin n)) {f : Ω → ℝ} (h : P.mean f = 0) :
    (P.iid n).mean (fun x => (blockSum s f x)^2) = s.card*P.mean (fun y => (f y)^2) := by
  induction s using Finset.induction_on with
  | empty => simp only [blockSum,sum_empty,Prob.const,card_empty,Nat.cast_zero,zero_mul]; norm_num
  | @insert i s hi ih =>
    let R := P.iid n
    have eq (x : Fin n → Ω) : (blockSum (insert i s) f x)^2 =
        (f (x i))^2 + 2*(f (x i)*blockSum s f x) + (blockSum s f x)^2 := by
      unfold blockSum
      rw [sum_insert hi]
      ring
    have independent := P.omit_indep i f (blockSum s f) (block_ignore f hi)
    rw [h,zero_mul] at independent
    simp only [eq,Prob.mean_add,Prob.mean_mul,independent,ih,card_insert_of_notMem hi,Nat.cast_succ]
    rw [P.mean_coord i (fun y => (f y)^2)]
    ring

theorem fourth_block (P : Prob Ω) (s : Finset (Fin n)) {f : Ω → ℝ} (h : P.mean f = 0) :
    (P.iid n).mean (fun x => (blockSum s f x)^4) =
      s.card*P.mean (fun y => (f y)^4) +
      3*s.card*((s.card:ℝ)-1)*(P.mean (fun y => (f y)^2))^2 := by
  induction s using Finset.induction_on with
  | empty => simp [blockSum,Prob.const]
  | @insert i s hi ih =>
    have eq (x : Fin n → Ω) : (blockSum (insert i s) f x)^4 =
        (f (x i))^4 + 4*((f (x i))^3*blockSum s f x) +
        6*((f (x i))^2*(blockSum s f x)^2) + 4*(f (x i)*(blockSum s f x)^3) +
        (blockSum s f x)^4 := by
      unfold blockSum
      rw [sum_insert hi]
      ring
    have e1 := P.omit_indep i (fun y => (f y)^3) (blockSum s f) (block_ignore f hi)
    have e2 := P.omit_indep i (fun y => (f y)^2) (fun x => (blockSum s f x)^2)
      (fun x y => by rw [block_ignore f hi])
    have e3 := P.omit_indep i f (fun x => (blockSum s f x)^3)
      (fun x y => by rw [block_ignore f hi])
    rw [P.mean_block,h,mul_zero,mul_zero] at e1
    rw [P.sq_block s h] at e2
    rw [h,zero_mul] at e3
    simp only [eq,Prob.mean_add,Prob.mean_mul,e1,e2,e3,ih,card_insert_of_notMem hi,Nat.cast_succ]
    rw [P.mean_coord i (fun y => (f y)^4)]
    ring

theorem fourth_bound (P : Prob Ω) (s : Finset (Fin n)) {f : Ω → ℝ} (h : P.mean f = 0)
    {δ : ℝ} (ha : ∀ y, |f y| ≤ δ) :
    (P.iid n).mean (fun x => (blockSum s f x)^4) ≤
      δ^2 * (n * P.mean (fun y => (f y)^2)) +
      3 * (n*P.mean (fun y => (f y)^2))^2 := by
  have hsize : (s.card:ℝ) ≤ n := by
    exact_mod_cast (show s.card ≤ n by simpa using card_le_univ s)
  have v := P.mean_nn (fun y => sq_nonneg (f y))
  have single : P.mean (fun y => (f y)^4) ≤ δ^2*P.mean (fun y => (f y)^2) := by
    rw [← P.mean_mul]
    apply P.mono
    intro y
    have le := (sq_le_sq₀ (abs_nonneg (f y)) ((abs_nonneg (f y)).trans (ha y))).mpr (ha y)
    rw [sq_abs] at le
    nlinarith [mul_le_mul_of_nonneg_right le (sq_nonneg (f y))]
  rw [fourth_block P s h]
  apply add_le_add
  · apply le_trans (mul_le_mul hsize single (P.mean_nn (fun _ => by positivity)) (by positivity))
    exact le_of_eq (by ring)
  · have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) hsize 2
    have l : 3*s.card*((s.card:ℝ)-1) ≤ 3*(n:ℝ)^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans_eq (by ring)

end
end Credit.Prob

namespace Credit
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {m : ℕ}

def size (m : ℕ) : ℝ := (m:ℝ)+1

theorem size_pos (m : ℕ) : 0 < size m := by unfold size; positivity

theorem size_cast (m : ℕ) : (↑(m+1):ℝ) = size m := by simp [size]

def bar (f : Y → ℝ) (b : Bag Y m) := (select b).mean f

theorem bar_name (x : Fin (m+1) → Y) (f : Y → ℝ) :
    bar f (name x) = Prob.blockSum univ f x / size m := select_name x f

theorem mean_bar (m : ℕ) (q : Prob Y) (f : Y → ℝ) :
    (bagLaw m q).mean (bar f) = q.mean f := by
  have h := exchange (m := m) q (fun _ y => f y)
  simp only [Prob.const] at h
  exact h.symm

theorem centered_bar (q : Prob Y) (f : Y → ℝ) (b : Bag Y m) :
    bar (fun y => f y - q.mean f) b = bar f b - q.mean f := by
  rw [bar,Prob.mean_sub,Prob.const]
  rfl

theorem bag_sq (m : ℕ) (q : Prob Y) {f : Y → ℝ} (h : q.mean f = 0) :
    (bagLaw m q).mean (fun b => (bar f b)^2) = q.mean (fun y => (f y)^2)/size m := by
  rw [bagLaw,Prob.push_mean]
  simp only [bar_name,div_pow]
  rw [Prob.div_mean,Prob.sq_block q univ h,card_univ,Fintype.card_fin,size_cast]
  have hs := size_pos m
  field_simp

theorem bag_var (m : ℕ) (q : Prob Y) (f : Y → ℝ) :
    (bagLaw m q).variance (bar f) = q.variance f / size m := by
  have h : q.mean (fun y => f y-q.mean f) = 0 := by rw [Prob.mean_sub,Prob.const,sub_self]
  have e := bag_sq m q h
  simp only [centered_bar] at e
  rw [Prob.variance,mean_bar]
  exact e

theorem bag_second (m : ℕ) (q : Prob Y) (f : Y → ℝ) :
    (bagLaw m q).mean (fun b => (bar f b)^2) = (q.mean f)^2 + q.variance f / size m := by
  have e := bag_var m q f
  rw [Prob.var_eq,mean_bar] at e
  linarith

theorem bag_fourth (m : ℕ) (q : Prob Y) {f : Y → ℝ} (h : q.mean f = 0) :
    (bagLaw m q).mean (fun b => (bar f b)^4) =
      (size m*q.mean (fun y => (f y)^4) +
       3*size m*(size m-1)*(q.mean (fun y => (f y)^2))^2) / (size m)^4 := by
  rw [bagLaw,Prob.push_mean]
  simp only [bar_name,div_pow]
  rw [Prob.div_mean,Prob.fourth_block q univ h,card_univ,Fintype.card_fin,size_cast]

def fourthWeighted (b f : Y → ℝ) (x : Fin (m+1) → Y) :=
  (Prob.uniform _).mean (fun i => b (x i) * (Prob.blockSum (univ.erase i) f x)^4)

omit [Fintype Y] in
theorem fourthWeighted_nn {b f : Y → ℝ} (hb : ∀ y, 0 ≤ b y) (x : Fin (m+1) → Y) :
    0 ≤ fourthWeighted b f x :=
  Prob.mean_nn _ (fun i => mul_nonneg (hb _) (by positivity))

theorem mean_weighted (m : ℕ) (q : Prob Y) {b f : Y → ℝ}
    (eb : q.mean b = 1) (h : q.mean f = 0) {δ : ℝ} (ha : ∀ y, |f y| ≤ δ) :
    (q.iid (m+1)).mean (fourthWeighted b f) ≤
      δ^2 * (size m * q.mean (fun y => (f y)^2)) +
      3 * (size m*q.mean (fun y => (f y)^2))^2 := by
  let F := fun (i : Fin (m+1)) (x : Fin (m+1) → Y) => (Prob.blockSum (univ.erase i) f x)^4
  let U := δ^2 * (size m * q.mean (fun y => (f y)^2)) +
      3 * (size m*q.mean (fun y => (f y)^2))^2
  have one (i : Fin (m+1)) : (q.iid (m+1)).mean (fun x => b (x i)*F i x) ≤ U := by
    rw [q.omit_indep i b (F i),eb,one_mul]
    · simpa only [size_cast] using q.fourth_bound (univ.erase i) h ha
    · intro x y
      unfold F
      rw [Prob.block_ignore f (notMem_erase _ _)]
  unfold fourthWeighted
  simp only [Prob.uniform_mean]
  rw [Prob.div_mean,Prob.mean_sum,← show size m = (↑m:ℝ) + 1 from rfl,div_le_iff₀ (size_pos m),mul_comm _ (size m)]
  have s := sum_le_sum (s := univ) (fun i _ => one i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,size_cast] at s
  exact s

theorem weighted_point {b f : Y → ℝ} {t r : ℝ}
    (hb : ∀ y, 0 ≤ b y) (x : Fin (m+1) → Y) (eq : Prob.blockSum univ f x = t)
    (h : r ≤ t) (hr : 0 < r) (step : ∀ y, |f y| ≤ r/48) :
    bar b (name x) * t^4 ≤ 11/10 * fourthWeighted b f x := by
  have id : bar b (name x) = (Prob.uniform _).mean (fun i => b (x i)) :=
    Prob.push_mean _ _ _
  rw [id,← Prob.mul_mean,fourthWeighted,← Prob.mean_mul]
  apply Prob.mono
  intro i
  have e : t = Prob.blockSum (univ.erase i) f x + f (x i) :=
    eq.symm.trans (sum_erase_add univ _ (mem_univ i)).symm
  have le : t ≤ 48/47*Prob.blockSum (univ.erase i) f x := by
    linarith [(abs_le.mp (step (x i))).2]
  have p := pow_le_pow_left₀ (hr.le.trans h) le 4
  rw [mul_pow] at p
  have h' : t^4 ≤ 11/10 * (Prob.blockSum (univ.erase i) f x)^4 := by
    linarith only [p,pow_nonneg (sq_nonneg (Prob.blockSum (univ.erase i) f x)) 2]
  linarith only [mul_le_mul_of_nonneg_left h' (hb (x i))]

end
end Credit

namespace Credit
noncomputable section
open Finset Real

structure Frame (Y : Type) [Fintype Y] (m : ℕ) where
  q : Prob Y
  a : Bag Y m → ℝ
  b : Y → ℝ
  x : Y → ℝ
  T : ℝ
  a0 : ∀ i, 0 ≤ a i
  b0 : ∀ j, 0 ≤ b j
  x0 : ∀ j, 0 ≤ x j
  x1 : ∀ j, x j ≤ 1
  aa : (bagLaw m q).mean a = 1
  bb : q.mean b = 1
  T0 : 0 < T
  big : 2304 ≤ size m
  tiny : T*q.mean x + 16*√(T/size m)*(2+√(q.mean x)) < 1

namespace Frame
variable {Y : Type} [Fintype Y] {m : ℕ} (s : Frame Y m)

def R := bagLaw m s.q
def v := s.q.mean s.x
def z := s.T*s.v
def δ := s.T/size m
def d := 16*√s.δ
def r := s.d/10
def X := √s.v - s.q.mean (fun j => √(s.x j))
def L := s.T*s.q.variance s.x
def t (i : Bag Y m) := s.T * bar s.x i - s.z
def f (j : Y) := s.δ*(s.x j-s.v)
def sa (i : Bag Y m) := √(s.a i)
def sb (j : Y) := √(s.b j)
def D := s.R.mean fun i => (select i).mean fun j => (s.sa i - s.sb j)^2
def Da := s.R.mean fun i => (s.sa i - 1)^2
def Db := s.q.mean fun j => (s.sb j - 1)^2

theorem mean_a : s.R.mean s.a = 1 := s.aa
theorem avg (g : Y → ℝ) : s.R.mean (bar g) = s.q.mean g := mean_bar m s.q g
theorem v0 : 0 ≤ s.v := s.q.mean_nn s.x0
theorem v1 : s.v ≤ 1 := (s.q.mean_bound fun j => ⟨s.x0 j,s.x1 j⟩).2
theorem sqrt_v1 : √s.v ≤ 1 := by simpa using sqrt_le_sqrt s.v1
theorem sqrt_x1 (j : Y) : √(s.x j) ≤ 1 := by simpa using sqrt_le_sqrt (s.x1 j)
theorem z0 : 0 ≤ s.z := mul_nonneg s.T0.le s.v0
theorem δ0 : 0 < s.δ := div_pos s.T0 (size_pos _)
theorem d0 : 0 < s.d := mul_pos (by norm_num) (sqrt_pos.mpr s.δ0)
theorem r0 : 0 < s.r := div_pos s.d0 (by norm_num)
theorem small : s.z + s.d*(2+√s.v) < 1 := s.tiny
theorem z1 : s.z ≤ 1 := by
  linarith only [s.small,s.d0,mul_nonneg s.d0.le (sqrt_nonneg s.v)]
theorem d1 : s.d ≤ 1/2 := by
  linarith only [s.small,s.z0,mul_nonneg s.d0.le (sqrt_nonneg s.v)]
theorem δ_eq : s.δ = s.d^2/16^2 := by
  rw [d,mul_pow,sq_sqrt s.δ0.le]
  ring
theorem δr : s.δ ≤ s.r/48 := by
  rw [s.δ_eq,r]
  linarith only [s.d0,mul_le_mul_of_nonneg_left s.d1 s.d0.le]
theorem δ1 : s.δ ≤ 1/960 := by
  have e := s.δr
  rw [r] at e
  linarith only [e,s.d1]
theorem X0 : 0 ≤ s.X := sub_nonneg.mpr (s.q.sqrt_gap s.x0)
theorem X_bound : s.q.mean (fun j => (√(s.x j)-√s.v)^2) ≤ 2*s.X := by
  have h := s.q.sqrt_diff s.x0
  change _ = 2*√s.v*s.X at h
  exact h.trans_le (by linarith only [mul_le_mul_of_nonneg_right s.sqrt_v1 s.X0])
theorem L0 : 0 ≤ s.L := mul_nonneg s.T0.le (s.q.var_nn _)
theorem Lz : s.L ≤ s.z := by
  apply mul_le_mul_of_nonneg_left _ s.T0.le
  rw [Prob.var_eq]
  exact (sub_le_self _ (sq_nonneg _)).trans (s.q.mono (fun i =>
    by nlinarith only [s.x0 i,s.x1 i]))
theorem D0 : 0 ≤ s.D := Prob.mean_nn _ (fun _ => Prob.mean_nn _ fun _ => sq_nonneg _)
theorem sa_sq : s.R.mean (fun i => (s.sa i)^2) = 1 :=
  (s.R.mean_sqrt_sq s.a0).trans s.mean_a
theorem sb_sq : s.q.mean (fun j => (s.sb j)^2) = 1 :=
  (s.q.mean_sqrt_sq s.b0).trans s.bb

theorem t_zero : s.R.mean s.t = 0 := by
  unfold t
  rw [Prob.mean_sub,Prob.mean_mul,s.avg,Prob.const]
  exact sub_self _

theorem t_two : s.R.mean (fun i => (s.t i)^2) = s.δ*s.L := by
  have e : ∀ i, s.t i = s.T * (bar s.x i - s.R.mean (bar s.x)) := by
    intro i
    rw [s.avg,mul_sub]
    rfl
  simp only [e,mul_pow,Prob.mean_mul]
  change s.T^2 * (bagLaw m s.q).variance (bar s.x) = _
  rw [bag_var,δ,L]
  ring

theorem f_zero : s.q.mean s.f = 0 := by
  unfold f v
  rw [Prob.mean_mul,Prob.mean_sub,Prob.const,sub_self,mul_zero]

theorem f_two : size m * s.q.mean (fun j => (s.f j)^2) = s.δ*s.L := by
  simp only [f,mul_pow,Prob.mean_mul]
  change size m * (s.δ^2*s.q.variance s.x) = _
  rw [δ,L]
  have h := size_pos m
  field_simp

theorem f_bound (j : Y) : |s.f j| ≤ s.δ := by
  rw [f,abs_mul,abs_of_pos s.δ0]
  exact mul_le_of_le_one_right s.δ0.le (abs_le.mpr
    ⟨by linarith only [s.x0 j,s.v1],by linarith only [s.x1 j,s.v0]⟩)

theorem f_sum (w : Fin (m+1) → Y) : Prob.blockSum univ s.f w = s.t (name w) := by
  rw [t,bar_name]
  simp only [Prob.blockSum,f,← mul_sum,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,size_cast,δ,z]
  have h := size_pos m
  field_simp

theorem weighted_bound : (s.q.iid (m+1)).mean (fourthWeighted s.b s.f) ≤
    3*s.δ^2*s.L*(s.z+s.r) := by
  have h := mean_weighted m s.q s.bb s.f_zero s.f_bound
  rw [s.f_two] at h
  have l := mul_nonneg (sq_nonneg s.δ) s.L0
  linarith only [h,mul_le_mul_of_nonneg_left s.Lz l,
    mul_le_mul_of_nonneg_left s.δr l,mul_nonneg l s.r0.le]

end Frame
end
end Credit

namespace Credit.Frame
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {m : ℕ} (s : Frame Y m)

def E (g : Bag Y m → Y → ℝ) := s.R.mean fun i => (select i).mean (g i)

theorem E_add (g h : Bag Y m → Y → ℝ) :
    s.E (fun i j => g i j + h i j) = s.E g + s.E h := by
  simp only [E,Prob.mean_add]

theorem E_sub (g h : Bag Y m → Y → ℝ) :
    s.E (fun i j => g i j - h i j) = s.E g - s.E h := by
  simp only [E,Prob.mean_sub]

theorem E_mul (c : ℝ) (g : Bag Y m → Y → ℝ) :
    s.E (fun i j => c * g i j) = c*s.E g := by
  simp only [E,Prob.mean_mul]

theorem E_left (g : Bag Y m → ℝ) : s.E (fun i _ => g i) = s.R.mean g := by
  simp only [E,Prob.const]

theorem E_right (g : Y → ℝ) : s.E (fun _ j => g j) = s.q.mean g := s.avg g

theorem E_mono {g h : Bag Y m → Y → ℝ} (e : ∀ i j, g i j ≤ h i j) :
    s.E g ≤ s.E h :=
  s.R.mono fun i => (select i).mono (e i)

theorem E_prod (g : Bag Y m → ℝ) (h : Y → ℝ) :
    s.E (fun i j => g i * h j) = s.R.mean (fun i => g i * bar h i) := by
  simp only [E,Prob.mean_mul,bar]

def affinity (g : Y → ℝ) := s.R.mean (fun i => s.sa i * bar g i)

theorem D_eq : s.D = 2-2*s.affinity s.sb := by
  change s.E (fun i j => (s.sa i-s.sb j)^2) = _
  simp only [sub_sq,mul_assoc,E_add,E_sub,E_mul,E_left,E_right,E_prod,s.sa_sq,s.sb_sq]
  unfold affinity
  ring

theorem Db_eq : s.Db = 2-2*s.q.mean s.sb := by
  simp only [Db,sub_sq,mul_one,one_pow,Prob.mean_add,Prob.mean_sub,Prob.mean_mul,
    s.sb_sq,Prob.const]
  ring

theorem Da_eq : s.Da = 2-2*s.R.mean s.sa := by
  simp only [Da,sub_sq,mul_one,one_pow,Prob.mean_add,Prob.mean_sub,Prob.mean_mul,
    s.sa_sq,Prob.const]
  ring

theorem raw_control : 2*s.affinity s.sb ≤
    2*(s.R.mean s.sa*s.q.mean s.sb) + (s.Da+s.Db)/48 := by
  have pt (i : Bag Y m) : 2*(s.sa i*bar s.sb i) ≤
      2*(s.sa i*s.q.mean s.sb) + (s.sa i-1)^2/48 +
      48*(bar s.sb i-s.q.mean s.sb)^2 + 2*(bar s.sb i-s.q.mean s.sb) := by
    linarith only [sq_nonneg (s.sa i-1-48*(bar s.sb i-s.q.mean s.sb))]
  have k := s.R.mono pt
  rw [Prob.mean_mul,Prob.mean_add,Prob.mean_add,Prob.mean_add,Prob.mean_mul,
    Prob.mul_mean,Prob.div_mean,Prob.mean_mul,Prob.mean_mul,Prob.mean_sub,s.avg] at k
  have v : s.R.mean (fun i => (bar s.sb i-s.q.mean s.sb)^2) = s.q.variance s.sb/size m := by
    have e := bag_var m s.q s.sb
    rw [Prob.variance,mean_bar] at e
    exact e
  rw [v,Prob.const] at k
  have b : s.q.variance s.sb/size m ≤ s.Db/2304 :=
    div_le_div₀ (s.q.mean_nn fun _ => sq_nonneg _) (s.q.var_le s.sb 1) (by norm_num) s.big
  unfold affinity Da Db
  unfold Db at b
  linarith only [k,b]

theorem joint_control : s.Da ≤ 24/23*s.D ∧ s.Db ≤ 24/23*s.D := by
  have a := s.R.mean_sq s.sa
  have b := s.q.mean_sq s.sb
  rw [s.sa_sq] at a
  rw [s.sb_sq] at b
  have p : 0 ≤ s.R.mean s.sa := s.R.mean_nn fun _ => sqrt_nonneg _
  have q : 0 ≤ s.q.mean s.sb := s.q.mean_nn fun _ => sqrt_nonneg _
  have x := mul_le_mul_of_nonneg_left (show s.q.mean s.sb ≤ 1 by nlinarith only [b]) p
  have y := mul_le_mul_of_nonneg_right (show s.R.mean s.sa ≤ 1 by nlinarith only [a]) q
  constructor <;> linarith only [x,y,s.raw_control,s.Da_eq,s.Db_eq,s.D_eq]

theorem Da_D : s.Da ≤ 24/23*s.D := s.joint_control.1
theorem Db_D : s.Db ≤ 24/23*s.D := s.joint_control.2

def score (j : Y) := s.sb j * (1+√(s.x j))

theorem score_mean : (s.q.mean s.score)^2 ≤ (1+√s.v)^2-2*s.X := by
  have h := s.q.cauchy s.sb (fun j => 1+√(s.x j))
  rw [s.sb_sq,one_mul] at h
  apply h.trans
  simp only [add_sq,one_pow,Prob.mean_add,Prob.const,Prob.mean_mul,s.q.mean_sqrt_sq s.x0]
  change 1 + 2 * 1 * _ + s.v ≤ _ + _ + (√s.v)^2 - 2*s.X
  rw [sq_sqrt s.v0,X]
  exact le_of_eq (by ring)

private theorem score_scalar {u x v : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (u*(1+x)-(1+v))^2 ≤ 8*(u-1)^2 + 2*(x-v)^2 := by
  have e : (1+x)^2 ≤ 4 := by nlinarith only [h0,h1]
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (u-1)),
    sq_nonneg ((u-1)*(1+x)-(x-v))]

theorem score_var : s.q.variance s.score ≤ 32*s.D + 4*s.X := by
  have h : s.q.mean (fun j => (s.score j-(1+√s.v))^2) ≤
      s.q.mean (fun j => 8*(s.sb j-1)^2+2*(√(s.x j)-√s.v)^2) :=
    s.q.mono fun j => score_scalar (sqrt_nonneg _) (s.sqrt_x1 j)
  rw [Prob.mean_add,Prob.mean_mul,Prob.mean_mul] at h
  apply (s.q.var_le s.score (1+√s.v)).trans
  have d := s.Db_D
  unfold Db at d
  linarith only [h,d,s.X_bound,s.D0]

theorem affinity_sq : (s.affinity s.score)^2 ≤ (1+√s.v)^2-49/25*s.X+s.D/50 := by
  have h := s.R.cauchy s.sa (bar s.score)
  rw [s.sa_sq,one_mul,R,bag_second] at h
  have e : s.q.variance s.score/size m ≤ (32*s.D+4*s.X)/2304 :=
    div_le_div₀ (by linarith only [s.D0,s.X0]) s.score_var (by norm_num) s.big
  apply h.trans
  linarith only [e,s.score_mean,s.X0,s.D0]

private theorem bend_scalar {A D X W : ℝ} (lo : 1 ≤ A) (hi : A ≤ 2)
    (hD : 0 ≤ D) (hX : 0 ≤ X) (sq : W^2 ≤ A^2-49/25*X+D/50) :
    W ≤ A - 49/100*X + D/100 := by
  apply le_of_mul_le_mul_left _ (show 0 < A by linarith)
  linarith only [sq,sq_nonneg (W-A),mul_le_mul_of_nonneg_right hi hX,
    mul_le_mul_of_nonneg_right lo hD]

theorem bend : s.affinity s.score ≤ 1+√s.v - 49/100*s.X + s.D/100 :=
  bend_scalar (le_add_of_nonneg_right (sqrt_nonneg _))
    (by linarith only [s.sqrt_v1]) s.D0 s.X0 s.affinity_sq

theorem curvature : s.E (fun i j => s.sa i*s.sb j*(2+√(s.x j))) ≤
    2+√s.v-49/100*(s.D+s.X) := by
  have e : s.E (fun i j => s.sa i*s.sb j*(2+√(s.x j))) =
      s.affinity s.sb + s.affinity s.score := by
    rw [affinity,affinity,← s.E_prod,← s.E_prod,← s.E_add]
    congr 1
    funext i j
    rw [score]
    ring
  rw [e]
  linarith only [s.D_eq,s.bend]

end
end Credit.Frame

namespace Credit.Frame
noncomputable section
open Finset Real

def excess (a b t : ℝ) := max 0 (a*t-b)
def kept (a b t : ℝ) := if a ≤ 4 then excess a b t else 0
def penalty (a : ℝ) := min 1 ((√a-1)^2)

theorem excess_nn (a b t : ℝ) : 0 ≤ excess a b t := le_max_left _ _
theorem kept_nn (a b t : ℝ) : 0 ≤ kept a b t := by
  unfold kept
  split
  · exact excess_nn _ _ _
  · exact le_rfl
theorem penalty_nn (a : ℝ) : 0 ≤ penalty a := le_min (by norm_num) (by positivity)
theorem penalty_one (a : ℝ) : penalty a ≤ 1 := min_le_left _ _

private theorem positive_square {A B : ℝ} (hb : 0 ≤ B) :
    (max 0 (A-B))^2 ≤ max 0 (A^2-B^2) := by
  rcases le_total B A with h|h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right h hb,le_max_right 0 (A^2-B^2)]
  · rw [max_eq_left (sub_nonpos.mpr h)]
    simp

private theorem sum3 {u v x y z : ℝ} (h : u ≤ x+y+z) (e : v = max 0 u) :
    v^2 ≤ 11/5*(x^2+z^2)+11*y^2 := by
  rcases le_total 0 u with a|a
  · rw [e,max_eq_right a]
    apply (pow_le_pow_left₀ a h 2).trans
    linarith only [sq_nonneg (x-5*y),sq_nonneg (x-z),sq_nonneg (z-5*y)]
  · rw [e,max_eq_left a]
    nlinarith only [sq_nonneg x,sq_nonneg y,sq_nonneg z]

private theorem reserve_excess {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (max 0 (√t-1))^2 ≤ 11/5*((√b-1)^2+penalty a*t)+11*kept a b t := by
  rcases le_or_gt a 4 with k|k
  · have p : penalty a = (√a-1)^2 := by
      apply min_eq_right
      have w : √a ≤ 2 := by nlinarith only [sq_sqrt ha,k]
      nlinarith only [w,sqrt_nonneg a]
    have e : √t-1 ≤ (√b-1) + max 0 (√a*√t-√b) + (1-√a)*√t := by
      linarith only [le_max_right 0 (√a*√t-√b)]
    have h := sum3 e rfl
    have g := positive_square (A := √a*√t) (sqrt_nonneg b)
    rw [mul_pow,sq_sqrt ha,sq_sqrt ht,sq_sqrt hb] at g
    rw [mul_pow,sq_sqrt ht] at h
    rw [p,kept,ite_eq_left k,excess]
    linarith only [g,h]
  · have p : penalty a = 1 := by
      apply min_eq_left
      have w : 2 ≤ √a := by nlinarith only [sq_sqrt ha,k,sqrt_nonneg a]
      nlinarith only [w]
    have h : max 0 (√t-1) ≤ √t := max_le (sqrt_nonneg _) (by linarith)
    have e := pow_le_pow_left₀ (le_max_left _ _) h 2
    rw [sq_sqrt ht] at e
    rw [p]
    linarith only [e,ht,sq_nonneg (√b-1),kept_nn a b t]

private theorem weight_excess {s Δ : ℝ} (r : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ Δ) (hb : Δ ≤ 1-s) :
    s*((2+r)^2*Δ^2) ≤ 4*Δ^2+s*r^2 := by
  have h : s ≤ 1 := by linarith only [ha,hb]
  rcases h.eq_or_lt with e|e
  · have b : Δ = 0 := by linarith only [e,ha,hb]
    rw [b,e]
    linarith only [sq_nonneg r]
  have t : Δ^2 ≤ 1-s := by nlinarith only [hs,ha,hb]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  linarith only [sq_nonneg ((2*(1-s)-s*r)*Δ),
    mul_le_mul_of_nonneg_left t (mul_nonneg hs (sq_nonneg r))]

private theorem reserve_scale {x v T : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hx1 : x ≤ 1)
    (hv1 : v ≤ 1) (hT : 0 < T) (z : T*v ≤ 1) :
    √v*(T*(x-v)^2) ≤ 4*(√x-√v)^2 + √v*(max 0 (√(T*x)-1))^2 := by
  have hi : √(T*v) ≤ 1 := by simpa using sqrt_le_sqrt z
  have i : T*(x-v)^2 = (√(T*x)+√(T*v))^2*(√x-√v)^2 := by
    rw [sqrt_mul hT.le,sqrt_mul hT.le,← mul_add,mul_pow,sq_sqrt hT.le,mul_assoc,← mul_pow,
      show (√x+√v)*(√x-√v)=x-v by linarith only [sq_sqrt hx,sq_sqrt hv]]
  rw [i]
  rcases le_or_gt (√(T*x)) 1 with k|k
  · have h : (√(T*x)+√(T*v))^2 ≤ 4 := by
      nlinarith only [hi,k,sqrt_nonneg (T*x),sqrt_nonneg (T*v)]
    have b : √v ≤ 1 := by simpa using sqrt_le_sqrt hv1
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (sq_nonneg _) b).trans h) (sq_nonneg _)
  have l : v ≤ x := le_of_mul_le_mul_left (by
    nlinarith only [z,k,sq_sqrt (mul_nonneg hT.le hx)]) hT
  have j : √x ≤ 1 := by simpa using sqrt_le_sqrt hx1
  have g : √(T*x)+√(T*v) ≤ 2+max 0 (√(T*x)-1) := by
    linarith only [hi,le_max_right 0 (√(T*x)-1)]
  apply le_trans _ (weight_excess _ (sqrt_nonneg v) (sub_nonneg.mpr (sqrt_le_sqrt l))
    (sub_le_sub j le_rfl))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) g 2) (sq_nonneg _))
    (sqrt_nonneg _)

theorem reserve_scalar {a b x v T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hv : 0 ≤ v) (hx1 : x ≤ 1) (hv1 : v ≤ 1) (hT : 0 < T) (z : T*v ≤ 1) :
    √v*(T*(x-v)^2) ≤ 4*(√x-√v)^2+
      √v*(11/5*((√b-1)^2+penalty a*(T*x))+11*kept a b (T*x)) := by
  exact (reserve_scale hx hv hx1 hv1 hT z).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (reserve_excess ha hb (mul_nonneg hT.le hx)) (sqrt_nonneg _)))

variable {Y : Type} [Fintype Y] {m : ℕ} (s : Frame Y m)

def U := s.E fun i j => kept (s.a i) (s.b j) (s.T*s.x j)
def C (i : Bag Y m) := (select i).mean fun j => excess (s.a i) (s.b j) (s.T*s.x j)
def G (i : Bag Y m) := (select i).mean fun j => kept (s.a i) (s.b j) (s.T*s.x j)

theorem U0 : 0 ≤ s.U :=
  s.R.mean_nn fun _ => Prob.mean_nn _ fun _ => kept_nn _ _ _

theorem C0 (i : Bag Y m) : 0 ≤ s.C i := Prob.mean_nn _ fun _ => excess_nn _ _ _

theorem C_low (i : Bag Y m) : s.a i*(s.z+s.t i)-bar s.b i ≤ s.C i := by
  have h : (select i).mean (fun j => s.a i*(s.T*s.x j)-s.b j) ≤ s.C i :=
    (select i).mono fun j => le_max_right _ _
  rw [Prob.mean_sub,Prob.mean_mul,Prob.mean_mul] at h
  rw [t,add_sub_cancel]
  exact h

theorem penalty_cost : s.E (fun i j => penalty (s.a i)*(s.T*s.x j)) ≤ 9/8*s.Da+s.L/480 := by
  have p (i : Bag Y m) : penalty (s.a i)*(s.T*bar s.x i) ≤
      9/8*(s.sa i-1)^2+2*(s.t i)^2 := by
    have h : penalty (s.a i) ≤ (s.sa i-1)^2 := min_le_right _ _
    have g := penalty_nn (s.a i)
    have id : s.T*bar s.x i = s.z+s.t i := by rw [t]; ring
    rw [id]
    linarith only [h,mul_le_mul_of_nonneg_left s.z1 g,
      mul_le_mul_of_nonneg_left (penalty_one (s.a i)) g,sq_nonneg (penalty (s.a i)-4*s.t i)]
  have w := s.R.mono p
  rw [Prob.mean_add,Prob.mean_mul,Prob.mean_mul,s.t_two] at w
  simp only [E,Prob.mean_mul]
  exact w.trans (by
    unfold Da
    linarith only [mul_le_mul_of_nonneg_right s.δ1 s.L0])

theorem variance_budget : s.L ≤ 5*s.D+9*s.X+12*s.U := by
  rcases s.v0.eq_or_lt with e|e
  · have h := s.Lz
    rw [z,← e,mul_zero] at h
    linarith only [s.D0,s.X0,s.U0,h]
  have h := s.E_mono (fun i j => reserve_scalar (s.a0 i) (s.b0 j) (s.x0 j) s.v0
    (s.x1 j) s.v1 s.T0 s.z1)
  rw [s.E_mul,s.E_mul,s.E_right,s.E_add,s.E_mul,s.E_right,s.E_mul,s.E_add,s.E_mul,
    s.E_add,s.E_right,s.E_mul] at h
  have id : s.q.mean (fun j => (√(s.x j)-√s.v)^2) = 2*√s.v*s.X :=
    s.q.sqrt_diff s.x0
  rw [id] at h
  let H := s.E (fun i j => penalty (s.a i)*(s.T*s.x j))
  change √s.v*s.L ≤ 4*(2*√s.v*s.X)+√s.v*(11/5*(s.Db+H)+11*s.U) at h
  have k : s.L ≤ 8*s.X+11/5*(s.Db+H)+11*s.U := by
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr e)
    linarith only [h]
  have p : H ≤ 9/8*s.Da+s.L/480 := s.penalty_cost
  linarith only [k,s.Db_D,s.Da_D,p,s.X0,s.D0,s.U0]

end
end Credit.Frame

namespace Credit.Frame
noncomputable section
open Finset Real

private theorem young {a d : ℝ} (t : ℝ) (ha : 0 ≤ a) (hi : a ≤ 4) (hd : 0 < d) :
    (a-1)*t ≤ 3/10*d*(√a-1)^2+15/2*t^2/d := by
  have e : (√a+1)^2 ≤ 9 := by nlinarith only [hi,sq_sqrt ha]
  have h := sq_nonneg (3*d*(√a-1) - 5*(√a+1)*t)
  have i : a-1 = (√a-1)*(√a+1) := by linarith only [sq_sqrt ha]
  rw [i]
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add d,mul_div_cancel₀ _ hd.ne']
  linarith only [h,mul_le_mul_of_nonneg_right e (sq_nonneg t)]

private theorem large_density {a d t : ℝ} (ha : 4 < a) (hd : 0 < d) (h : t ≤ d/10) :
    (a-1)*t ≤ 3/10*d*(√a-1)^2 := by
  have h₁ : 0 ≤ a := by linarith
  have h₂ : 2 ≤ √a := by nlinarith only [sqrt_nonneg a,sq_sqrt h₁,ha]
  have h₃ : a-1 ≤ 3*(√a-1)^2 := by nlinarith only [h₂,sq_sqrt h₁]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ a-1 by linarith),
    mul_le_mul_of_nonneg_left h₃ hd.le,hd]

private theorem clip_high {z t r a b C : ℝ} (hz : 0 ≤ z) (hr : 0 < r) (ht : r ≤ t)
    (hc : 0 ≤ C) (he : a*(z+t)-b ≤ C) :
    (a-1)*(t-r)-C ≤ b*(t-r)/(z+t) := by
  have p := hr.trans_le ht
  rw [le_div_iff₀ (by positivity : 0 < z+t)]
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ht),
    mul_nonneg hc (add_nonneg hz hr.le),mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hz p.le)]

private theorem clip_fourth {z t r b W : ℝ} (hz : 0 ≤ z) (hr : 0 < r) (hr' : r ≤ t)
    (hb : 0 ≤ b) (he : b*t^4 ≤ 11/10*W) :
    b*(t-r)/(z+t) ≤ 3/25*W/(r^3*(z+r)) := by
  have ht := hr.trans_le hr'
  have h : (t-r)*r^3 ≤ 27/256*t^4 := by
    linarith only [show 0 ≤ (3*t-4*r)^2*(3*t^2+8*t*r+16*r^2) by positivity]
  have e : b*(t-r)*r^3 ≤ 3/25*W := by
    linarith only [he,mul_le_mul_of_nonneg_left h hb,mul_nonneg hb (pow_nonneg ht.le 4)]
  have k := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hr')) (pow_nonneg hr.le 3)
  rw [div_le_div_iff₀ (by positivity : 0 < z+t) (by positivity : 0 < r^3*(z+r))]
  linarith only [mul_le_mul_of_nonneg_left hr' k,
    mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ z+t)]

variable {Y : Type} [Fintype Y] {m : ℕ} (s : Frame Y m)

def bill (i : Bag Y m) := (s.a i-1)*s.t i-s.C i

theorem point_bill (w : Fin (m+1) → Y) : s.bill (name w) ≤
    3/10*s.d*(s.sa (name w)-1)^2 + 15/2*(s.t (name w))^2/s.d +
    3/25*fourthWeighted s.b s.f w/(s.r^3*(s.z+s.r)) - s.G (name w) := by
  have p : 0 ≤ 15/2*(s.t (name w))^2/s.d :=
    div_nonneg (by positivity) s.d0.le
  have n : 0 ≤ 3/25*fourthWeighted s.b s.f w/(s.r^3*(s.z+s.r)) :=
    div_nonneg (mul_nonneg (by norm_num) (fourthWeighted_nn s.b0 w))
      (mul_nonneg (pow_nonneg s.r0.le _) (add_nonneg s.z0 s.r0.le))
  rw [bill]
  rcases le_or_gt (s.a (name w)) 4 with k|k
  · have h : s.G (name w) = s.C (name w) := by simp only [G,kept,k,ite_true,C]
    rw [h]
    exact sub_le_sub ((young _ (s.a0 (name w)) k s.d0).trans (le_add_of_nonneg_right n)) le_rfl
  have h : s.G (name w) = 0 := by simp only [G,kept,k.not_ge,ite_false,Prob.const]
  rw [h,sub_zero]
  rcases le_total (s.t (name w)) s.r with g|g
  · have u := large_density k s.d0 g
    change _ ≤ 3/10*s.d*(s.sa (name w)-1)^2 at u
    linarith only [u,p,n,s.C0 (name w)]
  · have a := clip_high s.z0 s.r0 g (s.C0 (name w)) (s.C_low (name w))
    have b := weighted_point s.b0 w (s.f_sum w) g s.r0
      (fun j => (s.f_bound j).trans s.δr)
    have c := clip_fourth s.z0 s.r0 g ((select (name w)).mean_nn s.b0) b
    have u := large_density k s.d0 (show s.r ≤ s.d/10 from le_refl _)
    change _ ≤ 3/10*s.d*(s.sa (name w)-1)^2 at u
    linarith only [a.trans c,u,p]

theorem mean_bill : s.R.mean s.bill ≤ 3/10*s.d*s.Da + 15/2*(s.δ*s.L)/s.d +
    3/25*(3*s.δ^2*s.L*(s.z+s.r))/(s.r^3*(s.z+s.r)) - s.U := by
  have w := (s.q.iid (m+1)).mono s.point_bill
  rw [Prob.mean_sub,Prob.mean_add,Prob.mean_add,Prob.mean_mul,Prob.div_mean,Prob.mean_mul,
    Prob.div_mean,Prob.mean_mul] at w
  have h (g : Bag Y m → ℝ) : (s.q.iid (m+1)).mean (fun w => g (name w)) = s.R.mean g :=
    (Prob.push_mean _ _ _).symm
  rw [h s.bill,h (fun i => (s.sa i - 1)^2),h (fun i => (s.t i)^2),h s.G,s.t_two] at w
  apply w.trans
  refine sub_le_sub ?_ le_rfl
  refine add_le_add le_rfl ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s.weighted_bound (by norm_num))
    (mul_nonneg (pow_nonneg s.r0.le _) (add_nonneg s.z0 s.r0.le))

private theorem bill_numerics {d L z : ℝ} (hd : 0 < d) (hl : 0 ≤ L) (hz : 0 ≤ z) :
    15/2*(d^2/16^2*L)/d +
    3/25*(3*(d^2/16^2)^2*L*(z+d/10))/((d/10)^3*(z+d/10)) ≤ 7/200*d*L := by
  have h : 0 < z+d/10 := by positivity
  field_simp
  linarith only [hl,mul_nonneg hd.le hl]

theorem covariance : s.R.mean s.bill ≤ s.d*(49/100*(s.D+s.X)) := by
  have a := bill_numerics s.d0 s.L0 s.z0
  rw [← s.δ_eq] at a
  change 15/2*(s.δ*s.L)/s.d + 3/25*(3*s.δ^2*s.L*(s.z+s.r))/(s.r^3*(s.z+s.r)) ≤ _ at a
  linarith only [s.mean_bill,a,mul_le_mul_of_nonneg_left s.variance_budget s.d0.le,
    mul_le_mul_of_nonneg_left s.Da_D s.d0.le,mul_nonneg s.d0.le s.D0,
    mul_nonneg s.d0.le s.X0,mul_le_mul_of_nonneg_right s.d1 s.U0,s.U0]

end
end Credit.Frame

namespace Credit
noncomputable section
open Finset Real

def gate (m : ℕ) (v u w : ℝ) :=
  min u (w*v + 16*√(u*w/size m)*(2+√v))

theorem gate_scale (m : ℕ) (v u w : ℝ) {c : ℝ} (h : 0 ≤ c) :
    gate m v (c*u) (c*w) = c*gate m v u w := by
  rw [gate,gate,mul_min_of_nonneg _ _ h]
  have e : c*u*(c*w)/size m = c^2*(u*w/size m) := by ring
  rw [e,sqrt_mul (sq_nonneg c),sqrt_sq h]
  congr 1
  ring

theorem gate_cap (m : ℕ) (v u w : ℝ) : gate m v u w ≤ u :=
  min_le_left _ _

theorem gate_end (m : ℕ) {v u w : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (hu : 0 ≤ u) :
    min u w * v ≤ gate m v u w := by
  apply le_min
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hv).trans
      (mul_le_of_le_one_right hu hv')
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hv).trans
      (le_add_of_nonneg_right (by positivity))

namespace Frame
variable {Y : Type} [Fintype Y] {m : ℕ} (s : Frame Y m)

theorem line : s.E (fun i j => s.a i*(s.T*s.x j)-excess (s.a i) (s.b j) (s.T*s.x j))
    = s.z + s.R.mean s.bill := by
  have eq : s.E (fun i j => s.a i*(s.T*s.x j)-excess (s.a i) (s.b j) (s.T*s.x j))
      = s.R.mean (fun i => s.a i*s.z+s.t i+s.bill i) := by
    apply s.R.congr
    intro i
    rw [Prob.mean_sub,Prob.mean_mul,Prob.mean_mul,bill,t]
    unfold bar C
    ring
  rw [eq,Prob.mean_add,Prob.mean_add,Prob.mul_mean,s.mean_a,s.t_zero]
  ring

private theorem min_excess (a b t : ℝ) {c : ℝ} (h : 0 ≤ c) :
    min b (a*t+c) ≤ a*t-excess a b t+c := by
  unfold excess
  rcases le_total 0 (a*t-b) with e|e
  · rw [max_eq_right e]
    linarith only [h,min_le_left b (a*t+c)]
  · rw [max_eq_left e,sub_zero]
    exact min_le_right _ _

theorem component (i : Bag Y m) (j : Y) :
    gate m (s.x j) (s.b j) (s.a i*s.T) ≤
      s.a i*(s.T*s.x j)-excess (s.a i) (s.b j) (s.T*s.x j) +
        s.d*(s.sa i*s.sb j*(2+√(s.x j))) := by
  have h : s.b j*(s.a i*s.T)/size m = s.a i*(s.b j*s.δ) := by rw [δ]; ring
  rw [gate,h,sqrt_mul (s.a0 _),sqrt_mul (s.b0 _),mul_assoc]
  have e : 16*(√(s.a i)*(√(s.b j)*√s.δ))*(2+√(s.x j)) =
      s.d*(s.sa i*s.sb j*(2+√(s.x j))) := by
    rw [sa,sb,d]
    ring
  rw [e]
  apply min_excess
  unfold sa sb d
  positivity

theorem normalized :
    s.E (fun i j => gate m (s.x j) (s.b j) (s.a i*s.T)) ≤ gate m s.v 1 s.T := by
  apply (s.E_mono s.component).trans
  rw [s.E_add,s.line,s.E_mul,gate,one_mul]
  change _ ≤ min 1 (s.z+s.d*(2+√s.v))
  rw [min_eq_right s.small.le]

  linarith only [s.covariance,mul_le_mul_of_nonneg_left s.curvature s.d0.le]

end Frame
end
end Credit

namespace Credit
noncomputable section
open Finset Real

theorem Prob.ratio {Γ : Type} [Fintype Γ] (U V : Prob Γ) (h : ∀ i, 0 < V.p i) :
    V.mean (fun i => U.p i / V.p i) = 1 := by
  simp only [mean,cost,fun i => mul_div_cancel₀ (U.p i) (h i).ne',U.sum]

theorem Prob.push_pos {Γ Λ : Type} [Fintype Γ] [Fintype Λ] (U : Prob Γ)
    (g : Γ → Λ) (h : ∀ i, 0 < U.p i) (onto : Function.Surjective g) (l : Λ) :
    0 < (U.push g).p l := by
  classical
  obtain ⟨i,rfl⟩ := onto l
  unfold push
  apply lt_of_lt_of_le _ (single_le_sum (a := i) _ (mem_univ i))
  · simpa only [ite_true] using h i
  · intro j _
    split
    · exact U.nn _
    · exact le_rfl

variable {Y : Type} [Fintype Y] {m : ℕ}

theorem bag_positive (q : Prob Y) (h : ∀ y, 0 < q.p y) (i : Bag Y m) :
    0 < (bagLaw m q).p i :=
  (q.iid (m+1)).push_pos name (fun z => prod_pos (s := univ) fun i _ => h (z i)) Set.rangeFactorization_surjective i

def nextGate (p q : Prob Y) (V : Prob (Bag Y m)) (x : Y → ℝ) (u w : ℝ) :=
  ∑ i : Bag Y m, ∑ j : Y, gate m (x j) (u*(p.p j*(insertLaw m q j).p i))
    (w*(V.p i*(select i).p j))

theorem nextGate_cap (p q : Prob Y) (V : Prob (Bag Y m)) (x : Y → ℝ) (u w : ℝ) :
    nextGate p q V x u w ≤ u := by
  apply le_trans (sum_le_sum (s := univ) (fun _ _ => sum_le_sum (s := univ)
    (fun _ _ => gate_cap _ _ _ _)))
  rw [sum_comm]
  simp only [← mul_sum,Prob.sum,mul_one]
  exact le_rfl

theorem nextGate_scale (p q : Prob Y) (V : Prob (Bag Y m)) (x : Y → ℝ) (u w : ℝ)
    {c : ℝ} (h : 0 ≤ c) :
    nextGate p q V x (c*u) (c*w) = c*nextGate p q V x u w := by
  simp only [nextGate,mul_assoc,gate_scale _ _ _ _ h,mul_sum]

theorem nextGate_positive {p q : Prob Y} {V : Prob (Bag Y m)} {x : Y → ℝ} {T : ℝ}
    (big : 2304 ≤ size m) (h : ∀ y, 0 < q.p y) (hx : ∀ y, 0 ≤ x y ∧ x y ≤ 1)
    (hT : 0 < T) : nextGate p q V x 1 T ≤ gate m (q.mean x) 1 T := by
  by_cases k : T*q.mean x + 16*√(T/size m)*(2+√(q.mean x)) < 1
  · let s : Frame Y m :=
      ⟨q,fun i => V.p i/(bagLaw m q).p i,fun j => p.p j/q.p j,x,T,
       fun i => div_nonneg (V.nn i) (Prob.nn _ _),fun j => div_nonneg (p.nn j) (q.nn j),
       fun j => (hx j).1,fun j => (hx j).2,V.ratio _ (bag_positive q h),p.ratio _ h,hT,big,k⟩
    apply le_trans _ s.normalized
    change nextGate p q V x 1 T ≤ (bagLaw m q).mean (fun i =>
      (select i).mean fun j => gate m (x j) (p.p j/q.p j) (V.p i/(bagLaw m q).p i*T))
    simp only [nextGate,Prob.mean,cost,mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc ((bagLaw m q).p i),← gate_scale _ _ _ _ (mul_nonneg ((bagLaw m q).nn i) ((select i).nn j))]
    congr 1
    · rw [← bag_identity q i j,one_mul,mul_right_comm (q.p j),mul_div_cancel₀ _ (h j).ne']
    · have g := bag_positive q h i
      field_simp
  · rw [gate,one_mul,min_eq_left (not_lt.mp k)]
    exact nextGate_cap _ _ _ _ _ _

end
end Credit

namespace Credit
noncomputable section
open Finset Real

private def attenuate (t : ℝ) := min 1 (max t 0)
private theorem attenuate_cont : Continuous attenuate :=
  continuous_const.min (continuous_id.max continuous_const)
private theorem attenuate_one (t : ℝ) : attenuate t ≤ 1 := min_le_left _ _
private theorem attenuate_nn (t : ℝ) : 0 ≤ attenuate t :=
  le_min zero_le_one (le_max_right _ _)

variable {Y : Type} [Fintype Y] {m : ℕ}

private def smooth [Nonempty Y] (q : Prob Y) (t : ℝ) : Prob Y where
  p y := (1-attenuate t)*q.p y + attenuate t*(Prob.uniform Y).p y
  nn y := add_nonneg (mul_nonneg (sub_nonneg.mpr (attenuate_one t)) (q.nn _))
    (mul_nonneg (attenuate_nn t) (Prob.nn _ _))
  sum := by rw [sum_add_distrib,← mul_sum,← mul_sum,q.sum,Prob.sum]; ring

private theorem smooth_pos [Nonempty Y] (q : Prob Y) {t : ℝ} (ht : 0 < t) (y : Y) :
    0 < (smooth q t).p y := by
  have h : 0 < attenuate t := lt_min zero_lt_one (lt_max_of_lt_left ht)
  have p : 0 < (Prob.uniform Y).p y := by
    unfold Prob.uniform
    positivity
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (attenuate_one t)) (q.nn _)) (mul_pos h p)

private theorem smooth_zero [Nonempty Y] (q : Prob Y) : smooth q 0 = q := by
  ext i
  simp [smooth,attenuate]

private theorem smooth_cont [Nonempty Y] (q : Prob Y) (y : Y) :
    Continuous (fun t => (smooth q t).p y) :=
  ((continuous_const.sub attenuate_cont).mul continuous_const).add
    (attenuate_cont.mul continuous_const)

theorem continuous_gate (m : ℕ) {v u w : ℝ → ℝ}
    (hv : Continuous v) (hu : Continuous u) (hw : Continuous w) :
    Continuous fun t => gate m (v t) (u t) (w t) :=
  hu.min ((hw.mul hv).add ((continuous_const.mul ((hu.mul hw).div_const _).sqrt).mul
    (continuous_const.add hv.sqrt)))

theorem continuous_insert {q : ℝ → Prob Y} (h : ∀ y, Continuous fun t => (q t).p y)
    (j : Y) (i : Bag Y m) : Continuous (fun t => (insertLaw m (q t) j).p i) := by
  classical
  simp only [insertLaw,Prob.push,Prob.iid]
  apply continuous_finsetSum
  intro w _
  split
  · exact continuous_finsetProd _ (fun k _ => h (w k))
  · exact continuous_const

theorem unit_step [Nonempty Y] {p q : Prob Y} {V : Prob (Bag Y m)} {x : Y → ℝ} {T : ℝ}
    (big : 2304 ≤ size m) (hx : ∀ y, 0 ≤ x y ∧ x y ≤ 1) (hT : 0 < T) :
    nextGate p q V x 1 T ≤ gate m (q.mean x) 1 T := by
  have h₁ : Continuous fun t => nextGate p (smooth q t) V x 1 T := by
    unfold nextGate
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact continuous_gate _ continuous_const (continuous_const.mul (continuous_const.mul
      (continuous_insert (smooth_cont q) j i))) continuous_const
  have h₂ : Continuous fun t => gate m ((smooth q t).mean x) 1 T := by
    apply continuous_gate _ _ continuous_const continuous_const
    exact continuous_finsetSum _ (fun j _ => (smooth_cont q j).mul continuous_const)
  have a : 0 ∈ closure (Set.Ioi (0:ℝ)) := by rw [closure_Ioi]; exact (le_refl (0:ℝ))
  have b : Set.Ioi (0:ℝ) ⊆ {t | nextGate p (smooth q t) V x 1 T ≤
      gate m ((smooth q t).mean x) 1 T} :=
    fun _ h => nextGate_positive big (smooth_pos q h) hx hT
  have c := closure_minimal b (isClosed_le h₁ h₂) a
  simpa only [Set.mem_ofPred_eq,smooth_zero] using c

theorem gate_step [Nonempty Y] {p q : Prob Y} {V : Prob (Bag Y m)} {x : Y → ℝ} {u w : ℝ}
    (big : 2304 ≤ size m) (hx : ∀ y, 0 ≤ x y ∧ x y ≤ 1) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    nextGate p q V x u w ≤ gate m (q.mean x) u w := by
  rcases hu.eq_or_lt with h|hu'
  · rw [← h]
    apply (nextGate_cap p q V x 0 w).trans
    apply le_min le_rfl
    exact add_nonneg (mul_nonneg hw (q.mean_bound hx).1) (by positivity)
  rcases hw.eq_or_lt with h|hw'
  · rw [← h]
    have a : ∀ (v u : ℝ), 0 ≤ u → gate m v u 0 = 0 := by
      intro v u h
      simp [gate,min_eq_right h]
    have b := fun i j => a (x j) _ (mul_nonneg hu
      (mul_nonneg (p.nn j) ((insertLaw m q j).nn i)))
    simp only [nextGate,zero_mul,b,a _ _ hu,sum_const_zero,le_refl]
  have h := mul_le_mul_of_nonneg_left (unit_step (p := p) (q := q) (V := V)
    big hx (div_pos hw' hu')) hu
  rw [← nextGate_scale _ _ _ _ _ _ hu,← gate_scale _ _ _ _ hu,mul_one,
    mul_div_cancel₀ _ hu'.ne'] at h
  exact h

end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {m n : ℕ}

def record : {n : ℕ} → Logs Y m n → Path Y n
  | 0,_ => ()
  | _+1,z => (Prod.fst (Prod.snd z),record (Prod.snd (Prod.snd z)))

theorem record_mean (m : ℕ) (P Q : Kernel Y n) (f : Path Y n → ℝ) :
    (observe m P Q).mean (fun z => f (record z)) = P.law.mean f := by
  induction n with
  | zero =>
    rw [Prob.mean,Prob.mean,cost,cost,sum_end,sum_path_end]
    rfl
  | succ n ih =>
    rw [observe_step,step_mean,Kernel.mean_step]
    apply P.row.congr
    intro j
    change (insertLaw m Q.row j).mean (fun _ =>
      (observe m (P.next j) (Q.next j)).mean (fun z => f (j,record z))) = _
    rw [Prob.const]
    exact ih (P.next j) (Q.next j) (fun z => f (j,z))

def tested (U V : Prob (Logs Y m n)) (f : Path Y n → ℝ) (u w : ℝ) :=
  ∑ z, min (u*U.p z) (w*V.p z) * f (record z)

theorem tested_step (p q : Prob Y) (A : Prob (Bag Y m)) (U : Y → Prob (Logs Y m n))
    (V : Bag Y m → Y → Prob (Logs Y m n)) (f : Path Y (n+1) → ℝ) (u w : ℝ) :
    tested (step p q U) (splice select A V) f u w =
    ∑ i, ∑ j, tested (U j) (V i j) (fun z => f (j,z))
      (u*(p.p j*(insertLaw m q j).p i)) (w*(A.p i*(select i).p j)) := by
  rw [tested,sum_trace]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro z _
  change min (u*cell (step p q U).p i j z) (w*cell (splice select A V).p i j z) *
    f (j,record z) = _
  rw [step_cell,splice_cell]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem tested_bound [Nonempty Y] (big : 2304 ≤ size m) (P Q : Kernel Y n)
    {V : Prob (Logs Y m n)} (h : Generated select V) {f : Path Y n → ℝ}
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    tested (observe m P Q) V f u w ≤ gate m (Q.law.mean f) u w := by
  induction n generalizing u w with
  | zero =>
    have e := V.sum
    rw [sum_end] at e
    rw [tested,sum_end,e,mul_one,Prob.mean,cost,sum_path_end]
    change min (u*1) w * f () ≤ gate m (1*f ()) u w
    rw [mul_one,one_mul]
    exact gate_end _ (hf ()).1 (hf ()).2 hu
  | succ n ih =>
    obtain ⟨A,W,g,e⟩ := h
    rw [Prob.ext e,observe_step,tested_step,Kernel.mean_step]
    let x := fun j => (Q.next j).law.mean (fun z => f (j,z))
    have hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1 :=
      fun j => (Q.next j).law.mean_bound (fun z => hf (j,z))
    apply le_trans _ (gate_step (p := P.row) (q := Q.row) (V := A) big hx hu hw)
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact ih (P.next j) (Q.next j) (g i j) (fun z => hf (j,z))
      (mul_nonneg hu (mul_nonneg (P.row.nn j) (Prob.nn _ _)))
      (mul_nonneg hw (mul_nonneg (A.nn i) ((select i).nn j)))

theorem tested_lower (P Q : Kernel Y n) (V : Prob (Logs Y m n))
    {f : Path Y n → ℝ} (hf : ∀ z, f z ≤ 1) :
    P.law.mean f - (observe m P Q).tv V ≤ tested (observe m P Q) V f 1 1 := by
  let U := observe m P Q
  have pt (z : Logs Y m n) :
      U.p z * f (record z) - (U.p z - min (U.p z) (V.p z)) ≤
      min (U.p z) (V.p z) * f (record z) := by
    linarith only [mul_le_mul_of_nonneg_left (hf (record z))
      (sub_nonneg.mpr (min_le_left (U.p z) (V.p z)))]
  have a := sum_le_sum (s := univ) (fun z _ => pt z)
  rw [sum_sub_distrib,sum_sub_distrib,U.sum] at a
  rw [← record_mean m P Q f]
  simp only [tested,one_mul]
  exact a

theorem distance [Nonempty Y] (P Q : Kernel Y n) {V : Prob (Logs Y m n)}
    (h : Generated select V) :
    P.law.tv Q.law - (observe m P Q).tv V ≤ 48 / √(size m) := by
  have hp : 0 < √(size m) := sqrt_pos.mpr (size_pos m)
  by_cases big : 2304 ≤ size m
  · obtain ⟨f,hf,eq,_⟩ := P.law.best_test Q.law
    have hx : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => ⟨hf.1 z,hf.2 z⟩
    have g := tested_bound big P Q h hx zero_le_one zero_le_one
    have a := (tested_lower P Q V (f := f) (fun z => (hx z).2)).trans g
    rw [show 48 / √(size m) = 48*(1 / √(size m)) by ring]
    rw [gate,one_mul,one_mul,sqrt_div zero_le_one,sqrt_one] at a
    have b : √(Q.law.mean f) ≤ 1 := by simpa using sqrt_le_sqrt (Q.law.mean_bound hx).2
    have k := a.trans (min_le_right _ _)
    linarith only [k,eq,mul_le_mul_of_nonneg_left b (one_div_nonneg.mpr hp.le)]
  · have b : √(size m) ≤ 48 := by nlinarith only [sq_sqrt (size_pos m).le,big]
    have e : 1 ≤ 48 / √(size m) := by
      rw [le_div_iff₀ hp]
      linarith
    exact (sub_le_self _ ((observe m P Q).tv_nn V)).trans ((P.law.tv_one _).trans e)

theorem certificate [Nonempty Y] (m : ℕ) (P Q : Kernel Y n) :
    ∃ c : ℝ, Certified select (observe m P Q) c ∧ 0 ≤ c ∧ c ≤ P.law.tv Q.law ∧
      P.law.tv Q.law - c ≤ 48 / √(size m) ∧
      IsLeast {d | ∃ V : Prob (Logs Y m n), Generated select V ∧
        d = (observe m P Q).tv V} c := by
  obtain ⟨V,g,h,u,least⟩ := physical_dual m P Q
  exact ⟨_,h,Prob.tv_nn _ _,u,distance P Q g,⟨V,g,rfl⟩,
    by rintro _ ⟨W,w,rfl⟩; exact least W w⟩

end
end Credit

namespace Credit.Binary
noncomputable section
open Finset Real
variable {m : ℕ}

def q := Prob.uniform Bool
def sign (j : Bool) : ℝ := if j then 1 else -1
def X (i : Bag Bool m) := (select i).p true
def S (i : Bag Bool m) := bar sign i
def err (m : ℕ) := (bagLaw m q).mean (fun i => |X i - 1/2|)

theorem half (j : Bool) : q.p j = 1/2 := by simp [q,Prob.uniform]
theorem sign_zero : q.mean sign = 0 := by simp [Prob.mean,cost,half,sign]
theorem sign_two : q.mean (fun j => (sign j)^2) = 1 := by
  apply Eq.trans _ (q.const 1)
  exact q.congr fun j => by cases j <;> norm_num [sign]
theorem sign_four : q.mean (fun j => (sign j)^4) = 1 := by
  apply Eq.trans _ (q.const 1)
  exact q.congr fun j => by cases j <;> norm_num [sign]

theorem sign_eq (i : Bag Bool m) : S i = 2*(X i-1/2) := by
  have h := (select i).sum
  simp only [Fintype.sum_bool] at h
  simp [S,bar,Prob.mean,cost,sign,X]
  linarith

theorem X_mean (m : ℕ) : (bagLaw m q).mean X = 1/2 := by
  have h := mean_bar m q (fun j => if j then 1 else 0)
  simpa [bar,Prob.mean,cost,half,X] using h

def flip (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun w := fun j => !(w j)
  invFun w := fun j => !(w j)
  left_inv w := by ext; simp
  right_inv w := by ext; simp

theorem X_flip (w : Fin (m+1) → Bool) : X (name (flip _ w)) = 1-X (name w) := by
  have e : S (name (flip _ w)) = -S (name w) := by
    rw [S,S,bar_name,bar_name,← neg_div]
    congr 1
    rw [Prob.blockSum,Prob.blockSum,← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => by cases h : w i <;> simp [flip,h,sign])
  rw [sign_eq,sign_eq] at e
  linarith

theorem X_symmetric (m : ℕ) (f : ℝ → ℝ) :
    (bagLaw m q).mean (fun i => f (1-X i)) = (bagLaw m q).mean (fun i => f (X i)) := by
  rw [bagLaw,Prob.push_mean,Prob.push_mean]
  apply Fintype.sum_equiv (flip _)
  intro w
  simp only [Prob.iid,half,X_flip]

theorem median (m : ℕ) (a : ℝ) : err m ≤ (bagLaw m q).mean (fun i => |X i-a|) := by
  have point (i : Bag Bool m) : 2*|X i-1/2| ≤ |X i-a|+|(1-X i)-a| := by
    have h := abs_sub (X i-a) (1-X i-a)
    have e : X i-a-(1-X i-a) = 2*(X i-1/2) := by ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    exact h
  have h := (bagLaw m q).mono point
  rw [Prob.mean_mul,Prob.mean_add,X_symmetric m (fun x => |x-a|)] at h
  unfold err
  linarith

theorem S_two (m : ℕ) : (bagLaw m q).mean (fun i => (S i)^2) = 1/size m := by
  simpa only [S,sign_two] using bag_sq m q sign_zero

theorem S_four (m : ℕ) : (bagLaw m q).mean (fun i => (S i)^4) ≤ 3/(size m)^2 := by
  have h := bag_fourth m q sign_zero
  rw [sign_four,sign_two] at h
  apply h.trans_le
  have hs := size_pos m
  field_simp
  linarith only [hs]

theorem S_abs (m : ℕ) : (bagLaw m q).mean (fun i => |S i|) = 2*err m := by
  simp only [sign_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),Prob.mean_mul,err]

private theorem abs_moment (x : ℝ) : 3*x^2-x^4 ≤ 2*|x| := by
  have h : 0 ≤ |x| *(|x|-1)^2*(|x|+2) := by positivity
  have e : |x|^4 = x^4 := by rw [show 4=2*2 from rfl,pow_mul,sq_abs,pow_mul]
  linarith only [h,e,sq_abs x]

theorem err_lower (m : ℕ) : 1/(2*√(3*size m)) ≤ err m := by
  let c := √(size m/3)
  have hc : 0 < c := sqrt_pos.mpr (div_pos (size_pos _) (by norm_num))
  have ec : c^2 = size m / 3 := sq_sqrt (div_nonneg (size_pos _).le (by norm_num))
  have h := (bagLaw m q).mono fun i => abs_moment (c*S i)
  simp only [mul_pow,abs_mul,abs_of_pos hc,Prob.mean_sub,Prob.mean_mul,S_two,S_abs] at h
  have k : 3*(c^2*(1/size m)) = 1 := by
    rw [ec]
    have hs := size_pos m
    field_simp
  have w : c^4 * (bagLaw m q).mean (fun i => (S i)^4) ≤ 1/3 := by
    apply (mul_le_mul_of_nonneg_left (S_four m) (pow_nonneg hc.le 4)).trans_eq
    rw [show 4=2*2 from rfl,pow_mul,ec]
    have hs := size_pos m
    field_simp
  have id : √(3*size m) = 3*c := by
    rw [← sqrt_sq (by positivity : 0 ≤ 3*c)]
    congr 1
    rw [mul_pow,ec]
    ring
  rw [id,div_le_iff₀ (by positivity : 0 < 2*(3*c))]
  linarith only [h,k,w]

theorem err_upper (m : ℕ) : err m ≤ 1/(2*√(size m)) := by
  have h := (bagLaw m q).mean_sq fun i => |S i|
  simp only [sq_abs,S_two,S_abs] at h
  have hs := size_pos m
  rw [le_div_iff₀ (by positivity : 0 < 2*√(size m))]
  have g : (err m*(2*√(size m)))^2 ≤ 1 := by
    rw [mul_pow,mul_pow,sq_sqrt hs.le]
    rw [le_div_iff₀ hs] at h
    linarith only [h]
  nlinarith only [g]

end
end Credit.Binary

namespace Credit.Binary
noncomputable section
open Finset Real
variable {m : ℕ}

def P : Kernel Bool 1 := (Prob.point true, fun _ => ())
def Q : Kernel Bool 1 := (q, fun _ => ())
abbrev U (m : ℕ) := observe m P Q
abbrev Account (m : ℕ) := Book (Bag Bool m) Bool 1

theorem total : P.law.tv Q.law = 1/2 := by
  rw [Prob.tv,sum_path]
  simp only [sum_path_end,Kernel.law_step]
  change 1 - ∑ j, min ((Prob.point true).p j*1) (q.p j*1) = 1/2
  norm_num [Prob.point,half]

theorem law (i : Bag Bool m) :
    (insertLaw m q true).p i = (bagLaw m q).p i * (2*X i) := by
  have h := bag_identity q i true
  rw [half] at h
  unfold X
  linarith

theorem evaluate (s : Account m) : (U m).mean s.out =
    (bagLaw m q).mean (fun i => 2*(X i*(s.next i true).start)) := by
  rw [U,observe_step,step_mean]
  change (Prob.point true).mean _ = _
  rw [Prob.mean_point]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [show Q.row=q from rfl,law,Book.out_cell,Prob.mean,cost,sum_end]
  change _ * (1 * (s.next i true).start) = _
  ring

theorem positive (i : Bag Bool m) : 0 ≤ X i := (select i).nn true

theorem feasible (s : Account m) (h : s.Fair select) (l : s.Limited) (i : Bag Bool m) :
    X i*(s.next i true).start ≤ min (X i) s.start := by
  apply le_min
  · exact mul_le_of_le_one_right (positive _) ((l.2 i true).start)
  · apply le_trans _ (h.2 i).1
    rw [Prob.mean,cost,Fintype.sum_bool]
    exact le_add_of_nonneg_right
      (mul_nonneg ((select i).nn false) ((h.2 i).2 false).start)

theorem id_min (m : ℕ) (a : ℝ) :
    (bagLaw m q).mean (fun i => 2*min (X i) a) - a =
      1/2 - (bagLaw m q).mean (fun i => |X i-a|) := by
  have h (i : Bag Bool m) : 2*min (X i) a = X i + a - |X i-a| := by
    rcases le_total (X i) a with e|e
    · rw [min_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)]
      ring
    · rw [min_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)]
      ring
  simp only [h,Prob.mean_sub,Prob.mean_add,X_mean,Prob.const]
  ring

def optimum (m : ℕ) (a : ℝ) : Account m :=
  (a, fun i j => if j then min (X i) a / X i else (0:ℝ))

theorem exact_pay (a : ℝ) (ha : 0 ≤ a) (i : Bag Bool m) :
    X i*(optimum m a |>.next i true |>.start) = min (X i) a := by
  change X i*(min (X i) a/X i) = _
  rcases (positive i).eq_or_lt with h|h
  · rw [← h,zero_mul,min_eq_left ha]
  · exact mul_div_cancel₀ _ h.ne'

theorem admissible (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (optimum m a).Fair select ∧ (optimum m a).Limited := by
  refine ⟨⟨ha,fun i => ⟨?_,?_⟩⟩,ha',?_⟩
  · rw [Prob.mean,cost,Fintype.sum_bool]
    change X i*(optimum m a |>.next i true |>.start) + _*0 ≤ a
    rw [exact_pay _ ha,mul_zero,add_zero]
    exact min_le_right _ _
  · intro j
    cases j
    · exact le_refl (0:ℝ)
    · exact div_nonneg (le_min (positive i) ha) (positive i)
  · intro i j
    cases j
    · exact zero_le_one
    · exact div_le_one_of_le₀ (min_le_left _ a) (positive i)

theorem fixed_gain (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (optimum m a).gain (U m) = 1/2-(bagLaw m q).mean (fun i => |X i-a|) := by
  rw [Book.gain,evaluate,← id_min]
  simp only [exact_pay _ ha]
  rfl

theorem gain_cap (s : Account m) (h : s.Fair select) (l : s.Limited) :
    s.gain (U m) ≤ 1/2-(bagLaw m q).mean (fun i => |X i-s.start|) := by
  rw [Book.gain,evaluate,← id_min]
  exact sub_le_sub ((bagLaw m q).mono fun i =>
    mul_le_mul_of_nonneg_left (feasible s h l i) (by norm_num)) le_rfl

theorem attained (m : ℕ) : Certified select (U m) (1/2-err m) := by
  obtain ⟨V,_,c,_⟩ := finite_dual select (U m)
  obtain ⟨s,h,l,e⟩ := c.1
  have a := gain_cap s h l
  rw [e] at a
  have b := admissible m (a := 1/2) (by norm_num) (by norm_num)
  have d := c.lower b.1 b.2
  rw [fixed_gain _ (by norm_num : (0:ℝ) ≤ 1/2)] at d
  have id : (U m).tv V = 1/2-err m :=
    (a.trans (sub_le_sub le_rfl (median m s.start))).antisymm d
  exact id ▸ c

theorem binary (m : ℕ) :
    ∃ c : ℝ, Certified select (observe m P Q) c ∧ P.law.tv Q.law = 1/2 ∧
      P.law.tv Q.law-c = err m ∧
      1/(2*√(3*size m)) ≤ P.law.tv Q.law-c ∧ P.law.tv Q.law-c ≤ 1/(2*√(size m)) := by
  refine ⟨_,attained m,total,?_⟩
  rw [total,sub_sub_cancel]
  exact ⟨rfl,err_lower m,err_upper m⟩

end
end Credit.Binary

namespace Credit
noncomputable section
open Finset

variable {Y : Type} [Fintype Y]

theorem Prob.zero_support (p : Prob Y) {g : Y → ℝ} (hn : ∀ j, 0 ≤ g j)
    (h : p.mean g ≤ 0) {j : Y} (hj : 0 < p.p j) : g j ≤ 0 := by
  have k : p.p j * g j ≤ p.mean g :=
    single_le_sum (fun i _ => mul_nonneg (p.nn i) (hn i)) (mem_univ j)
  exact nonpos_of_mul_nonpos_right (k.trans h) hj

theorem Prob.fill (p : Prob Y) {g : Y → ℝ} (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1)
    {w : ℝ} (h : p.mean g ≤ w) (hw : w ≤ 1) :
    ∃ t : Y → ℝ, p.mean t = w ∧ ∀ j, g j ≤ t j ∧ t j ≤ 1 := by
  rcases (h.trans hw).eq_or_lt with e|e
  · exact ⟨g,by linarith,fun j => ⟨le_rfl,(hg j).2⟩⟩
  let c := (w-p.mean g)/(1-p.mean g)
  have d : 0 < 1-p.mean g := sub_pos.mpr e
  have a : 0 ≤ c := div_nonneg (sub_nonneg.mpr h) d.le
  have b : c ≤ 1 := (div_le_one d).mpr (sub_le_sub hw le_rfl)
  refine ⟨fun j => g j+c*(1-g j),?_,?_⟩
  · rw [Prob.mean_add,Prob.mean_mul,Prob.mean_sub,Prob.const]
    unfold c
    rw [div_mul_cancel₀ _ d.ne']
    ring
  · intro j
    have e' := sub_nonneg.mpr (hg j).2
    exact ⟨le_add_of_nonneg_right (mul_nonneg a e'),
      by linarith only [mul_le_mul_of_nonneg_right b e']⟩

theorem Prob.fund (p : Prob Y) {g : Y → ℝ} (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1)
    {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 1) :
    ∃ c : Y → ℝ, p.mean c = 1 ∧ (∀ j, 0 ≤ c j ∧ w*c j ≤ 1) ∧
      (p.mean g ≤ w → ∀ j, 0 < p.p j → g j ≤ w*c j) := by
  by_cases h : p.mean g ≤ w
  · rcases hw.1.eq_or_lt with e|e
    · refine ⟨fun _ => 1,p.const 1,fun _ => ⟨zero_le_one,by rw [mul_one]; exact hw.2⟩,?_⟩
      intro _ j hj
      rw [mul_one,← e]
      exact p.zero_support (fun i => (hg i).1) (h.trans_eq e.symm) hj
    obtain ⟨t,k,b⟩ := p.fill hg h hw.2
    refine ⟨fun j => t j/w,?_,?_,?_⟩
    · rw [Prob.div_mean,k,div_self e.ne']
    · intro j
      rw [mul_div_cancel₀ _ e.ne']
      exact ⟨div_nonneg ((hg j).1.trans (b j).1) hw.1,(b j).2⟩
    · intro _ j _
      rw [mul_div_cancel₀ _ e.ne']
      exact (b j).1
  · exact ⟨fun _ => 1,p.const 1,fun _ => ⟨zero_le_one,by rw [mul_one]; exact hw.2⟩,
      fun k => (h k).elim⟩

variable {B : Type} {n : ℕ}

def Supported (r : B → Prob Y) : {n : ℕ} → Trace B Y n → Prop
  | 0, _ => True
  | _+1, z => 0 < (r (Prod.fst z)).p (Prod.fst (Prod.snd z)) ∧
    Supported r (Prod.snd (Prod.snd z))

namespace Book

def Product (r : B → Prob Y) : {n : ℕ} → Book B Y n → Prop
  | 0,s => 0 ≤ s.start
  | _+1,s => 0 ≤ s.start ∧ ∀ i, ∃ c : Y → ℝ,
      (r i).mean c = 1 ∧ ∀ j, 0 ≤ c j ∧
        (s.next i j).start = s.start*c j ∧ Product r (s.next i j)

theorem Product.fair {r : B → Prob Y} {s : Book B Y n} (h : s.Product r) : s.Fair r := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ⟨h.1,fun i => ?_⟩
    obtain ⟨c,e,p⟩ := h.2 i
    refine ⟨?_,fun j => ih (p j).2.2⟩
    simp only [fun j => (p j).2.1,Prob.mean_mul,e,mul_one,le_refl]

theorem fund {r : B → Prob Y} {s : Book B Y n} (h : s.Fair r) (l : s.Limited)
    {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 1) :
    ∃ t : Book B Y n, t.start = w ∧ t.Product r ∧ t.Limited ∧
      (s.start ≤ w → ∀ z, Supported r z → s.out z ≤ t.out z) := by
  induction n generalizing w with
  | zero => exact ⟨w,rfl,hw.1,hw.2,fun e _ _ => e⟩
  | succ n ih =>
    have e (i : B) := (r i).fund (g := fun j => (s.next i j).start)
      (fun j => ⟨((h.2 i).2 j).start,(l.2 i j).start⟩) hw
    choose c mean bound dom using e
    have k (i : B) (j : Y) := ih ((h.2 i).2 j) (l.2 i j)
      ⟨mul_nonneg hw.1 (bound i j).1,(bound i j).2⟩
    choose t start prod lim pay using k
    refine ⟨(w,t),rfl,⟨hw.1,fun i =>
      ⟨c i,mean i,fun j => ⟨(bound i j).1,start i j,prod i j⟩⟩⟩,⟨hw.2,lim⟩,?_⟩
    intro a z
    obtain ⟨i,j,u⟩ := (show B × Y × Trace B Y n from z)
    intro p
    exact pay i j (dom i ((h.2 i).1.trans a) j p.1) u p.2

end Book
end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {m n : ℕ}

theorem head_present (j : Y) (w : Fin m → Y) :
    0 < (select (name (Fin.cons j w))).p j := by
  classical
  let z : Fin (m+1) → Y := Fin.cons j w
  change 0 < ((Prob.uniform _).push z).p j
  simp only [Prob.push]
  apply sum_pos'
  · intro i _
    split
    · exact Prob.nn _ _
    · exact le_rfl
  · refine ⟨0,mem_univ _,?_⟩
    rw [ite_eq_left (show z 0 = j from rfl)]
    unfold Prob.uniform
    positivity

theorem insert_present (q : Prob Y) {j : Y} {i : Bag Y m}
    (h : 0 < (insertLaw m q j).p i) : 0 < (select i).p j := by
  contrapose! h
  unfold insertLaw Prob.push
  apply sum_nonpos
  intro w _
  split
  · next e =>
      rw [← e] at h
      exact (h.not_gt (head_present j w)).elim
  · exact le_rfl

theorem observed_support (P Q : Kernel Y n) (z : Logs Y m n) :
    0 < (observe m P Q).p z → Supported select z := by
  induction n with
  | zero => intro; trivial
  | succ n ih =>
    obtain ⟨i,j,t⟩ := (show Bag Y m × Y × Logs Y m n from z)
    intro h
    change 0 < P.row.p j * (insertLaw m Q.row j).p i *
      (observe m (P.next j) (Q.next j)).p t at h
    have a := pos_of_mul_pos_left h ((observe m (P.next j) (Q.next j)).nn t)
    have b := pos_of_mul_pos_right h (mul_nonneg (P.row.nn _) (Prob.nn _ _))
    exact ⟨insert_present Q.row (pos_of_mul_pos_right a (P.row.nn _)),ih _ _ _ b⟩

theorem Prob.support_mono {Ω : Type} [Fintype Ω] (U : Prob Ω) {f g : Ω → ℝ}
    (h : ∀ z, 0 < U.p z → f z ≤ g z) : U.mean f ≤ U.mean g := by
  apply sum_le_sum
  intro z _
  rcases (U.nn z).eq_or_lt with e|e
  · simp only [← e,zero_mul,le_refl]
  · exact mul_le_mul_of_nonneg_left (h z e) e.le

theorem Certified.product {P Q : Kernel Y n} {c : ℝ}
    (h : Certified select (observe m P Q) c) :
    ∃ t : Book (Bag Y m) Y n, t.Product select ∧ t.Limited ∧
      t.gain (observe m P Q) = c := by
  obtain ⟨s,f,l,e⟩ := h.1
  obtain ⟨t,t0,p,b,k⟩ := Book.fund f l ⟨f.start,l.start⟩
  refine ⟨t,p,b,(h.lower p.fair b).antisymm ?_⟩
  rw [← e,Book.gain,Book.gain,t0]
  exact sub_le_sub ((observe m P Q).support_mono (fun z a =>
    k le_rfl z (observed_support P Q z a))) le_rfl

theorem product_oracle [Nonempty Y] (m : ℕ) (P Q : Kernel Y n) :
    ∃ t : Book (Bag Y m) Y n, t.Product select ∧ t.Limited ∧
      Certified select (observe m P Q) (t.gain (observe m P Q)) ∧
      P.law.tv Q.law - t.gain (observe m P Q) ≤ 48 / √(size m) ∧
      ∀ s : Book (Bag Y m) Y n, s.Product select →
        (observe m P Q).mean (fun z => min (s.out z) 1) - s.start ≤ t.gain (observe m P Q) := by
  obtain ⟨c,h,_,_,a,_⟩ := certificate m P Q
  obtain ⟨t,p,b,e⟩ := h.product
  refine ⟨t,p,b,?_⟩
  rw [e]
  exact ⟨h,a,fun s g => h.2 s g.fair⟩

end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {B Y : Type} [Fintype B] [Fintype Y] [Nonempty B] {n : ℕ}

theorem continuous_price (r : B → Prob Y) (n : ℕ) :
    Continuous (price r (n := n)) := by
  induction n with
  | zero => exact continuous_apply ()
  | succ n ih =>
    let g := fun (i : B) (f : Trace B Y (n+1) → ℝ) =>
      (r i).mean (fun j => price r (cell f i j))
    have e : price r (n := n+1) = univ.sup' univ_nonempty g := by
      funext f
      rw [Finset.sup'_apply]
      rfl
    rw [e]
    apply Continuous.finset_sup'
    intro i _
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (ih.comp (continuous_pi fun t => continuous_apply (i,j,t)))

theorem price_const (r : B → Prob Y) (a : ℝ) (n : ℕ) :
    price r (fun _ : Trace B Y n => a) = a := by
  obtain ⟨V,_,e⟩ := worst r (fun _ : Trace B Y n => a)
  exact e.symm.trans (V.const a)

def feasible (r : B → Prob Y) (a : ℝ) (n : ℕ) :=
  Set.Icc (0 : Trace B Y n → ℝ) 1 ∩ {f | price r f ≤ a}

theorem max_exists (r : B → Prob Y) (U : Prob (Trace B Y n)) {a : ℝ} (h : 0 ≤ a) :
    ∃ f ∈ feasible r a n, ∀ g ∈ feasible r a n, U.mean g ≤ U.mean f := by
  have ne : (feasible r a n).Nonempty :=
    ⟨fun _ => 0,⟨fun _ => le_rfl,fun _ => zero_le_one⟩,(price_const r 0 n).trans_le h⟩
  have cp : IsCompact (feasible r a n) :=
    isCompact_Icc.inter_right (isClosed_le (continuous_price r n) continuous_const)
  have c : Continuous U.mean :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  obtain ⟨f,e,k⟩ := cp.exists_isMaxOn ne c.continuousOn
  exact ⟨f,e,fun _ g => k g⟩

def value (r : B → Prob Y) (U : Prob (Trace B Y n)) (a : ℝ) :=
  if h : 0 ≤ a then U.mean (max_exists r U h).choose else 0

theorem value_has (r : B → Prob Y) (U : Prob (Trace B Y n)) {a : ℝ} (h : 0 ≤ a) :
    ∃ f ∈ feasible r a n, U.mean f = value r U a :=
  ⟨_,(max_exists r U h).choose_spec.1,by rw [value,dite_eq_left h]⟩

theorem value_cap (r : B → Prob Y) (U : Prob (Trace B Y n)) {a : ℝ} {f : Trace B Y n → ℝ}
    (hf : f ∈ feasible r a n) : U.mean f ≤ value r U a := by
  have h := (price_range r hf.1).1.trans hf.2
  rw [value,dite_eq_left h]
  exact (max_exists r U h).choose_spec.2 f hf

theorem value_book (r : B → Prob Y) (U : Prob (Trace B Y n)) {a : ℝ} (ha : 0 ≤ a) :
    ∃ s : Book B Y n, s.Fair r ∧ s.Limited ∧ s.start ≤ a ∧ U.mean s.out = value r U a := by
  obtain ⟨f,h,e⟩ := value_has r U ha
  obtain ⟨v,w⟩ := replicate_valid r h.1
  exact ⟨_,v,w,(replicate_start r f).trans_le h.2,by rw [replicate_out,e]⟩

theorem book_value {r : B → Prob Y} (U : Prob (Trace B Y n))
    {s : Book B Y n} (f : s.Fair r) (l : s.Limited) :
    U.mean s.out ≤ value r U s.start :=
  value_cap r U ⟨Book.out_unit f l,least r f (fun _ => le_rfl)⟩

theorem value_mono (r : B → Prob Y) (U : Prob (Trace B Y n)) :
    MonotoneOn (value r U) (Set.Ici 0) := by
  intro a ha b _ e
  obtain ⟨f,h,z⟩ := value_has r U ha
  exact z.symm.trans_le (value_cap r U ⟨h.1,h.2.trans e⟩)

theorem value_concave (r : B → Prob Y) (U : Prob (Trace B Y n)) :
    ConcaveOn ℝ (Set.Ici 0) (value r U) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb h
  obtain ⟨f,v,ef⟩ := value_has r U hx
  obtain ⟨g,w,eg⟩ := value_has r U hy
  have k : a • f + b • g ∈ feasible r (a • x + b • y) n := by
    refine ⟨(convex_Icc _ _) v.1 w.1 ha hb h,?_⟩
    obtain ⟨V,flow,e⟩ := worst r (a • f + b • g)
    change price r _ ≤ _
    rw [← e,Prob.mean,linear_right]
    exact add_le_add (mul_le_mul_of_nonneg_left ((price_bound r v.1 flow).trans v.2) ha)
      (mul_le_mul_of_nonneg_left ((price_bound r w.1 flow).trans w.2) hb)
  have k' := value_cap r U k
  rw [Prob.mean,linear_right] at k'
  rw [← ef,← eg]
  exact k'

theorem value_end (r : B → Prob Y) (U : Prob (Trace B Y 0)) {a : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) : value r U a = a := by
  obtain ⟨f,h,e⟩ := value_has r U ha.1
  have l : (fun _ => a) ∈ feasible r a 0 :=
    ⟨⟨fun _ => ha.1,fun _ => ha.2⟩,(price_const r a 0).le⟩
  apply le_antisymm _ ((U.const a).symm.trans_le (value_cap r U l))
  rw [← e]
  apply (U.mono (g := fun _ => a) _).trans_eq (U.const _)
  intro i
  cases i
  exact h.2

theorem Certified.root {r : B → Prob Y} {U : Prob (Trace B Y n)} {c : ℝ}
    (h : Certified r U c) :
    IsGreatest {d | ∃ a ∈ Set.Icc (0:ℝ) 1, d = value r U a - a} c := by
  have bound (a : ℝ) (ha : 0 ≤ a) : value r U a - a ≤ c := by
    obtain ⟨s,f,l,e,k⟩ := value_book r U ha
    rw [← k]
    exact (sub_le_sub le_rfl e).trans (h.lower f l)
  obtain ⟨s,f,l,e⟩ := h.1
  refine ⟨⟨s.start,⟨f.start,l.start⟩,?_⟩,?_⟩
  · exact (e.symm.trans_le (sub_le_sub (book_value U f l) le_rfl)).antisymm (bound _ f.start)
  · rintro _ ⟨a,g,rfl⟩
    exact bound a g.1

end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] [Nonempty Y] {m n : ℕ}

def continuation (m : ℕ) (P Q : Kernel Y n) := value select (observe m P Q)

omit [Nonempty Y] in
def allowed (a : ℝ) (i : Bag Y m) (g : Y → ℝ) :=
  (∀ j, 0 ≤ g j ∧ g j ≤ 1) ∧ (select i).mean g ≤ a

def utility (P Q : Kernel Y (n+1)) (i : Bag Y m) (g : Y → ℝ) :=
  ∑ j, P.row.p j*(insertLaw m Q.row j).p i *
    continuation m (P.next j) (Q.next j) (g j)

omit [Nonempty Y] in
theorem by_bag (P Q : Kernel Y (n+1)) (f : Logs Y m (n+1) → ℝ) :
    (observe m P Q).mean f = ∑ i, ∑ j, P.row.p j*(insertLaw m Q.row j).p i *
      (observe m (P.next j) (Q.next j)).mean (cell f i j) := by
  rw [observe_step,step_mean,Prob.mean,cost,sum_comm (f := fun i j =>
    P.row.p j*(insertLaw m Q.row j).p i *
    (observe m (P.next j) (Q.next j)).mean (cell f i j))]
  simp only [Prob.mean,cost,mul_sum,mul_assoc]

theorem menu_le (P Q : Kernel Y (n+1)) {a : ℝ} {g : Bag Y m → Y → ℝ}
    (h : ∀ i, allowed a i (g i)) :
    (∑ i, utility P Q i (g i)) ≤ continuation m P Q a := by
  have k (i : Bag Y m) (j : Y) := value_has select
    (observe m (P.next j) (Q.next j)) ((h i).1 j).1
  choose f good eq using k
  let F : Logs Y m (n+1) → ℝ := fun z =>
    f (Prod.fst z) (Prod.fst (Prod.snd z)) (Prod.snd (Prod.snd z))
  have cell_eq (i : Bag Y m) (j : Y) : cell F i j = f i j := rfl
  have v : F ∈ feasible select a (n+1) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro z
      obtain ⟨i,j,t⟩ := (show Bag Y m × Y × Logs Y m n from z)
      exact (good i j).1.1 t
    · intro z
      obtain ⟨i,j,t⟩ := (show Bag Y m × Y × Logs Y m n from z)
      exact (good i j).1.2 t
    · obtain ⟨i,e⟩ := price_attained select F
      change price select F ≤ a
      rw [e]
      exact ((select i).mono (fun j => (good i j).2)).trans (h i).2
  apply le_trans _ (value_cap select (observe m P Q) v)
  rw [by_bag]
  simp only [cell_eq,eq,utility,continuation,le_refl]

theorem menu_has (m : ℕ) (P Q : Kernel Y (n+1)) {a : ℝ} (ha : 0 ≤ a) :
    ∃ g : Bag Y m → Y → ℝ, (∀ i, allowed a i (g i)) ∧
      (∑ i, utility P Q i (g i)) = continuation m P Q a := by
  obtain ⟨f,h,e⟩ := value_has select (observe m P Q) ha
  let g := fun (i : Bag Y m) j => price select (cell f i j)
  have k (i : Bag Y m) : allowed a i (g i) :=
    ⟨fun j => price_range select (cell_unit h.1 i j),(price_bag select f i).trans h.2⟩
  refine ⟨g,k,(menu_le P Q k).antisymm ?_⟩
  rw [continuation,← e,by_bag]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (value_cap select _ ⟨cell_unit h.1 i j,le_refl (g i j)⟩)
    (mul_nonneg (P.row.nn _) (Prob.nn _ _))

theorem bellman (m : ℕ) (P Q : Kernel Y (n+1)) {a : ℝ} (ha : 0 ≤ a) :
    ∃ g : Bag Y m → Y → ℝ, (∀ i, allowed a i (g i)) ∧
      (∑ i, utility P Q i (g i)) = continuation m P Q a ∧
      ∀ i t, allowed a i t → utility P Q i t ≤ utility P Q i (g i) := by
  classical
  obtain ⟨g,h,e⟩ := menu_has m P Q ha
  refine ⟨g,h,e,?_⟩
  intro i t k
  let g' := Function.update g i t
  have h' (j : Bag Y m) : allowed a j (g' j) := by
    by_cases l : j=i
    · subst j
      simpa only [g',Function.update_self] using k
    · simpa only [g',Function.update_of_ne l] using h j
  have b := menu_le P Q h'
  rw [← e,← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ
    (fun j => utility P Q j (g j)) (mem_univ i)] at b
  have v : (∑ j ∈ univ.erase i, utility P Q j (g' j)) =
      ∑ j ∈ univ.erase i, utility P Q j (g j) := by
    apply sum_congr rfl
    intro j hj
    rw [show g' j = g j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
  rw [v,show g' i = t from Function.update_self _ _ _] at b
  exact le_of_add_le_add_left b

end
end Credit

namespace Credit
noncomputable section
open Real
variable {G : ℕ}

def Node (G : ℕ) (v : ℝ) := ∃ j : ℕ, j ≤ G ∧ v = (j:ℝ)/G

def ceilGrid (G : ℕ) (v : ℝ) := (⌈v*G⌉₊ : ℝ)/G

theorem ceil_bound (hG : 0 < G) {v : ℝ} (h : 0 ≤ v) (e : v ≤ 1) :
    Node G (ceilGrid G v) ∧ v ≤ ceilGrid G v ∧
      ceilGrid G v ≤ 1 ∧ ceilGrid G v ≤ v + 1/(G:ℝ) := by
  have g : 0 < (G:ℝ) := by exact_mod_cast hG
  have k : ⌈v*G⌉₊ ≤ G := Nat.ceil_le.mpr (mul_le_of_le_one_left g.le e)
  refine ⟨⟨_,k,rfl⟩,(le_div_iff₀ g).mpr (Nat.le_ceil _),?_,?_⟩
  · exact (div_le_one g).mpr (by exact_mod_cast k)
  · rw [ceilGrid,div_le_iff₀ g,add_mul,one_div_mul_cancel g.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg h g.le)).le

namespace Book
variable {B Y : Type} {n : ℕ}

def Gridded (G : ℕ) : {n : ℕ} → Book B Y n → Prop
  | 0,_ => True
  | _+1,s => Node G s.start ∧ ∀ i j, Gridded G (s.next i j)

def rounded (G : ℕ) : {n : ℕ} → Book B Y n → Book B Y n
  | 0,s => s
  | n+1,s => (ceilGrid G (min 1 (s.start + (n:ℝ)/G)),fun i j => (s.next i j).rounded G)

theorem rounded_out (s : Book B Y n) : (s.rounded G).out = s.out := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    obtain ⟨i,j,t⟩ := (show B × Y × Trace B Y n from z)
    exact congrFun (ih (s.next i j)) t

variable [Fintype Y]

theorem round_feasible (hG : 0 < G) {r : B → Prob Y} {s : Book B Y n}
    (h : s.Fair r) (l : s.Limited) :
    (s.rounded G).Fair r ∧ (s.rounded G).Limited ∧ (s.rounded G).Gridded G ∧
      (s.rounded G).start ≤ s.start + (n:ℝ)/G := by
  induction n with
  | zero =>
    refine ⟨h,l,trivial,?_⟩
    simp only [rounded,Nat.cast_zero,zero_div,add_zero,le_refl]
  | succ n ih =>
    have k (i : B) (j : Y) := ih ((h.2 i).2 j) (l.2 i j)
    let w := min 1 (s.start+(n:ℝ)/G)
    have p : 0 ≤ w := le_min zero_le_one (add_nonneg h.start (by positivity))
    obtain ⟨node,a,b,c⟩ := ceil_bound hG p (min_le_left 1 _)
    refine ⟨⟨p.trans a,fun i => ⟨?_,fun j => (k i j).1⟩⟩,
      ⟨b,fun i j => (k i j).2.1⟩,⟨node,fun i j => (k i j).2.2.1⟩,?_⟩
    · change (r i).mean (fun j => ((s.next i j).rounded G).start) ≤ ceilGrid G w
      apply le_trans _ a
      apply le_min
      · exact ((r i).mono (fun j => (k i j).2.1.start)).trans_eq ((r i).const 1)
      · apply ((r i).mono (fun j => (k i j).2.2.2)).trans
        rw [Prob.mean_add,Prob.const]
        exact add_le_add (h.2 i).1 le_rfl
    · apply c.trans
      apply le_trans (add_le_add (min_le_right (1:ℝ) _) le_rfl)
      rw [Nat.cast_succ,add_div,add_assoc]

end Book

variable {B Y : Type} [Fintype B] [Fintype Y] {n : ℕ}

theorem Certified.round {r : B → Prob Y} {U : Prob (Trace B Y n)} {c : ℝ}
    (h : Certified r U c) (hG : 0 < G) :
    ∃ t : Book B Y n, t.Fair r ∧ t.Limited ∧ t.Gridded G ∧
      t.gain U ≤ c ∧ c - (n:ℝ)/G ≤ t.gain U := by
  obtain ⟨s,f,l,e⟩ := h.1
  obtain ⟨v,b,g,k⟩ := Book.round_feasible hG f l
  refine ⟨_,v,b,g,h.lower v b,?_⟩
  rw [← e,Book.gain,Book.gain,s.rounded_out]
  linarith only [k]

end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {G : ℕ}

def coin (t : ℝ) (a : 0 ≤ t) (b : t ≤ 1) : Prob Bool where
  p j := if j then t else 1-t
  nn j := by cases j; exact sub_nonneg.mpr b; exact a
  sum := by simp

theorem mean_coin (t : ℝ) (a : 0 ≤ t) (b : t ≤ 1) (f : Bool → ℝ) :
    (coin t a b).mean f = (1-t)*f false + t*f true := by
  simp [Prob.mean,cost,coin,add_comm]

def Adjacent (G : ℕ) (v : Bool → ℝ) :=
  (∀ j, Node G (v j)) ∧ v false ≤ v true ∧ v true - v false ≤ 1/(G:ℝ)

theorem lottery (hG : 0 < G) {x : ℝ} (hx : 0 ≤ x) (ex : x ≤ 1) :
    ∃ q : Prob Bool, ∃ v : Bool → ℝ, Adjacent G v ∧ q.mean v = x := by
  have g : 0 < (G:ℝ) := by exact_mod_cast hG
  rcases ex.eq_or_lt with h|h
  · refine ⟨Prob.point true,fun _ => 1,⟨fun _ => ⟨G,le_rfl,(div_self g.ne').symm⟩,le_rfl,?_⟩,
      (Prob.const _ 1).trans h.symm⟩
    rw [sub_self]
    positivity
  let k := ⌊x*G⌋₊
  let t := x*G-(k:ℝ)
  have lo : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hx g.le))
  have hi : t ≤ 1 := by
    unfold t k
    linarith only [Nat.lt_floor_add_one (x*G)]
  have kg : k < G := (Nat.floor_lt (mul_nonneg hx g.le)).mpr
    (mul_lt_of_lt_one_left g h)
  refine ⟨coin t lo hi,fun j => if j then ((k+1:ℕ):ℝ)/G else (k:ℝ)/G,
    ⟨?_,?_,?_⟩,?_⟩
  · intro j
    cases j
    · exact ⟨k,kg.le,rfl⟩
    · exact ⟨k+1,kg,rfl⟩
  · simp only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_succ]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) g.le
  · simp only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_succ,add_div,add_sub_cancel_left,le_refl]
  · rw [mean_coin]
    simp only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_succ,t]
    field_simp
    ring

variable {B Y : Type} [Fintype Y] {n : ℕ}

theorem Book.terminal_lottery (hG : 0 < G) {r : B → Prob Y} {s : Book B Y n}
    (h : s.Fair r) (l : s.Limited) :
    ∃ q : Trace B Y n → Prob Bool, ∃ v : Trace B Y n → Bool → ℝ,
      (∀ z, Adjacent G (v z)) ∧ ∀ z, (q z).mean (v z) = s.out z := by
  have w := Book.out_unit h l
  have k (z : Trace B Y n) := lottery hG (x := s.out z) (w.1 z) (w.2 z)
  choose q v adj e using k
  exact ⟨q,v,adj,e⟩

variable [Nonempty Y] {m : ℕ}

theorem grid_certificate (m : ℕ) (P Q : Kernel Y n) (hG : 0 < G) :
    ∃ t : Book (Bag Y m) Y n, ∃ q : Logs Y m n → Prob Bool, ∃ v : Logs Y m n → Bool → ℝ,
      t.Fair select ∧ t.Limited ∧ t.Gridded G ∧ (∀ z, Adjacent G (v z)) ∧
      (∀ z, (q z).mean (v z) = t.out z) ∧
      (∀ A D : Kernel Y n,
        ((observe m A D).pair q).mean (fun z => v z.1 z.2) - t.start ≤ A.law.tv D.law) ∧
      P.law.tv Q.law - (((observe m P Q).pair q).mean (fun z => v z.1 z.2) - t.start)
        ≤ 48/√(size m) + (n:ℝ)/G := by
  obtain ⟨c,h,_,_,gap,_⟩ := certificate m P Q
  obtain ⟨t,f,l,g,_,k⟩ := h.round hG
  obtain ⟨q,v,adj,e⟩ := Book.terminal_lottery hG f l
  refine ⟨t,q,v,f,l,g,adj,e,?_,?_⟩
  · intro A D
    have b := Book.gain_le f l (observe m A D) (observe m D D) (actual_null m D)
    rw [observe_tv] at b
    rw [Prob.mean_pair]
    simp only [e]
    exact b
  · rw [Prob.mean_pair]
    simp only [e]
    unfold Book.gain at k
    linarith only [gap,k]

end
end Credit

namespace Credit.Grid
noncomputable section
open Finset Real
variable {G : ℕ}

def level (k : Fin (G+1)) := (k.val:ℝ)/G

theorem range_level (hG : 0 < G) (k : Fin (G+1)) :
    0 ≤ level k ∧ level k ≤ 1 := by
  have g : 0 < (G:ℝ) := by exact_mod_cast hG
  exact ⟨by unfold level; positivity,(div_le_one g).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩

theorem node_level (k : Fin (G+1)) : Node G (level k) :=
  ⟨_,Nat.le_of_lt_succ k.isLt,rfl⟩

def Edge (G : ℕ) := {e : Bool → Fin (G+1) //
  (e false).val ≤ (e true).val ∧ (e true).val ≤ (e false).val+1}

instance : Finite (Edge G) := inferInstanceAs (Finite {e : Bool → Fin (G+1) //
  (e false).val ≤ (e true).val ∧ (e true).val ≤ (e false).val+1})

def point (k : Fin (G+1)) : Edge G :=
  ⟨fun _ => k,le_rfl,Nat.le_succ _⟩

def edge (e : Edge G) (j : Bool) := level (Subtype.val e j)
def mix (e : Edge G) (t : ℝ) (F : ℝ → ℝ) :=
  (1-t)*F (edge e false) + t*F (edge e true)

theorem mix_point (k : Fin (G+1)) (F : ℝ → ℝ) : mix (point k) 0 F = F (level k) := by
  simp [mix,edge,point]

theorem range_mix (hG : 0 < G) (e : Edge G) {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) :
    0 ≤ mix e t id ∧ mix e t id ≤ 1 := by
  have p := sub_nonneg.mpr b
  have h (j : Bool) : 0 ≤ edge e j ∧ edge e j ≤ 1 := range_level hG _
  refine ⟨add_nonneg (mul_nonneg p (h false).1) (mul_nonneg a (h true).1),?_⟩
  simp only [mix,id_eq]
  linarith only [mul_le_mul_of_nonneg_left (h false).2 p,mul_le_mul_of_nonneg_left (h true).2 a]

theorem mix_le {e : Edge G} {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1)
    {F H : ℝ → ℝ} (h : ∀ j, F (edge e j) ≤ H (edge e j)) :
    mix e t F ≤ mix e t H :=
  add_le_add (mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr b))
    (mul_le_mul_of_nonneg_left (h true) a)

theorem edge_exists (hG : 0 < G) {v : Bool → ℝ} (h : Adjacent G v) :
    ∃ e : Edge G, ∀ j, edge e j = v j := by
  have g : 0 < (G:ℝ) := by exact_mod_cast hG
  choose k bound eq using h.1
  have u := h.2.1
  have l := h.2.2
  rw [eq false,eq true,div_le_div_iff_of_pos_right g] at u
  rw [eq false,eq true,← sub_div,div_le_div_iff_of_pos_right g] at l
  have p : (k true:ℝ) ≤ (k false:ℝ)+1 := by linarith
  have kl : k false ≤ k true ∧ k true ≤ k false + 1 :=
    ⟨by exact_mod_cast u,by exact_mod_cast p⟩
  exact ⟨⟨fun j => ⟨k j,Nat.lt_succ_of_le (bound j)⟩,kl⟩,fun j => (eq j).symm⟩

theorem interpolate (hG : 0 < G) {x : ℝ} (hx : 0 ≤ x) (ex : x ≤ 1) :
    ∃ e : Edge G, ∃ t ∈ Set.Icc (0:ℝ) 1, mix e t id = x := by
  obtain ⟨q,v,adj,h⟩ := lottery hG hx ex
  obtain ⟨e,k⟩ := edge_exists hG adj
  have w := q.sum
  rw [Fintype.sum_bool] at w
  refine ⟨e,q.p true,⟨q.nn _,q.le_one _⟩,?_⟩
  rw [← h,Prob.mean,cost,Fintype.sum_bool]
  simp only [mix,id_eq,k]
  linarith only [congrArg (fun d => d*v false) w]

theorem mixed_value {B Y : Type} [Fintype B] [Fintype Y] [Nonempty B] {n : ℕ}
    (hG : 0 < G) (r : B → Prob Y) (U : Prob (Trace B Y n))
    (e : Edge G) {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) :
    mix e t (value r U) ≤ value r U (mix e t id) := by
  have p (j : Bool) : edge e j ∈ Set.Ici (0:ℝ) := (range_level hG _).1
  exact (value_concave r U).2 (p false) (p true) (sub_nonneg.mpr b) a (by ring)

end
end Credit.Grid

namespace Credit.Grid
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {G : ℕ}

def options (a : ℝ) (r : Prob Y) (e : Y → Edge G) :=
  Set.Icc (0 : Y → ℝ) 1 ∩ {t | r.mean (fun j => mix (e j) (t j) id) ≤ a}

def reward (w : Y → ℝ) (F : Y → ℝ → ℝ) (e : Y → Edge G) (t : Y → ℝ) :=
  ∑ j, w j * mix (e j) (t j) (F j)

def scores (G : ℕ) (a : ℝ) (r : Prob Y) (w : Y → ℝ) (F : Y → ℝ → ℝ) :=
  ⋃ e : Y → Edge G, reward w F e '' options a r e

theorem compact_scores (G : ℕ) (a : ℝ) (r : Prob Y) (w : Y → ℝ) (F : Y → ℝ → ℝ) :
    IsCompact (scores G a r w F) := by
  apply isCompact_iUnion
  intro e
  have h (j : Y) (f : ℝ → ℝ) : Continuous (fun t : Y → ℝ => mix (e j) (t j) f) :=
    ((continuous_const.sub (continuous_apply j)).mul continuous_const).add
      ((continuous_apply j).mul continuous_const)
  have k : Continuous (fun t : Y → ℝ => r.mean (fun j => mix (e j) (t j) id)) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (h j id))
  have b : IsCompact (options a r e) :=
    isCompact_Icc.inter_right (isClosed_le k continuous_const)
  exact b.image (continuous_finsetSum _ fun j _ => continuous_const.mul (h j (F j)))

theorem nonempty_scores (G : ℕ) {a : ℝ} (ha : 0 ≤ a) (r : Prob Y) (w : Y → ℝ)
    (F : Y → ℝ → ℝ) : (scores G a r w F).Nonempty := by
  let e : Y → Edge G := fun _ => point 0
  have h : (fun _ => 0) ∈ options a r e := by
    refine ⟨⟨fun _ => le_rfl,fun _ => zero_le_one⟩,?_⟩
    simpa only [Set.mem_ofPred_eq,e,mix_point,level,Fin.val_zero,Nat.cast_zero,zero_div,
      id_eq,Prob.const] using ha
  exact ⟨_,Set.mem_iUnion.mpr ⟨e,_,h,rfl⟩⟩

theorem best_exists (G : ℕ) {a : ℝ} (ha : 0 ≤ a) (r : Prob Y) (w : Y → ℝ)
    (F : Y → ℝ → ℝ) : ∃ v, IsGreatest (scores G a r w F) v := by
  obtain ⟨v,e,h⟩ := (compact_scores G a r w F).exists_isMaxOn
    (nonempty_scores G ha r w F) continuous_id.continuousOn
  exact ⟨v,e,fun _ k => h k⟩

def best (G : ℕ) (a : ℝ) (r : Prob Y) (w : Y → ℝ) (F : Y → ℝ → ℝ) :=
  if ha : 0 ≤ a then (best_exists G ha r w F).choose else 0

theorem best_spec (G : ℕ) {a : ℝ} (ha : 0 ≤ a) (r : Prob Y) (w : Y → ℝ)
    (F : Y → ℝ → ℝ) : IsGreatest (scores G a r w F) (best G a r w F) := by
  rw [best,dite_eq_left ha]
  exact (best_exists G ha r w F).choose_spec

theorem best_has (G : ℕ) {a : ℝ} (ha : 0 ≤ a) (r : Prob Y) (w : Y → ℝ)
    (F : Y → ℝ → ℝ) :
    ∃ e : Y → Edge G, ∃ t ∈ options a r e, reward w F e t = best G a r w F :=
  Set.mem_iUnion.mp (best_spec G ha r w F).1

theorem best_cap {a : ℝ} (ha : 0 ≤ a) {r : Prob Y} (w : Y → ℝ) (F : Y → ℝ → ℝ)
    {e : Y → Edge G} {t : Y → ℝ} (h : t ∈ options a r e) :
    reward w F e t ≤ best G a r w F :=
  (best_spec G ha r w F).2 (Set.mem_iUnion.mpr ⟨e,t,h,rfl⟩)

end
end Credit.Grid

namespace Credit
noncomputable section
open Finset Real

namespace Book
variable {B Y : Type} {n : ℕ}

def blend (u : ℝ) : {n : ℕ} → Book B Y n → Book B Y n → Book B Y n
  | 0,s,t => show ℝ from (1-u)*s.start+u*t.start
  | _+1,s,t => ((1-u)*s.start+u*t.start,fun i j => blend u (s.next i j) (t.next i j))

theorem blend_start {s t : Book B Y n} (u : ℝ) :
    (blend u s t).start = (1-u)*s.start+u*t.start := by cases n <;> rfl

theorem blend_out {s t : Book B Y n} (u : ℝ) (z : Trace B Y n) :
    (blend u s t).out z = (1-u)*s.out z+u*t.out z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i,j,t⟩ := (show B × Y × Trace B Y n from z)
    exact ih _

theorem blend_limited {s t : Book B Y n} (hs : s.Limited) (ht : t.Limited)
    {u : ℝ} (a : 0 ≤ u) (b : u ≤ 1) : (blend u s t).Limited := by
  have k : (blend u s t).start ≤ 1 := by
    rw [blend_start]
    linarith only [mul_le_mul_of_nonneg_left hs.start (sub_nonneg.mpr b),
      mul_le_mul_of_nonneg_left ht.start a]
  induction n with
  | zero => exact k
  | succ n ih =>
    refine ⟨k,fun i j => ih (hs.2 i j) (ht.2 i j) ?_⟩
    rw [blend_start]
    linarith only [mul_le_mul_of_nonneg_left (hs.2 i j).start (sub_nonneg.mpr b),
      mul_le_mul_of_nonneg_left (ht.2 i j).start a]

variable [Fintype Y]

theorem blend_fair {s t : Book B Y n} {r : B → Prob Y} (hs : s.Fair r) (ht : t.Fair r)
    {u : ℝ} (a : 0 ≤ u) (b : u ≤ 1) : (blend u s t).Fair r := by
  have p := sub_nonneg.mpr b
  induction n with
  | zero => exact add_nonneg (mul_nonneg p hs.start) (mul_nonneg a ht.start)
  | succ n ih =>
    refine ⟨add_nonneg (mul_nonneg p hs.start) (mul_nonneg a ht.start),
      fun i => ⟨?_,fun j => ih ((hs.2 i).2 j) ((ht.2 i).2 j)⟩⟩
    change (r i).mean (fun j => (blend u (s.next i j) (t.next i j)).start) ≤ _
    simp only [blend_start,Prob.mean_add,Prob.mean_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hs.2 i).1 p)
      (mul_le_mul_of_nonneg_left (ht.2 i).1 a)

end Book

namespace Grid
variable {Y : Type} [Fintype Y] {m G n : ℕ}

def Plan (Y : Type) [Fintype Y] (m G : ℕ) : ℕ → Type
  | 0 => ℝ
  | n+1 => ℝ × (Bag Y m → Y → Edge G) × (Bag Y m → Y → ℝ) ×
      (Bag Y m → Y → Bool → Plan Y m G n)

namespace Plan

def start : {n : ℕ} → Plan Y m G n → ℝ
  | 0,s => s
  | _+1,s => Prod.fst s
def edges (s : Plan Y m G (n+1)) := Prod.fst (Prod.snd s)
def high (s : Plan Y m G (n+1)) := Prod.fst (Prod.snd (Prod.snd s))
def child (s : Plan Y m G (n+1)) := Prod.snd (Prod.snd (Prod.snd s))

def Legal : {n : ℕ} → Plan Y m G n → Prop
  | 0,s => s.start ∈ Set.Icc (0:ℝ) 1
  | _+1,s => s.start ∈ Set.Icc (0:ℝ) 1 ∧
      (∀ i, s.high i ∈ options s.start (select i) (s.edges i)) ∧
      ∀ i j b, (s.child i j b).start = edge (s.edges i j) b ∧ (s.child i j b).Legal

def book : {n : ℕ} → Plan Y m G n → Book (Bag Y m) Y n
  | 0,s => s.start
  | _+1,s => (s.start,fun i j => Book.blend (s.high i j)
      (s.child i j false).book (s.child i j true).book)

theorem book_start (s : Plan Y m G n) : s.book.start = s.start := by cases n <;> rfl

theorem legal_start {s : Plan Y m G n} (h : s.Legal) : s.start ∈ Set.Icc (0:ℝ) 1 := by
  cases n
  · exact h
  · exact h.1

theorem safe {s : Plan Y m G n} (h : s.Legal) : s.book.Fair select ∧ s.book.Limited := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have h₀ (i : Bag Y m) (j : Y) : 0 ≤ s.high i j := (h.2.1 i).1.1 j
    have h₁ (i : Bag Y m) (j : Y) : s.high i j ≤ 1 := (h.2.1 i).1.2 j
    have k (i : Bag Y m) (j : Y) (b : Bool) := ih (h.2.2 i j b).2
    refine ⟨⟨h.1.1,fun i => ⟨?_,fun j =>
      Book.blend_fair (k i j false).1 (k i j true).1 (h₀ i j) (h₁ i j)⟩⟩,
      ⟨h.1.2,fun i j => Book.blend_limited (k i j false).2 (k i j true).2 (h₀ i j) (h₁ i j)⟩⟩
    change (select i).mean (fun j => (Book.blend (s.high i j)
      (s.child i j false).book (s.child i j true).book).start) ≤ _
    simp only [Book.blend_start,book_start,fun i j b => (h.2.2 i j b).1]
    exact (h.2.1 i).2

theorem out_step (s : Plan Y m G (n+1)) (i : Bag Y m) (j : Y) (z : Logs Y m n) :
    s.book.out (i,j,z) = (1-s.high i j)*(s.child i j false).book.out z +
      s.high i j*(s.child i j true).book.out z :=
  Book.blend_out _ _

theorem valid {s : Plan Y m G n} (h : s.Legal) (P Q : Kernel Y n) :
    (observe m P Q).mean s.book.out - s.start ≤ P.law.tv Q.law := by
  have e := Book.gain_le (safe h).1 (safe h).2 (observe m P Q) (observe m Q Q)
    (actual_null m Q)
  rwa [observe_tv,Book.gain,book_start] at e

end Plan
end Grid
end
end Credit

namespace Credit.Grid
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {m G n : ℕ}

def weight (P Q : Kernel Y (n+1)) (i : Bag Y m) (j : Y) :=
  P.row.p j*(insertLaw m Q.row j).p i

theorem weight_nn (P Q : Kernel Y (n+1)) (i : Bag Y m) (j : Y) : 0 ≤ weight P Q i j :=
  mul_nonneg (P.row.nn _) (Prob.nn _ _)

def payout (G m : ℕ) : {n : ℕ} → Kernel Y n → Kernel Y n → ℝ → ℝ
  | 0,_,_,a => a
  | _+1,P,Q,a => ∑ i : Bag Y m, best G a (select i) (weight P Q i)
      (fun j => payout G m (P.next j) (Q.next j))

def run (P Q : Kernel Y n) (s : Plan Y m G n) := (observe m P Q).mean s.book.out

theorem run_end (P Q : Kernel Y 0) (s : Plan Y m G 0) : run P Q s = s.start := by
  rw [run,Prob.mean,cost,sum_end]
  exact one_mul _

theorem run_step (P Q : Kernel Y (n+1)) (s : Plan Y m G (n+1)) :
    run P Q s = ∑ i, ∑ j, weight P Q i j *
      ((1-s.high i j)*run (P.next j) (Q.next j) (s.child i j false) +
       s.high i j*run (P.next j) (Q.next j) (s.child i j true)) := by
  rw [run,by_bag]
  unfold cell
  simp only [Plan.out_step,Prob.mean_add,Prob.mean_mul,run,weight]

theorem grid_cap (P Q : Kernel Y n) {s : Plan Y m G n} (h : s.Legal) :
    run P Q s ≤ payout G m P Q s.start := by
  induction n with
  | zero => exact (run_end _ _ _).le
  | succ n ih =>
    rw [run_step,payout]
    apply sum_le_sum
    intro i _
    apply le_trans _ (best_cap h.1.1 _ _ (h.2.1 i))
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (weight_nn _ _ _ _)
    have a (b : Bool) := ih (P.next j) (Q.next j) (h.2.2 i j b).2
    have k (b : Bool) : run (P.next j) (Q.next j) (s.child i j b) ≤
        payout G m (P.next j) (Q.next j) (edge (s.edges i j) b) := by
      rw [← (h.2.2 i j b).1]
      exact a b
    exact add_le_add (mul_le_mul_of_nonneg_left (k false)
      (sub_nonneg.mpr (show s.high i j ≤ 1 from (h.2.1 i).1.2 j)))
      (mul_le_mul_of_nonneg_left (k true) ((h.2.1 i).1.1 j))

theorem grid_has (hG : 0 < G) (m : ℕ) (P Q : Kernel Y n) {a : ℝ}
    (h : a ∈ Set.Icc (0:ℝ) 1) :
    ∃ s : Plan Y m G n, s.start = a ∧ s.Legal ∧ run P Q s = payout G m P Q a := by
  induction n generalizing a with
  | zero => exact ⟨a,rfl,h,run_end _ _ _⟩
  | succ n ih =>
    let F := fun j => payout G m (P.next j) (Q.next j)
    have k (i : Bag Y m) := best_has G h.1 (select i) (weight P Q i) F
    choose e t ok eq using k
    have d (i : Bag Y m) (j : Y) (b : Bool) := ih (P.next j) (Q.next j)
      (a := edge (e i j) b) (range_level hG _)
    choose u start legal val using d
    let s : Plan Y m G (n+1) := (a,e,t,u)
    refine ⟨s,rfl,⟨h,ok,fun i j b => ⟨start i j b,legal i j b⟩⟩,?_⟩
    rw [run_step,payout]
    apply sum_congr rfl
    intro i _
    apply Eq.trans _ (eq i)
    apply sum_congr rfl
    intro j _
    change weight P Q i j * ((1-t i j)*run (P.next j) (Q.next j) (u i j false) +
      t i j*run (P.next j) (Q.next j) (u i j true)) = _
    rw [val,val]
    rfl

variable [Nonempty Y]

theorem payout_cap (hG : 0 < G) (m : ℕ) (P Q : Kernel Y n) {a : ℝ}
    (h : a ∈ Set.Icc (0:ℝ) 1) :
    payout G m P Q a ≤ continuation m P Q a := by
  obtain ⟨s,e,k,z⟩ := grid_has hG m P Q h
  have b := book_value (observe m P Q) (Plan.safe k).1 (Plan.safe k).2
  rw [Plan.book_start,e] at b
  exact z.symm.trans_le b

end
end Credit.Grid

namespace Credit.Grid
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {m G n : ℕ}

theorem compare_child (hG : 0 < G) (P Q : Kernel Y n)
    {s : Book (Bag Y m) Y n} (f : s.Fair select) (l : s.Limited) (g : s.Gridded G)
    (h : (observe m P Q).mean s.out ≤ payout G m P Q s.start) :
    ∃ e : Edge G, ∃ t ∈ Set.Icc (0:ℝ) 1, mix e t id = s.start ∧
      (observe m P Q).mean s.out ≤ mix e t (payout G m P Q) := by
  cases n with
  | zero =>
    obtain ⟨e,t,ok,eq⟩ := interpolate hG f.start l.start
    refine ⟨e,t,ok,eq,?_⟩
    exact h.trans_eq eq.symm
  | succ n =>
    obtain ⟨j,b,eq⟩ := g.1
    let k : Fin (G+1) := ⟨j,Nat.lt_succ_of_le b⟩
    have e : s.start = level k := eq
    refine ⟨point k,0,⟨le_rfl,zero_le_one⟩,?_,?_⟩
    · rw [mix_point,id_eq,e]
    · rw [mix_point,← e]
      exact h

theorem compare_book (hG : 0 < G) (P Q : Kernel Y n)
    {s : Book (Bag Y m) Y n} (f : s.Fair select) (l : s.Limited) (g : s.Gridded G) :
    (observe m P Q).mean s.out ≤ payout G m P Q s.start := by
  induction n with
  | zero =>
    rw [Prob.mean,cost,sum_end]
    exact (one_mul _).le
  | succ n ih =>
    rw [by_bag,payout]
    apply sum_le_sum
    intro i _
    have a (j : Y) := compare_child hG (P.next j) (Q.next j)
      ((f.2 i).2 j) (l.2 i j) (g.2 i j) (ih _ _ ((f.2 i).2 j) (l.2 i j) (g.2 i j))
    choose e t ok eq v using a
    have b : t ∈ options s.start (select i) e := by
      refine ⟨⟨fun j => (ok j).1,fun j => (ok j).2⟩,?_⟩
      change (select i).mean (fun j => mix (e j) (t j) id) ≤ _
      simp only [eq]
      exact (f.2 i).1
    apply le_trans _ (best_cap f.start _ _ b)
    apply sum_le_sum
    intro j _
    rw [Book.out_cell]
    exact mul_le_mul_of_nonneg_left (v j) (weight_nn P Q i j)

def Oracle (P Q : Kernel Y n) (s : Plan Y m G n) :=
  s.Legal ∧ Node G s.start ∧ run P Q s = payout G m P Q s.start ∧
  ∀ a, Node G a → payout G m P Q a - a ≤ run P Q s - s.start

theorem oracle (hG : 0 < G) (m : ℕ) (P Q : Kernel Y n) :
    ∃ s : Plan Y m G n, Oracle P Q s := by
  obtain ⟨k,_,max⟩ := exists_max_image univ
    (fun k : Fin (G+1) => payout G m P Q (level k) - level k) univ_nonempty
  obtain ⟨s,e,h,w⟩ := grid_has hG m P Q (a := level k) (range_level hG k)
  refine ⟨s,h,e.symm ▸ node_level k,by rw [w,e],?_⟩
  rintro _ ⟨j,b,rfl⟩
  rw [w,e]
  exact max ⟨j,Nat.lt_succ_of_le b⟩ (mem_univ _)

theorem Oracle.best {P Q : Kernel Y n} {s : Plan Y m G n} (h : Oracle P Q s)
    {t : Plan Y m G n} (l : t.Legal) (g : Node G t.start) :
    run P Q t - t.start ≤ run P Q s - s.start :=
  (sub_le_sub (grid_cap P Q l) le_rfl).trans (h.2.2.2 t.start g)

theorem Oracle.controls {P Q : Kernel Y n} {s : Plan Y m G n} (h : Oracle P Q s)
    (hG : 0 < G) {t : Book (Bag Y m) Y n} (f : t.Fair select) (l : t.Limited)
    (g : t.Gridded G) : t.gain (observe m P Q) ≤ run P Q s - s.start := by
  cases n with
  | zero =>
    rw [run_end,Book.gain,Prob.mean,cost,sum_end]
    change 1*t.start-t.start ≤ _
    simp
  | succ n =>
    exact (sub_le_sub (compare_book hG P Q f l g) le_rfl).trans (h.2.2.2 _ g.1)

theorem Oracle.gap {P Q : Kernel Y n} {s : Plan Y m G n} (h : Oracle P Q s) (hG : 0 < G)
    {c : ℝ} (k : Certified select (observe m P Q) c) :
    0 ≤ c - (run P Q s - s.start) ∧ c - (run P Q s - s.start) ≤ (n:ℝ)/G := by
  obtain ⟨t,f,l,g,_,e⟩ := k.round hG
  have a := k.lower (Plan.safe h.1).1 (Plan.safe h.1).2
  rw [Book.gain,Plan.book_start] at a
  exact ⟨sub_nonneg.mpr a,by linarith only [e,h.controls hG f l g]⟩

theorem interpolated [Nonempty Y] (hG : 0 < G) (m : ℕ) (P Q : Kernel Y n) :
    ∃ s : Plan Y m G n, Oracle P Q s ∧
      (∀ A D : Kernel Y n, run A D s - s.start ≤ A.law.tv D.law) ∧
      (∀ t : Plan Y m G n, t.Legal → Node G t.start →
        run P Q t - t.start ≤ run P Q s - s.start) ∧
      ∃ c, Certified select (observe m P Q) c ∧
        0 ≤ c - (run P Q s - s.start) ∧ c - (run P Q s - s.start) ≤ (n:ℝ)/G ∧
        P.law.tv Q.law - (run P Q s - s.start) ≤ 48/√(size m) + (n:ℝ)/G := by
  obtain ⟨s,h⟩ := oracle hG m P Q
  obtain ⟨c,k,_,_,e,_⟩ := certificate m P Q
  obtain ⟨a,b⟩ := h.gap hG k
  exact ⟨s,h,Plan.valid h.1,fun _ l g => h.best l g,c,k,a,b,by linarith only [e,b]⟩

end
end Credit.Grid

namespace Credit.Grid
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {m G n : ℕ}

namespace Plan

def cash : {n : ℕ} → Plan Y m G n → Logs Y m n → Path Bool n → ℝ
  | 0,s,_,_ => s.start
  | _+1,s,z,u => (s.child (Prod.fst z) (Prod.fst (Prod.snd z)) (Prod.fst u)).cash
      (Prod.snd (Prod.snd z)) (Prod.snd u)

def flips : {n : ℕ} → (s : Plan Y m G n) → s.Legal → Logs Y m n → Prob (Path Bool n)
  | 0,_,_,_ => Prob.point ()
  | n+1,s,h,z =>
    let i := Prod.fst z
    let j := Prod.fst (Prod.snd z)
    let c := coin (s.high i j) ((h.2.1 i).1.1 j) ((h.2.1 i).1.2 j)
    (c.pair (fun b => (s.child i j b).flips (h.2.2 i j b).2 (Prod.snd (Prod.snd z))) :
      Prob (Bool × Path Bool n))

theorem cash_mean {s : Plan Y m G n} (h : s.Legal) (z : Logs Y m n) :
    (s.flips h z).mean (s.cash z) = s.book.out z := by
  induction n with
  | zero => exact Prob.mean_point _ _
  | succ n ih =>
    obtain ⟨i,j,t⟩ := (show Bag Y m × Y × Logs Y m n from z)
    let c := coin (s.high i j) ((h.2.1 i).1.1 j) ((h.2.1 i).1.2 j)
    let R := fun b => (s.child i j b).flips (h.2.2 i j b).2 t
    apply Eq.trans (c.mean_pair R (fun w => (s.child i j w.1).cash t w.2))
    apply Eq.trans _ (s.out_step i j t).symm
    change c.mean (fun b => (R b).mean ((s.child i j b).cash t)) = _
    have e (b : Bool) : (R b).mean ((s.child i j b).cash t) =
        (s.child i j b).book.out t := ih (h.2.2 i j b).2 t
    simp only [e,c,mean_coin]

theorem cash_node {s : Plan Y m G n} (h : s.Legal) (g : Node G s.start)
    (z : Logs Y m n) (u : Path Bool n) : Node G (s.cash z u) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    obtain ⟨i,j,t⟩ := (show Bag Y m × Y × Logs Y m n from z)
    obtain ⟨b,w⟩ := (show Bool × Path Bool n from u)
    apply ih (h.2.2 i j b).2 _ t w
    rw [(h.2.2 i j b).1]
    exact node_level _

end Plan

def score (P Q : Kernel Y n) (s : Plan Y m G n) (h : s.Legal) :=
  ((observe m P Q).pair (s.flips h)).mean (fun z => s.cash z.1 z.2) - s.start

theorem score_eq (P Q : Kernel Y n) {s : Plan Y m G n} (h : s.Legal) :
    score P Q s h = run P Q s - s.start := by
  rw [score,Prob.mean_pair]
  simp only [Plan.cash_mean,run]

theorem execution [Nonempty Y] (hG : 0 < G) (m : ℕ) (P Q : Kernel Y n) :
    ∃ s : Plan Y m G n, ∃ h : s.Legal, Node G s.start ∧
      (∀ z u, Node G (s.cash z u)) ∧
      (∀ A D : Kernel Y n, score A D s h ≤ A.law.tv D.law) ∧
      (∀ (t : Plan Y m G n) (l : t.Legal), Node G t.start → score P Q t l ≤ score P Q s h) ∧
      ∃ c, Certified select (observe m P Q) c ∧
        0 ≤ c - score P Q s h ∧ c - score P Q s h ≤ (n:ℝ)/G ∧
        P.law.tv Q.law - score P Q s h ≤ 48/√(size m) + (n:ℝ)/G := by
  obtain ⟨s,o,v,b,c,k,l,u,g⟩ := interpolated hG m P Q
  refine ⟨s,o.1,o.2.1,Plan.cash_node o.1 o.2.1,?_,?_,c,k,?_⟩
  · intro A D
    rw [score_eq]
    exact v A D
  · intro t h a
    rw [score_eq,score_eq]
    exact b t h a
  · rw [score_eq]
    exact ⟨l,u,g⟩

end
end Credit.Grid

#print axioms Credit.Prob.tv_abs
#print axioms Credit.Book.mean_safe
#print axioms Credit.replicate_valid
#print axioms Credit.least
#print axioms Credit.worst
#print axioms Credit.saddle
#print axioms Credit.generated
#print axioms Credit.finite_dual
#print axioms Credit.exchange
#print axioms Credit.bag_identity
#print axioms Credit.observe_tv
#print axioms Credit.validity
#print axioms Credit.physical_dual
#print axioms Credit.Prob.fourth_block
#print axioms Credit.mean_weighted
#print axioms Credit.Frame.curvature
#print axioms Credit.Frame.variance_budget
#print axioms Credit.Frame.covariance
#print axioms Credit.Frame.normalized
#print axioms Credit.gate_step
#print axioms Credit.tested_bound
#print axioms Credit.distance
#print axioms Credit.certificate
#print axioms Credit.Binary.fixed_gain
#print axioms Credit.Binary.gain_cap
#print axioms Credit.Binary.binary
#print axioms Credit.Book.fund
#print axioms Credit.observed_support
#print axioms Credit.product_oracle
#print axioms Credit.value_concave
#print axioms Credit.Certified.root
#print axioms Credit.bellman
#print axioms Credit.Certified.round
#print axioms Credit.grid_certificate
#print axioms Credit.Grid.interpolate
#print axioms Credit.Grid.best_has
#print axioms Credit.Grid.Plan.safe
#print axioms Credit.Grid.grid_has
#print axioms Credit.Grid.grid_cap
#print axioms Credit.Grid.compare_book
#print axioms Credit.Grid.Oracle.gap
#print axioms Credit.Grid.interpolated
#print axioms Credit.Grid.Plan.cash_mean
#print axioms Credit.Grid.execution
