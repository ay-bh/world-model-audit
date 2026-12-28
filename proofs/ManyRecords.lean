import SignedPrice

namespace Credit.Many
noncomputable section
open Finset Real
open scoped Classical
variable {I J : Type} {n : ℕ}

def clash (x : Fin n → I) : ℝ := if Function.Injective x then 0 else 1

theorem clash_nn (x : Fin n → I) : 0 ≤ clash x := by
  unfold clash
  split <;> norm_num

theorem clash_step (a : I) (x : Fin n → I) :
    clash (Fin.cons (α:=fun _ => I) a x) ≤
      clash x + ∑ j, if x j = a then (1:ℝ) else 0 := by
  have nn (j : Fin n) : 0 ≤ if x j = a then (1:ℝ) else 0 := by split <;> norm_num
  have pos := sum_nonneg (s:=univ) fun j _ => nn j
  unfold clash
  simp only [Fin.cons_injective_iff]
  by_cases h : Function.Injective x
  · rw [ite_eq_left h]
    by_cases k : a ∈ Set.range x
    · obtain ⟨i,e⟩ := k
      have one := single_le_sum (s:=univ)
        (f:=fun j => if x j=a then (1:ℝ) else 0) (fun j _ => nn j) (mem_univ i)
      rw [ite_eq_left e] at one
      split <;> linarith only [one]
    · rw [ite_eq_left (And.intro k h)]
      exact le_add_of_nonneg_right pos
  · rw [ite_eq_right h,ite_eq_right (fun p => h p.2)]
    exact le_add_of_nonneg_right pos

variable [Fintype I]

def concentration (p : Prob I) : ℝ := ∑ i, (p.p i)^2

theorem head_cost (p : Prob I) (a : I) :
    (p.iid n).mean (fun x => ∑ j, if x j=a then (1:ℝ) else 0) = n*p.p a := by
  have h (j : Fin n) :
      (p.iid n).mean (fun x => if x j=a then (1:ℝ) else 0) = p.p a := by
    rw [p.mean_coord j (fun y => if y=a then (1:ℝ) else 0)]
    simp [Prob.mean,cost]
  rw [Prob.mean_sum]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem birthday (p : Prob I) (n : ℕ) :
    (p.iid n).mean clash ≤ (n.choose 2:ℝ)*concentration p := by
  induction n with
  | zero =>
    have h (x : Fin 0 → I) : Function.Injective x := fun i => Fin.elim0 i
    have e : (clash : (Fin 0 → I) → ℝ) = fun _ => 0 := by
      funext x
      exact ite_eq_left (h x)
    rw [e,Prob.const]
    simp
  | succ n ih =>
    rw [p.iid_cons clash]
    refine le_trans (p.mono fun a => (p.iid n).mono (clash_step a)) ?_
    simp only [Prob.mean_add,head_cost,Prob.const,Prob.mean_mul]
    have e : p.mean (fun a => p.p a) = concentration p := by
      simp only [Prob.mean,cost,concentration,sq]
    rw [e,Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,add_mul,add_comm]
    exact add_le_add le_rfl ih

theorem uniform_concentration (I : Type) [Fintype I] [Nonempty I] :
    concentration (Prob.uniform I) = 1/(Fintype.card I:ℝ) := by
  have h : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [concentration,Prob.uniform,sum_const,card_univ,nsmul_eq_mul]
  field_simp

variable [Fintype J]

theorem iid_map (p : Prob I) (f : I → J) (g : (Fin n → J) → ℝ) :
    ((p.push f).iid n).mean g = (p.iid n).mean (fun x => g (fun i => f (x i))) := by
  induction n with
  | zero =>
    have k : ∀ (x : Fin 0 → J), g x = g Fin.elim0 :=
      fun x => congrArg g (funext (fun i => Fin.elim0 i))
    exact ((Prob.congr ((p.push f).iid 0) k).trans (Prob.const _ _)).trans
      (((Prob.congr (p.iid 0) (fun x => k (fun i => f (x i)))).trans (Prob.const _ _)).symm)
  | succ n ih =>
    rw [Prob.iid_cons,Prob.push_mean,Prob.iid_cons]
    apply p.congr
    intro a
    rw [ih]
    apply Prob.congr
    intro x
    apply congrArg g
    funext i
    cases i using Fin.cases <;> simp

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real
open scoped Classical
variable {I Ω : Type} {n : ℕ}

theorem extend (x y : Fin n → I) (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ σ : Equiv.Perm I, ∀ i, σ (x i) = y i := by
  induction n with
  | zero => exact ⟨1,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨σ,h⟩ := ih (fun i => x i.succ) (fun i => y i.succ)
      (hx.comp (Fin.succ_injective n)) (hy.comp (Fin.succ_injective n))
    refine ⟨σ.trans (Equiv.swap (σ (x 0)) (y 0)),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Equiv.swap_apply_left _ _
    | succ j =>
      have a : σ (x j.succ) ≠ σ (x 0) := fun e => Fin.succ_ne_zero j (hx (σ.injective e))
      have b : σ (x j.succ) ≠ y 0 := fun e => Fin.succ_ne_zero j (hy ((h j).symm.trans e))
      exact (Equiv.swap_apply_of_ne_of_ne a b).trans (h j)

variable [Fintype I] [Nonempty I]

theorem shift (σ : Equiv.Perm I) (g : I → ℝ) :
    (Prob.uniform I).mean (fun i => g (σ i)) = (Prob.uniform I).mean g := by
  apply Fintype.sum_equiv σ
  intro i
  rfl

def sym (g : (Fin n → I × Ω) → ℝ) (x : Fin n → I) (w : Fin n → Ω) :=
  (Prob.uniform (Equiv.Perm I)).mean fun σ => g (fun j => (σ (x j),w j))

omit [Nonempty I] in
theorem sym_unit {g : (Fin n → I × Ω) → ℝ} (hg : ∀ x, UnitI (g x))
    (x : Fin n → I) (w : Fin n → Ω) : UnitI (sym g x w) :=
  Prob.mean_bound _ fun _ => hg _

omit [Nonempty I] in
theorem sym_distinct (g : (Fin n → I × Ω) → ℝ) (x y : Fin n → I)
    (w : Fin n → Ω) (hx : Function.Injective x) (hy : Function.Injective y) :
    sym g x w = sym g y w := by
  obtain ⟨σ,h⟩ := extend x y hx hy
  let f := fun τ : Equiv.Perm I => g (fun j => (τ (x j),w j))
  refine (shift (Equiv.mulRight σ) f).symm.trans ?_
  apply Prob.congr
  intro τ
  change g (fun j => ((τ*σ) (x j),w j)) = _
  simp only [Equiv.Perm.mul_apply,h]

omit [Nonempty I] in
theorem sym_bound {g : (Fin n → I × Ω) → ℝ} (hg : ∀ x, UnitI (g x))
    (x y : Fin n → I) (w : Fin n → Ω) :
    sym g x w ≤ sym g y w + (clash x+clash y) := by
  have l := (sym_unit hg x w).2
  have u := (sym_unit hg y w).1
  by_cases hx : Function.Injective x
  · by_cases hy : Function.Injective y
    · rw [sym_distinct g x y w hx hy]
      exact le_add_of_nonneg_right (add_nonneg (clash_nn _) (clash_nn _))
    · have k : clash y = 1 := ite_eq_right hy
      linarith only [l,u,k,clash_nn x]
  · have k : clash x = 1 := ite_eq_right hx
    linarith only [l,u,k,clash_nn y]

def rename (σ : Equiv.Perm I) (x : I × Ω) : I × Ω := (σ x.1,x.2)

variable [Fintype Ω]

def source (A : Prob (I × Ω)) := A.pair fun _ => Prob.uniform I
def fresh (z : Prob Ω) := (Prob.uniform I).pair fun _ => z

theorem old_law (A : Prob (I × Ω)) :
    (source A).push (fun v => v.1.1) = A.push Prod.fst := by
  apply Prob.mean_ext
  intro g
  rw [Prob.push_mean,Prob.push_mean,source,Prob.mean_pair]
  simp only [Prob.const]

theorem new_law (A : Prob (I × Ω)) :
    (source A).push Prod.snd = Prob.uniform I := by
  apply Prob.mean_ext
  intro g
  rw [Prob.push_mean,source,Prob.mean_pair]
  exact Prob.const A ((Prob.uniform I).mean g)

theorem permuted_law (A : Prob (I × Ω)) (σ : Equiv.Perm I) :
    (source A).push (fun v => (σ v.1.1,v.1.2)) = A.push (rename σ) := by
  apply Prob.mean_ext
  intro g
  rw [Prob.push_mean,Prob.push_mean,source,Prob.mean_pair]
  simp only [Prob.const,rename]

theorem fresh_law (A : Prob (I × Ω)) (σ : Equiv.Perm I) :
    (source A).push (fun v => (σ v.2,v.1.2)) = fresh (I:=I) (A.push Prod.snd) := by
  apply Prob.mean_ext
  intro g
  rw [Prob.push_mean,source,Prob.mean_pair,fresh,Prob.mean_pair]
  refine (commute A (Prob.uniform I) (fun x j => g (σ j,x.2))).trans ?_
  refine (shift σ (fun j => A.mean (fun x => g (j,x.2)))).trans ?_
  exact Prob.congr _ fun j => (A.push_mean Prod.snd (fun x => g (j,x))).symm

def shuffled (A : Prob (I × Ω)) (n : ℕ) :=
  ((Prob.uniform (Equiv.Perm I)).pair fun σ => (A.push (rename σ)).iid n).push Prod.snd

omit [Nonempty I] in
theorem shuffled_mean (A : Prob (I × Ω)) (g : (Fin n → I × Ω) → ℝ) :
    (shuffled A n).mean g =
      (Prob.uniform (Equiv.Perm I)).mean fun σ => ((A.push (rename σ)).iid n).mean g := by
  rw [shuffled,Prob.push_mean,Prob.mean_pair]

theorem old_score (A : Prob (I × Ω)) (g : (Fin n → I × Ω) → ℝ) :
    ((source A).iid n).mean (fun v =>
      sym g (fun j => (v j).1.1) (fun j => (v j).1.2)) = (shuffled A n).mean g := by
  rw [shuffled_mean]
  refine (commute ((source A).iid n) (Prob.uniform (Equiv.Perm I))
    (fun v σ => g (fun j => (σ (v j).1.1,(v j).1.2)))).trans ?_
  apply Prob.congr
  intro σ
  rw [← permuted_law,iid_map]

theorem new_score (A : Prob (I × Ω)) (g : (Fin n → I × Ω) → ℝ) :
    ((source A).iid n).mean (fun v =>
      sym g (fun j => (v j).2) (fun j => (v j).1.2)) =
      ((fresh (I:=I) (A.push Prod.snd)).iid n).mean g := by
  refine (commute ((source A).iid n) (Prob.uniform (Equiv.Perm I))
    (fun v σ => g (fun j => (σ (v j).2,(v j).1.2)))).trans ?_
  refine Eq.trans ?_ (Prob.const (Prob.uniform (Equiv.Perm I)) _)
  apply Prob.congr
  intro σ
  rw [← fresh_law A σ,iid_map]

theorem shuffle_bound (A : Prob (I × Ω)) (n : ℕ) :
    ((fresh (I:=I) (A.push Prod.snd)).iid n).tv (shuffled A n) ≤
      (n.choose 2:ℝ)*(1/(Fintype.card I:ℝ)+concentration (A.push Prod.fst)) := by
  obtain ⟨g,hg,e,_⟩ :=
    ((fresh (I:=I) (A.push Prod.snd)).iid n).best_test (shuffled A n)
  have u := ((source A).iid n).mono (fun x =>
    sym_bound (g:=g) (fun y => ⟨hg.1 y,hg.2 y⟩) (fun j => (x j).2)
      (fun j => (x j).1.1) (fun j => (x j).1.2))
  rw [Prob.mean_add,Prob.mean_add,new_score,old_score,
    ← iid_map (source A) Prod.snd clash,
    ← iid_map (source A) (fun v => v.1.1) clash,new_law,old_law] at u
  rw [← e,mul_add,← uniform_concentration]
  exact (sub_le_iff_le_add'.mpr u).trans
    (add_le_add (birthday _ _) (birthday _ _))

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω]

theorem marginal (B : Prob (I × Ω)) (w : Ω) :
    (B.push Prod.snd).p w = ∑ i, B.p (i,w) := by
  simp [Prob.push,Fintype.sum_prod_type]

theorem first_mass (B : Prob (I × Ω)) (i : I) :
    (B.push Prod.fst).p i = ∑ w, B.p (i,w) := by
  simp only [Prob.push,Fintype.sum_prod_type]
  rw [sum_comm]
  simp

def splitWeight (B : Prob (I × Ω)) (z : Prob Ω) (f : Ω → I) (i : I) (w : Ω) :=
  if (B.push Prod.snd).p w = 0 then if i = f w then z.p w else 0
  else z.p w/(B.push Prod.snd).p w*B.p (i,w)

theorem split_sum (B : Prob (I × Ω)) (z : Prob Ω) (f : Ω → I) (w : Ω) :
    ∑ i, splitWeight B z f i w = z.p w := by
  by_cases e : (B.push Prod.snd).p w = 0
  · simp [splitWeight,e]
  · simp only [splitWeight,ite_eq_right e,← mul_sum,← marginal,div_mul_cancel₀ _ e]

def split (B : Prob (I × Ω)) (z : Prob Ω) (f : Ω → I) : Prob (I × Ω) where
  p x := splitWeight B z f x.1 x.2
  nn x := by
    unfold splitWeight
    split
    · split
      · exact z.nn _
      · exact le_rfl
    · exact mul_nonneg (div_nonneg (z.nn _) (Prob.nn _ _)) (B.nn _)
  sum := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [split_sum,z.sum]

theorem split_snd (B : Prob (I × Ω)) (z : Prob Ω) (f : Ω → I) :
    (split B z f).push Prod.snd = z := by
  ext w
  rw [marginal]
  exact split_sum B z f w

theorem split_support {B : Prob (I × Ω)} {z : Prob Ω} {f : Ω → I} {i : I} {w : Ω}
    (h : 0 < (split B z f).p (i,w)) : 0 < B.p (i,w) ∨ i = f w := by
  by_contra! h'
  have e := le_antisymm h'.1 (B.nn _)
  simp [split,splitWeight,h'.2,e] at h

theorem align (B : Prob (I × Ω)) (z : Prob Ω) (f : Ω → I) (w : Ω) :
    ((∀ i, (split B z f).p (i,w) ≤ B.p (i,w)) ∧ z.p w ≤ (B.push Prod.snd).p w) ∨
    ((∀ i, B.p (i,w) ≤ (split B z f).p (i,w)) ∧ (B.push Prod.snd).p w ≤ z.p w) := by
  by_cases e : (B.push Prod.snd).p w = 0
  · right
    refine ⟨fun i => ?_,e.trans_le (z.nn w)⟩
    have le := single_le_sum (s:=univ) (f:=fun j => B.p (j,w))
      (fun j _ => B.nn _) (mem_univ i)
    rw [← marginal,e] at le
    exact le.trans ((split B z f).nn _)
  have p := lt_of_le_of_ne ((B.push Prod.snd).nn w) (Ne.symm e)
  rcases le_total (z.p w) ((B.push Prod.snd).p w) with h|h
  · left
    refine ⟨fun i => ?_,h⟩
    simp only [split,splitWeight,ite_eq_right e]
    exact mul_le_of_le_one_left (B.nn _) ((div_le_one p).mpr h)
  · right
    refine ⟨fun i => ?_,h⟩
    simp only [split,splitWeight,ite_eq_right e]
    exact le_mul_of_one_le_left (B.nn _) ((one_le_div p).mpr h)

theorem split_tv (B : Prob (I × Ω)) (z : Prob Ω) (f : Ω → I) :
    (split B z f).tv B = z.tv (B.push Prod.snd) := by
  rw [Prob.tv,Prob.tv,Fintype.sum_prod_type,sum_comm]
  congr 1
  apply sum_congr rfl
  intro w _
  rcases align B z f w with ⟨h,h'⟩|⟨h,h'⟩
  · simp only [min_eq_left (h _),min_eq_left h']
    exact split_sum B z f w
  · simp only [min_eq_right (h _),min_eq_right h']
    exact (marginal B w).symm

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden Hidden.Signed
open scoped Classical
variable {Y : Type} [Fintype Y] {d : ℕ}

theorem positive_allowed {b : Mask Y d} {T : Kernel Y d} (hp : Pure b T)
    {w : Path Y d} (p : 0 < T.law.p w) : Allowed b T w := by
  induction d with
  | zero => trivial
  | succ d ih =>
    revert p
    obtain ⟨j,v⟩ := (show Y × Path Y d from w)
    intro p
    rw [Kernel.law_step] at p
    refine ⟨fun e => ?_,ih (hp.2 j) (pos_of_mul_pos_right p (T.row.nn j))⟩
    obtain ⟨i,h⟩ := hp.1 e
    by_cases a : i = j
    · subst i
      exact h
    · simp [h,Prob.point,a] at p

theorem support_flow {b : Mask Y d} {T : Kernel Y d} {u : Path Y d → ℝ}
    (hp : Pure b T) (hu : 0 ≤ u) (h : ∀ w, 0 < u w → Allowed b T w) :
    Hidden.Flow (Signed.flip b) T u := by
  induction d with
  | zero => trivial
  | succ d ih =>
    intro j
    refine ⟨fun e => ?_,ih (hp.2 j) (u:=cut u j) (fun w => hu (j,w))
      (fun w p => (h (j,w) p).2)⟩
    change (!hidden b) = false at e
    have hb : hidden b = true := by simpa using e
    obtain ⟨i,k⟩ := hp.1 hb
    have z (y : Y) (ne : i ≠ y) : mass (cut u y) = 0 := by
      apply sum_eq_zero
      intro w _
      by_contra hn
      have p := (h (y,w) (lt_of_le_of_ne (hu (y,w)) (Ne.symm hn))).1 hb
      have a := congrArg (fun q : Prob Y => q.p y) (k.symm.trans p)
      simp [Prob.point,ne] at a
    have l : mass u = mass (cut u i) := by
      rw [mass_cut]
      exact sum_eq_single_of_mem i (mem_univ _) fun y _ hn => z y hn.symm
    by_cases ne : i=j
    · subst j
      simp [l,k,Prob.point]
    · simp [z j ne,k,Prob.point,ne]

theorem realize {b : Mask Y d} {T : Kernel Y d} {u : Path Y d → ℝ}
    (hp : Pure b T) (hu : 0 ≤ u) (h : ∀ w, 0 < u w → Allowed b T w) :
    ∃ S : Kernel Y d, Common b S T ∧ ∀ w, u w = mass u*S.law.p w := by
  obtain ⟨S,k,e⟩ := Hidden.disintegrate _ _ hu (support_flow hp hu h)
  exact ⟨S,(flip_match _ _ _).mp k,e⟩

variable {I : Type} [Fintype I]

def world (u : Prob I) (P : I → Kernel Y d) := u.pair fun i => (P i).law

def blend (v : Prob I) (T : I → Kernel Y d) := (world v T).push Prod.snd

theorem blend_p (v : Prob I) (T : I → Kernel Y d) (w : Path Y d) :
    (blend v T).p w = v.mean (fun i => (T i).law.p w) := by
  rw [blend,marginal]
  rfl

theorem cover (v : Prob I) {b : Mask Y d} {T : I → Kernel Y d}
    (hp : ∀ i, Pure b (T i)) (hc : ∀ w, ∃ i, Allowed b (T i) w)
    (z : Prob (Path Y d)) :
    ∃ (u : Prob I) (P : I → Kernel Y d), (∀ i, Common b (P i) (T i)) ∧
      (world u P).push Prod.snd = z ∧ (world u P).tv (world v T) = z.tv (blend v T) := by
  choose f hf using hc
  let A := split (world v T) z f
  have hs (i : I) (w : Path Y d) (p : 0 < A.p (i,w)) : Allowed b (T i) w := by
    rcases split_support p with q|q
    · exact positive_allowed (hp i) (pos_of_mul_pos_right q (v.nn i))
    · exact q.symm ▸ hf w
  choose P h e using fun i =>
    realize (hp i) (u:=fun w => A.p (i,w)) (fun w => A.nn (i,w)) (hs i)
  have eq : world (A.push Prod.fst) P = A := by
    ext ⟨i,w⟩
    change (A.push Prod.fst).p i * (P i).law.p w = A.p (i,w)
    rw [first_mass]
    exact (e i w).symm
  refine ⟨A.push Prod.fst,P,h,?_,?_⟩
  · rw [eq]
    exact split_snd _ _ _
  · rw [eq]
    exact split_tv _ _ _

variable [Nonempty I]

def model (T : I → Kernel Y d) := world (Prob.uniform I) T

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden Hidden.Signed
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω]

theorem tv_rename (A B : Prob (I × Ω)) (σ : Equiv.Perm I) :
    (A.push (rename σ)).tv (B.push (rename σ)) = A.tv B := by
  let e : I × Ω ≃ I × Ω := Equiv.prodCongr σ (Equiv.refl Ω)
  have h (P : Prob (I × Ω)) (v : I × Ω) :
      (P.push (rename σ)).p (e v) = P.p v := by
    have t : (rename σ : I × Ω → I × Ω) = e := rfl
    simp [Prob.push,t]
  unfold Prob.tv
  congr 1
  symm
  apply Fintype.sum_equiv e
  intro v
  rw [h,h]

variable {Y : Type} [Fintype Y] {d n : ℕ}

theorem rename_world (u : Prob I) (P : I → Kernel Y d) (σ : Equiv.Perm I) :
    (world u P).push (rename σ) = world (u.push σ) (fun i => P (σ.symm i)) := by
  apply Prob.mean_ext
  intro g
  rw [Prob.push_mean,world,world,Prob.mean_pair,Prob.mean_pair,Prob.push_mean]
  simp only [rename,Equiv.symm_apply_apply]

variable [Nonempty I]

theorem rename_model (T : I → Kernel Y d) (σ : Equiv.Perm I) :
    (model T).push (rename σ) = model (fun i => T (σ.symm i)) := by
  have h : (Prob.uniform I).push σ = Prob.uniform I := by
    apply Prob.mean_ext
    intro g
    rw [Prob.push_mean]
    exact shift _ _
  rw [model,rename_world,h]
  rfl

def Valid (b : Mask Y d) (Q : Kernel Y d) (r α : ℝ)
    (g : (Fin n → I × Path Y d) → ℝ) : Prop :=
  ∀ (u : Prob I) (P T : I → Kernel Y d),
    (∀ i, Match b Q (T i)) → (∀ i, Common b (P i) (T i)) →
    (world u P).tv (model T) ≤ r → ((world u P).iid n).mean g ≤ α

theorem transfer (u : Prob I) (P T : I → Kernel Y d)
    {b : Mask Y d} {Q : Kernel Y d} (hm : ∀ i, Match b Q (T i))
    (hc : ∀ i, Common b (P i) (T i)) {z : Prob (Path Y d)}
    (hz : (world u P).push Prod.snd = z)
    {r α : ℝ} (hr : (world u P).tv (model T) ≤ r)
    {g : (Fin n → I × Path Y d) → ℝ} (hg : ∀ x, UnitI (g x))
    (hv : Valid b Q r α g) :
    ((fresh (I:=I) z).iid n).mean g ≤ α +
      (n.choose 2:ℝ)*(1/(Fintype.card I:ℝ)+concentration u) := by
  have le (σ : Equiv.Perm I) :
      (((world u P).push (rename σ)).iid n).mean g ≤ α := by
    have t := (tv_rename (world u P) (model T) σ).trans_le hr
    rw [rename_world,rename_model] at t
    rw [rename_world]
    exact hv _ _ _ (fun i => hm (σ.symm i)) (fun i => hc (σ.symm i)) t
  have a : (shuffled (world u P) n).mean g ≤ α := by
    rw [shuffled_mean]
    exact ((Prob.uniform (Equiv.Perm I)).mono le).trans_eq (Prob.const _ _)
  have l := shuffle_bound (world u P) n
  have e : (world u P).push Prod.fst = u := by
    ext i
    rw [first_mass]
    simp only [world,Prob.pair,← mul_sum,Prob.sum,mul_one]
  rw [hz,e] at l
  have k := (((fresh (I:=I) z).iid n).test_le (shuffled (world u P) n)
    (f:=g) ⟨fun x => (hg x).1,fun x => (hg x).2⟩).trans l
  exact (sub_le_iff_le_add'.mp k).trans (add_le_add_left a _)

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden Hidden.Signed
open scoped Classical
variable {I J Y : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype Y] {d n : ℕ}

def Matches (f : I → J) (v : Prob J) : Prop := (Prob.uniform I).push f = v

def H₂ (u v : Prob J) := ∑ t, (u.p t)^2/v.p t

theorem H₂_nn (u v : Prob J) : 0 ≤ H₂ u v :=
  sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (v.nn t)

variable {f : I → J} {v : Prob J}

theorem Matches.mean (h : Matches f v) (g : J → ℝ) :
    (Prob.uniform I).mean (fun i => g (f i)) = v.mean g := by
  rw [← Prob.push_mean,show (Prob.uniform I).push f = v from h]

def allocate (h : Matches f v) (p : ∀ t, 0 < v.p t) (u : Prob J) : Prob I where
  p i := (Prob.uniform I).p i * (u.p (f i)/v.p (f i))
  nn i := mul_nonneg (Prob.nn _ _) (div_nonneg (u.nn _) (v.nn _))
  sum := by
    refine (h.mean (fun t => u.p t/v.p t)).trans ?_
    simp only [Prob.mean,cost,mul_div_cancel₀ _ (p _).ne',u.sum]

theorem allocate_mean (h : Matches f v) (p : ∀ t, 0 < v.p t) (u : Prob J) (g : J → ℝ) :
    (allocate h p u).mean (fun i => g (f i)) = u.mean g := by
  refine Eq.trans ?_ ((h.mean (fun t => u.p t/v.p t*g t)).trans ?_)
  · simp only [allocate,Prob.mean,cost,mul_assoc]
  · simp only [Prob.mean,cost,← mul_assoc,mul_div_cancel₀ _ (p _).ne']

theorem allocate_concentration (h : Matches f v) (p : ∀ t, 0 < v.p t) (u : Prob J) :
    concentration (allocate h p u) = H₂ u v/(Fintype.card I:ℝ) := by
  have e : ∀ t, v.p t*(u.p t/v.p t)^2 = (u.p t)^2/v.p t := by
    intro t
    rw [sq,← mul_assoc,mul_div_cancel₀ _ (p t).ne',← mul_div_assoc,← sq]
  refine Eq.trans ?_ ((congrArg (· / (Fintype.card I:ℝ))
    (h.mean (fun t => (u.p t/v.p t)^2))).trans ?_)
  · simp only [concentration,allocate,Prob.uniform,Prob.mean,cost,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  · simp only [Prob.mean,cost,e,H₂]

theorem allocate_snd (h : Matches f v) (p : ∀ t, 0 < v.p t) (u : Prob J)
    (P : J → Kernel Y d) :
    (world (allocate h p u) (P ∘ f)).push Prod.snd = (world u P).push Prod.snd := by
  ext w
  change (blend _ _).p w = (blend _ _).p w
  rw [blend_p,blend_p]
  exact allocate_mean h p u (fun j => (P j).law.p w)

def overlap (u v : Prob J) (P T : J → Kernel Y d) (t : J) :=
  ∑ w, min (u.p t/v.p t*(P t).law.p w) ((T t).law.p w)

theorem allocate_tv (h : Matches f v) (p : ∀ t, 0 < v.p t) (u : Prob J)
    (P T : J → Kernel Y d) :
    (world (allocate h p u) (P ∘ f)).tv (model (T ∘ f)) =
    (world u P).tv (world v T) := by
  rw [Prob.tv,Prob.tv,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  refine Eq.trans ?_ ((h.mean (overlap u v P T)).trans ?_)
  · simp only [overlap,Prob.mean,cost,mul_sum,mul_min_of_nonneg _ _ ((Prob.uniform I).nn _),
      world,model,Prob.pair,allocate,Function.comp_apply,mul_assoc]
  · simp only [overlap,Prob.mean,cost,mul_sum,mul_min_of_nonneg _ _ (v.nn _),
      world,Prob.pair,← mul_assoc,mul_div_cancel₀ _ (p _).ne']

theorem finite_types {b : Mask Y d} {Q : Kernel Y d} {T : J → Kernel Y d}
    (hm : ∀ j, Match b Q (T j)) (hp : ∀ j, Pure b (T j))
    (hc : ∀ w, ∃ j, Allowed b (T j) w) (p : ∀ t, 0 < v.p t)
    (z : Prob (Path Y d)) :
    ∃ u : Prob J, ∀ (I : Type) [Fintype I] [Nonempty I] (f : I → J),
      Matches f v → ∀ (n : ℕ) (r α : ℝ), z.tv (blend v T) ≤ r →
      ∀ (g : (Fin n → I × Path Y d) → ℝ), (∀ x, UnitI (g x)) → Valid b Q r α g →
        ((fresh (I:=I) z).iid n).mean g ≤ α +
          (n.choose 2:ℝ)*(1 + H₂ u v)/(Fintype.card I:ℝ) := by
  obtain ⟨u,P,k,e,t⟩ := cover v hp hc z
  refine ⟨u,?_⟩
  intro I _ _ f h n r α hr g hg hv
  have ce := (allocate_snd h p u P).trans e
  have ct := (allocate_tv h p u P T).trans_le (t.trans_le hr)
  have a := transfer (allocate h p u) (P ∘ f) (T ∘ f)
    (fun i => hm (f i)) (fun i => k (f i)) ce ct hg hv
  rw [allocate_concentration,← add_div,← mul_div_assoc] at a
  exact a

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden Hidden.Signed
open scoped Classical

section
variable {J Ω : Type} [Fintype J] [Fintype Ω]

def independent (p : J → Prob Ω) : Prob (J → Ω) where
  p x := ∏ j, (p j).p (x j)
  nn x := prod_nonneg (fun j _ => (p j).nn _)
  sum := by
    rw [← Fintype.prod_sum (fun j a => (p j).p a)]
    simp [Prob.sum]

theorem independent_mean (p : J → Prob Ω) (j : J) (g : Ω → ℝ) :
    (independent p).mean (fun x => g (x j)) = (p j).mean g := by
  let h (k : J) (a : Ω) := (p k).p a * (if j = k then g a else 1)
  have h1 (k : J) : ∑ a, h k a = if j = k then (p k).mean g else 1 := by
    by_cases e : j = k
    · simp only [h,e,ite_true,Prob.mean,cost]
    · simp only [h,ite_eq_right e,mul_one,(p k).sum]
  have e := Fintype.prod_sum h
  simp only [h1,Fintype.prod_ite_eq] at e
  simp only [h,prod_mul_distrib,Fintype.prod_ite_eq] at e
  exact e.symm
end

def Script (Y : Type) : ℕ → Type
  | 0 => Unit
  | d+1 => Y × (Y → Script Y d)

variable {Y : Type} [Fintype Y] {d : ℕ}

instance scriptFinite : (d : ℕ) → Fintype (Script Y d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 =>
    letI := scriptFinite d
    inferInstanceAs (Fintype (Y × (Y → Script Y d)))

instance scriptInhabited [Nonempty Y] : (d : ℕ) → Nonempty (Script Y d)
  | 0 => ⟨()⟩
  | d+1 =>
    letI := scriptInhabited d
    inferInstanceAs (Nonempty (Y × (Y → Script Y d)))

def enact : {d : ℕ} → Mask Y d → Kernel Y d → Script Y d → Kernel Y d
  | 0,_,_,_ => ()
  | _+1,b,S,x => (if hidden b then Prob.point (Prod.fst x) else S.row,
      fun j => enact (rest b j) (S.next j) (Prod.snd x j))

def draw : {d : ℕ} → Kernel Y d → Prob (Script Y d)
  | 0,_ => (Prob.point () : Prob Unit)
  | _+1,S => S.row.pair fun _ => independent fun j => draw (S.next j)

theorem enact_match {b : Mask Y d} {Q S : Kernel Y d} (h : Match b Q S)
    (x : Script Y d) : Match b Q (enact b S x) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    refine ⟨fun e => ?_,fun j => ih (h.2 j) (Prod.snd x j)⟩
    change (if hidden b then Prob.point (Prod.fst x) else S.row) = Q.row
    simp [e,h.1 e]

theorem enact_pure (b : Mask Y d) (S : Kernel Y d) (x : Script Y d) :
    Pure b (enact b S x) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    refine ⟨fun e => ⟨Prod.fst x,?_⟩,fun j => ih _ _ _⟩
    change (if hidden b then Prob.point (Prod.fst x) else S.row) = _
    simp [e]

theorem enact_cover (b : Mask Y d) (S : Kernel Y d) (w : Path Y d) :
    ∃ x, Allowed b (enact b S x) w := by
  induction d with
  | zero => exact ⟨(),trivial⟩
  | succ d ih =>
    obtain ⟨j,t⟩ := (show Y × Path Y d from w)
    obtain ⟨x,k⟩ := ih (rest b j) (S.next j) t
    refine ⟨(j,fun _ => x),fun e => ?_,k⟩
    change (if hidden b then Prob.point j else S.row) = Prob.point j
    simp [e]

theorem draw_p (b : Mask Y d) (S : Kernel Y d) (w : Path Y d) :
    (draw S).mean (fun x => (enact b S x).law.p w) = S.law.p w := by
  induction d with
  | zero =>
    change (draw S).mean (fun _ => 1) = 1
    exact Prob.const (draw S) _
  | succ d ih =>
    obtain ⟨j,t⟩ := (show Y × Path Y d from w)
    let p (i : Y) := draw (S.next i)
    let a (i : Y) := if hidden b then Prob.point i else S.row
    let g (v : Script Y d) := (enact (rest b j) (S.next j) v).law.p t
    have l : S.row.mean (fun i => (a i).p j) = S.row.p j := by
      cases e : hidden b with
      | false =>
        simp only [a,e,Bool.false_eq_true,ite_false]
        exact Prob.const S.row _
      | true => simp [a,e,Prob.mean,cost,Prob.point]
    have k : (p j).mean g = (S.next j).law.p t := ih _ _ _
    change (S.row.pair (fun _ => independent p)).mean
      (fun z => (a z.1).p j*g (z.2 j)) = S.row.p j*(S.next j).law.p t
    rw [Prob.mean_pair]
    simp only [Prob.mean_mul,independent_mean p j g,k,Prob.mul_mean,l]

theorem decomposition (b : Mask Y d) (S : Kernel Y d) :
    blend (draw S) (enact b S) = S.law := by
  ext w
  rw [blend_p]
  exact draw_p _ _ _

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden Hidden.Signed
open scoped Classical
variable {J I : Type} [Fintype J] [Fintype I] [Nonempty I] {m N : ℕ}

theorem counts [Nonempty J] (μ : Prob J) (a : 0 < m) (h : m*Fintype.card J ≤ N) :
    ∃ k : J → ℕ, (∑ t, k t) = N ∧ (∀ t, m ≤ k t) ∧
      ∀ t, (N - m*Fintype.card J : ℝ)*μ.p t ≤ k t := by
  obtain ⟨i⟩ := ‹Nonempty J›
  let l := N - m*Fintype.card J
  let c (t : J) := ⌊(l:ℝ)*μ.p t⌋₊
  have le : ∑ t, c t ≤ l := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_sum]
    refine (sum_le_sum (g:=fun t => (l:ℝ)*μ.p t) fun t _ =>
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (μ.nn t))).trans ?_
    rw [← mul_sum,μ.sum,mul_one]
  let k (t : J) := m+c t+(if t=i then l-∑ s, c s else 0)
  refine ⟨k,?_,fun t => ?_,fun t => ?_⟩
  · simp only [k,sum_add_distrib,sum_const,card_univ,smul_eq_mul,sum_ite_eq',mem_univ,
      ite_true,Nat.mul_comm (Fintype.card J) m,add_assoc,Nat.add_sub_of_le le]
    exact Nat.add_sub_of_le h
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · have c1 : (l:ℝ) = (N:ℝ) - m*Fintype.card J := by
      simp only [l,Nat.cast_sub h,Nat.cast_mul]
    rw [← c1]
    have t1 : c t + 1 ≤ k t := by
      unfold k
      omega
    refine (Nat.lt_floor_add_one ((l:ℝ)*μ.p t)).le.trans ?_
    exact_mod_cast t1

theorem assign (k : J → ℕ) (h : (∑ t, k t) = Fintype.card I) :
    ∃ f : I → J, ∀ t, ((Prob.uniform I).push f).p t = (k t:ℝ)/(Fintype.card I:ℝ) := by
  have c : Fintype.card (Σ t, Fin (k t)) = Fintype.card I := by
    simp only [Fintype.card_sigma,Fintype.card_fin,h]
  let e := Fintype.equivOfCardEq c
  refine ⟨fun i => (e.symm i).1,?_⟩
  intro t
  let g (i : I) := if (e.symm i).1 = t then 1/(Fintype.card I:ℝ) else 0
  change (∑ i, g i) = _
  refine (Fintype.sum_equiv e (fun x => g (e x)) g (fun _ => rfl)).symm.trans ?_
  rw [Fintype.sum_sigma]
  simp only [g,Equiv.symm_apply_apply]
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp [div_eq_mul_inv]
  · intro i _ ne
    simp [ne]

theorem round_types [Nonempty J] (μ : Prob J) (a : 0 < m)
    (h : m*Fintype.card J ≤ Fintype.card I) :
    ∃ (v : Prob J) (f : I → J), Matches f v ∧
      (∀ t, (m:ℝ)/(Fintype.card I:ℝ) ≤ v.p t) ∧
      ∀ t, (1 - (m:ℝ)*Fintype.card J/Fintype.card I)*μ.p t ≤ v.p t := by
  obtain ⟨k,c,e,l⟩ := counts μ a h
  obtain ⟨f,t⟩ := assign k c
  have p : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨_,f,rfl,fun j => ?_,fun j => ?_⟩
  · rw [t]
    exact div_le_div_of_nonneg_right (by exact_mod_cast e j) p.le
  · rw [t,le_div_iff₀ p]
    refine le_trans (le_of_eq ?_) (l j)
    field_simp

theorem collision_control {u v : Prob J} (a : 0 < m) (b : 0 < N)
    (h : ∀ t, (m:ℝ)/(N:ℝ) ≤ v.p t) :
    H₂ u v ≤ (N:ℝ)/(m:ℝ) := by
  have ma : (0:ℝ) < m := by exact_mod_cast a
  have nb : (0:ℝ) < N := by exact_mod_cast b
  refine le_trans (b:=(∑ t, (N:ℝ)/m*u.p t)) ?_ ?_
  · apply sum_le_sum
    intro t _
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (div_pos ma nb) (h t)).trans ?_
    rw [div_div_eq_mul_div,div_eq_mul_inv]
    calc
      _ = (N:ℝ)/m*(u.p t)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_le_of_le_one_right (u.nn _) (u.le_one _))
        (div_pos nb ma).le
  · rw [← mul_sum,u.sum,mul_one]

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden Hidden.Signed
open scoped Classical

variable {J Y : Type} [Fintype J] [Fintype Y] {d n m : ℕ}

theorem tv_rounded (z : Prob (Path Y d)) (T : J → Kernel Y d)
    {v μ : Prob J} {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (h : ∀ t, (1-c)*μ.p t ≤ v.p t) :
    z.tv (blend v T) ≤ z.tv (blend μ T) + c*(1-z.tv (blend μ T)) := by
  have l (w : Path Y d) : (1-c)*(blend μ T).p w ≤ (blend v T).p w := by
    simp only [blend_p,Prob.mean,cost,mul_sum,← mul_assoc]
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (h t) ((T t).law.nn w)
  have k (w : Path Y d) : (1-c)*min (z.p w) ((blend μ T).p w) ≤
      min (z.p w) ((blend v T).p w) := by
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr c1)]
    exact min_le_min (mul_le_of_le_one_left (z.nn w) (sub_le_self _ c0)) (l w)
  have p := sum_le_sum (s:=univ) (fun w _ => k w)
  rw [← mul_sum] at p
  unfold Prob.tv
  linarith only [p]

variable {I : Type} [Fintype I] [Nonempty I]

def penalty (I J : Type) [Fintype I] [Fintype J] (m : ℕ) :=
  (m:ℝ)*Fintype.card J/Fintype.card I

def error (I : Type) [Fintype I] (n m : ℕ) :=
  (n.choose 2:ℝ)*(1/(Fintype.card I:ℝ)+1/(m:ℝ))

theorem finite_weights [Nonempty J] {b : Mask Y d} {Q : Kernel Y d}
    {T : J → Kernel Y d} (hm : ∀ j, Match b Q (T j)) (hp : ∀ j, Pure b (T j))
    (hc : ∀ w, ∃ j, Allowed b (T j) w)
    (z : Prob (Path Y d)) (μ : Prob J) (a : 0 < m)
    (h : m*Fintype.card J ≤ Fintype.card I)
    {r α : ℝ} (hr : z.tv (blend μ T) + penalty I J m*(1-z.tv (blend μ T)) ≤ r)
    {g : (Fin n → I × Path Y d) → ℝ} (hg : ∀ x, UnitI (g x)) (hv : Valid b Q r α g) :
    ((fresh (I:=I) z).iid n).mean g ≤ α + error I n m := by
  have p : (0:ℝ) < m := by exact_mod_cast a
  have b0 : 0 < Fintype.card I := Fintype.card_pos
  have k : (0:ℝ) < Fintype.card I := by exact_mod_cast b0
  obtain ⟨v,f,t,l,u⟩ := round_types μ a h
  have pos (j : J) : 0 < v.p j := (div_pos p k).trans_le (l j)
  have c0 : 0 ≤ penalty I J m := div_nonneg (by positivity) k.le
  have c1 : penalty I J m ≤ 1 := (div_le_one k).mpr (by exact_mod_cast h)
  have r' := (tv_rounded z T c0 c1 u).trans hr
  obtain ⟨q,s⟩ := finite_types hm hp hc pos z
  refine (s I f t n r α r' g hg hv).trans (add_le_add_right ?_ _)
  have hn := collision_control (u:=q) a b0 l
  have m₁ : (n.choose 2:ℝ)*(1+H₂ q v)/Fintype.card I ≤
      (n.choose 2:ℝ)*(1+(Fintype.card I:ℝ)/m)/Fintype.card I :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right hn _) (Nat.cast_nonneg _)) k.le
  refine m₁.trans_eq ?_
  unfold error
  field_simp

theorem finite_records [Nonempty Y] {b : Mask Y d} {Q S : Kernel Y d}
    (hs : Match b Q S) (z : Prob (Path Y d))
    (a : 0 < m) (h : m*Fintype.card (Script Y d) ≤ Fintype.card I)
    {r α : ℝ} (hr : z.tv S.law + penalty I (Script Y d) m*(1-z.tv S.law) ≤ r)
    {g : (Fin n → I × Path Y d) → ℝ} (hg : ∀ x, UnitI (g x)) (hv : Valid b Q r α g) :
    ((fresh (I:=I) z).iid n).mean g ≤ α + error I n m := by
  apply finite_weights (enact_match hs) (enact_pure b S) (enact_cover b S)
    z (draw S) a h _ hg hv
  rw [decomposition]
  exact hr

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden Hidden.Signed
open scoped Classical
variable {Y : Type} [Fintype Y] [Nonempty Y] {d n : ℕ}

def Refinable (b : Mask Y d) (Q : Kernel Y d) (z : Prob (Path Y d))
    (n : ℕ) (r α A : ℝ) : Prop :=
  ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∃ g : (Fin n → Fin (N+1) × Path Y d) → ℝ,
      (∀ x, UnitI (g x)) ∧ Valid b Q r α g ∧
      A ≤ ((fresh (I:=Fin (N+1)) z).iid n).mean g

theorem ceiling {b : Mask Y d} {Q S : Kernel Y d} {z : Prob (Path Y d)}
    (hs : Match b Q S) {r α A : ℝ} (hr : z.tv S.law < r)
    (h : Refinable b Q z n r α A) : A ≤ α := by
  by_contra! a
  have u := sub_pos.mpr a
  have v := sub_pos.mpr hr
  let C := (n.choose 2:ℝ)
  let K := Fintype.card (Script Y d)
  have c : 0 ≤ C := Nat.cast_nonneg _
  obtain ⟨m,hm⟩ := exists_nat_gt (2*C/(A-α))
  have pm : (0:ℝ) < m := lt_of_le_of_lt (div_nonneg (by positivity) u.le) hm
  obtain ⟨L,hl⟩ := exists_nat_gt ((m:ℝ)*K/(r-z.tv S.law))
  obtain ⟨N,large,g,hg,hv,hh⟩ := h (L+m*K+m)
  let I := Fin (N+1)
  have cn : Fintype.card I = N+1 := Fintype.card_fin _
  have t : (L:ℝ) ≤ Fintype.card I := by exact_mod_cast (show L ≤ Fintype.card I by omega)
  have k : (m:ℝ) ≤ Fintype.card I := by exact_mod_cast (show m ≤ Fintype.card I by omega)
  have y : 0 < (Fintype.card I:ℝ) := pm.trans_le k
  have pe : penalty I (Script Y d) m < r-z.tv S.law := by
    unfold penalty
    rw [div_lt_iff₀ y,mul_comm (r-z.tv S.law)]
    exact (div_lt_iff₀ v).mp (hl.trans_le t)
  have non : 0 ≤ penalty I (Script Y d) m := div_nonneg (by positivity) y.le
  have q : z.tv S.law + penalty I (Script Y d) m*(1-z.tv S.law) ≤ r := by
    have j := mul_le_of_le_one_right non (sub_le_self 1 (z.tv_nn S.law))
    linarith only [pe,j]
  have large' : m*K ≤ Fintype.card I := by omega
  have score := hh.trans (finite_records hs z (by exact_mod_cast pm) large' q hg hv)
  have err : error I n m < A-α := by
    have j := div_le_div_of_nonneg_left zero_le_one pm k
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left j _) c) ?_
    have f : 2*C < (A-α)*m := by
      rw [mul_comm (A-α)]
      exact (div_lt_iff₀ u).mp hm
    rw [show C*(1/(m:ℝ)+1/m) = 2*C/m by ring]
    exact (div_lt_iff₀ pm).mpr f
  exact (not_lt_of_ge score) (by linarith only [err])

theorem confidence {b : Mask Y d} {Q S : Kernel Y d} {z : Prob (Path Y d)}
    (hs : Match b Q S) {α A : ℝ}
    (h : ∀ D < A, ∃ r, z.tv S.law < r ∧ Refinable b Q z n r α D) :
    A ≤ α := by
  by_contra! a
  obtain ⟨D,l,u⟩ := exists_between a
  obtain ⟨r,t,k⟩ := h D u
  exact (not_lt_of_ge (ceiling hs t k)) l

theorem expectation {b : Mask Y d} {Q S : Kernel Y d} {z : Prob (Path Y d)}
    (hs : Match b Q S) {A l s : ℝ} (p : 0 < s)
    (h : ∀ r > z.tv S.law, Refinable b Q z n r ((r-l)/s) ((A-l)/s)) :
    A ≤ z.tv S.law := by
  by_contra! a
  obtain ⟨r,t,k⟩ := exists_between a
  have e := ceiling hs t (h r t)
  exact (not_lt_of_ge e) (div_lt_div_of_pos_right (sub_lt_sub_right k l) p)

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden Hidden.Signed
open scoped Classical
variable {Ω Y : Type} [Fintype Ω] [Fintype Y] {d : ℕ}

theorem atom (u : Prob Ω) : ∃ w, 0 < u.p w := by
  obtain ⟨w,_,ne⟩ := exists_ne_zero_of_sum_ne_zero (u.sum.trans_ne one_ne_zero)
  exact ⟨w,lt_of_le_of_ne (u.nn _) (Ne.symm ne)⟩

def active (u : Ω → ℝ) := univ.filter (fun w => 0 < u w)

theorem mem_active (u : Ω → ℝ) (w : Ω) : w ∈ active u ↔ 0 < u w := by
  simp [active]

theorem remove_atom {u : Ω → ℝ} (hu : 0 ≤ u) {q : Prob Ω}
    (h : ∀ w, 0 < q.p w → 0 < u w) :
    ∃ (w : Ω) (δ : ℝ), 0 < δ ∧ 0 < u w ∧ δ*q.p w = u w ∧
      ∀ v, δ*q.p v ≤ u v := by
  obtain ⟨w,p⟩ := atom q
  obtain ⟨j,m,s⟩ := exists_min_image (active q.p) (fun j => u j/q.p j)
    ⟨w,(mem_active _ _).mpr p⟩
  have jj := (mem_active _ _).mp m
  refine ⟨j,_,div_pos (h j jj) jj,h j jj,div_mul_cancel₀ _ jj.ne',fun v => ?_⟩
  by_cases e : 0 < q.p v
  · exact (le_div_iff₀ e).mp (s v ((mem_active _ _).mpr e))
  · rw [le_antisymm (not_lt.mp e) (q.nn v),mul_zero]
    exact hu v

theorem shrink {u v : Ω → ℝ} {w : Ω} (h : v ≤ u)
    (p : 0 < u w) (z : v w = 0) : (active v).card < (active u).card := by
  have sub : active v ⊆ active u :=
    fun t ht => (mem_active _ _).mpr (((mem_active _ _).mp ht).trans_le (h t))
  exact card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨w,(mem_active _ _).mpr p,fun t => (lt_irrefl 0) (((mem_active _ _).mp t).trans_eq z)⟩)

theorem trim {b : Mask Y d} {Q : Kernel Y d} {u : Path Y d → ℝ} (hu : 0 ≤ u)
    (hf : Hidden.Flow b Q u) (m : 0 < mass u) :
    ∃ T, Match b Q T ∧ Pure b T ∧
      ∃ (w : Path Y d) (δ : ℝ), 0 < δ ∧ 0 < u w ∧ δ*T.law.p w = u w ∧
        ∀ v, δ*T.law.p v ≤ u v := by
  obtain ⟨S,s,e⟩ := Hidden.disintegrate b Q hu hf
  obtain ⟨x,p⟩ := atom (draw S)
  refine ⟨enact b S x,enact_match s x,enact_pure _ _ _,remove_atom hu ?_⟩
  intro w a
  rw [e,← draw_p b S]
  exact mul_pos m (sum_pos' (fun j _ => mul_nonneg ((draw S).nn j)
    ((enact b S j).law.nn w)) ⟨x,mem_univ _,mul_pos p a⟩)

theorem sparse {b : Mask Y d} {Q : Kernel Y d} {u : Path Y d → ℝ}
    (hu : 0 ≤ u) (hf : Hidden.Flow b Q u) :
    ∃ (T : Path Y d → Kernel Y d) (v : Path Y d → ℝ),
      (∀ i, Match b Q (T i)) ∧ (∀ i, Pure b (T i)) ∧ 0 ≤ v ∧
      (∀ i, u i = 0 → v i = 0 ∧ Allowed b (T i) i) ∧
      ∀ w, u w = ∑ i, v i*(T i).law.p w := by
  generalize hk : (active u).card = k
  induction k using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases m : 0 < mass u
    · obtain ⟨S,s,a,i,δ,p,r,e,l⟩ := trim hu hf m
      let y := fun w => u w - δ*S.law.p w
      have hy : 0 ≤ y := fun w => sub_nonneg.mpr (l w)
      have sub : y ≤ u := fun w => sub_le_self _ (mul_nonneg p.le (S.law.nn _))
      have eq : y i = 0 := sub_eq_zero.mpr e.symm
      have flow : Hidden.Flow b Q y := by
        simpa only [one_smul,neg_smul,sub_eq_add_neg,y,Pi.add_def,Pi.neg_def,Pi.smul_def,
          smul_eq_mul] using Hidden.flow_linear hf (flow_kernel s) 1 (-δ)
      have lt := (shrink sub r eq).trans_eq hk
      obtain ⟨T,v,f,g,t,q,c⟩ := ih _ lt hy flow rfl
      let R (j : Path Y d) := if j=i then S else T j
      let μ (j : Path Y d) := if j=i then δ else v j
      refine ⟨R,μ,fun j => ?_,fun j => ?_,fun j => ?_,fun j z => ?_,fun w => ?_⟩
      · unfold R
        split
        · exact s
        · exact f j
      · unfold R
        split
        · exact a
        · exact g j
      · unfold μ
        split
        · exact p.le
        · exact t j
      · have ne : j ≠ i := by rintro rfl; exact r.ne' z
        have z' : y j = 0 := le_antisymm ((sub j).trans_eq z) (hy j)
        simpa only [R,μ,ite_eq_right ne] using q j z'
      · have zz := (q i eq).1
        have add (j : Path Y d) : μ j*(R j).law.p w =
            v j*(T j).law.p w + (if j=i then δ*S.law.p w else 0) := by
          by_cases ne : j=i
          · subst j
            simp [μ,R,zz]
          · simp [μ,R,ne]
        simp only [add,sum_add_distrib,← c,sum_ite_eq',mem_univ,ite_true]
        exact (sub_add_cancel _ _).symm
    · choose x h using enact_cover b Q
      refine ⟨fun i => enact b Q (x i),fun _ => 0,fun _ => enact_match (same b Q) _,
        fun _ => enact_pure _ _ _,le_rfl,fun i _ => ⟨rfl,h i⟩,fun w => ?_⟩
      have e := le_antisymm ((single_le_sum (s:=univ) (f:=u) (fun j _ => hu j)
        (mem_univ w)).trans (not_lt.mp m)) (hu w)
      simp [e]

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden Hidden.Signed
open scoped Classical
variable {Y I : Type} [Fintype Y] [Fintype I] [Nonempty I] {d n m : ℕ}

theorem compress {b : Mask Y d} {Q S : Kernel Y d} (h : Match b Q S) :
    ∃ (T : Path Y d → Kernel Y d) (μ : Prob (Path Y d)),
      (∀ i, Match b Q (T i)) ∧ (∀ i, Pure b (T i)) ∧
      (∀ w, ∃ i, Allowed b (T i) w) ∧ blend μ T = S.law := by
  obtain ⟨T,v,f,g,l,a,c⟩ := sparse S.law.nn (flow_kernel h)
  have t : (∑ i, v i) = 1 := by
    have z := S.law.sum
    simp only [c] at z
    rw [sum_comm] at z
    simpa only [← mul_sum,Prob.sum,mul_one] using z
  let μ : Prob (Path Y d) := ⟨v,l,t⟩
  refine ⟨T,μ,f,g,fun w => ?_,?_⟩
  · by_cases z : S.law.p w = 0
    · exact ⟨w,(a w z).2⟩
    obtain ⟨j,_,p⟩ := exists_ne_zero_of_sum_ne_zero ((c w).symm.trans_ne z)
    have q : 0 < (T j).law.p w :=
      lt_of_le_of_ne ((T j).law.nn w) (fun e => p (by rw [← e,mul_zero]))
    exact ⟨j,positive_allowed (g j) q⟩
  · ext w
    rw [blend_p]
    exact (c w).symm

theorem finite_paths {b : Mask Y d} {Q S : Kernel Y d}
    (hs : Match b Q S) (z : Prob (Path Y d))
    (a : 0 < m) (h : m*Fintype.card (Path Y d) ≤ Fintype.card I)
    {r α : ℝ} (hr : z.tv S.law + penalty I (Path Y d) m*(1-z.tv S.law) ≤ r)
    {g : (Fin n → I × Path Y d) → ℝ} (hg : ∀ x, UnitI (g x)) (hv : Valid b Q r α g) :
    ((fresh (I:=I) z).iid n).mean g ≤ α + error I n m := by
  obtain ⟨T,μ,f,k,c,e⟩ := compress hs
  have : Nonempty (Path Y d) := ⟨(atom μ).choose⟩
  apply finite_weights f k c z μ a h _ hg hv
  rw [e]
  exact hr

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real
open scoped Classical
variable {J Ω Γ : Type}

theorem mult_mono (s : Finset J) {f g : J → ℝ} (h : 0 ≤ f) (l : f ≤ g) :
    (∏ j ∈ s, f j) ≤ (∏ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj,prod_insert hj]
    exact mul_le_mul (l j) ih (prod_nonneg (fun i _ => h i)) ((h j).trans (l j))

variable [Fintype J] [Fintype Ω] [Fintype Γ]

theorem product_tv (p q : J → Prob Ω) :
    (independent p).tv (independent q) ≤ 1 - ∏ j, (1 - (p j).tv (q j)) := by
  simp only [Prob.tv,sub_sub_cancel]
  apply sub_le_sub_left
  rw [Fintype.prod_sum (fun j w => min ((p j).p w) ((q j).p w))]
  apply sum_le_sum
  intro x _
  have h : (0 : J → ℝ) ≤ fun j => min ((p j).p (x j)) ((q j).p (x j)) :=
    fun j => le_min ((p j).nn _) ((q j).nn _)
  exact le_min (mult_mono _ h (fun _ => min_le_left _ _))
    (mult_mono _ h (fun _ => min_le_right _ _))

theorem iid_tv (p q : Prob Ω) (n : ℕ) :
    (p.iid n).tv (q.iid n) ≤ 1-(1-p.tv q)^n ∧ 1-(1-p.tv q)^n ≤ n*p.tv q := by
  have t : (p.iid n).tv (q.iid n) ≤ 1-(1-p.tv q)^n := by
    simp only [Prob.tv,sub_sub_cancel]
    apply sub_le_sub_left
    have k := Fintype.prod_sum (fun _ : Fin n => fun w => min (p.p w) (q.p w))
    rw [prod_const,card_univ,Fintype.card_fin] at k
    rw [k]
    apply sum_le_sum
    intro x _
    have l : (0 : Fin n → ℝ) ≤ fun j => min (p.p (x j)) (q.p (x j)) :=
      fun j => le_min (p.nn _) (q.nn _)
    exact le_min (mult_mono _ l (fun _ => min_le_left _ _))
      (mult_mono _ l (fun _ => min_le_right _ _))
  have h : -2 ≤ -(p.tv q) := by linarith [p.tv_one q]
  have u := one_add_mul_le_pow h n
  rw [← sub_eq_add_neg] at u
  exact ⟨t,by linarith only [u]⟩

theorem postprocess (p q : Prob Ω) (f : Ω → Prob Γ) :
    ((p.pair f).push Prod.snd).tv ((q.pair f).push Prod.snd) ≤ p.tv q := by
  obtain ⟨g,h,e,_⟩ := (((p.pair f).push Prod.snd)).best_test ((q.pair f).push Prod.snd)
  rw [← e,Prob.push_mean,Prob.push_mean,Prob.mean_pair,Prob.mean_pair]
  have b (w : Ω) := (f w).mean_bound (f:=g) fun x => ⟨h.1 x,h.2 x⟩
  exact p.test_le q (f:=fun w => (f w).mean g) ⟨fun x => (b x).1,fun x => (b x).2⟩

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real
open scoped Classical

def agree {Ω : Type} (x : Fin 2 → Ω) : ℝ := if x 1 = x 0 then 1 else 0

theorem agree_mean {Ω : Type} [Fintype Ω] (p : Prob Ω) :
    (p.iid 2).mean agree = concentration p := by
  rw [p.iid_cons (n:=1) agree]
  change p.mean (fun a => (p.iid 1).mean
    (fun x => if x 0 = a then 1 else 0)) = _
  have h (a : Ω) : (p.iid 1).mean (fun x => if x 0 = a then 1 else 0) = p.p a := by
    rw [p.mean_coord 0 (fun y => if y=a then (1:ℝ) else 0)]
    simp [Prob.mean,cost]
  simp only [h]
  simp only [concentration,Prob.mean,cost,sq]

variable {I : Type}

def mismatch (x : Fin 2 → I × I) :=
  agree (fun j => (x j).1) + agree (fun j => (x j).2) - 2*agree x

theorem mismatch_unit (x : Fin 2 → I × I) : UnitI (mismatch x) := by
  by_cases a : (x 1).1 = (x 0).1
  · by_cases b : (x 1).2 = (x 0).2
    · norm_num [mismatch,UnitI,agree,a,b,Prod.ext_iff]
    · norm_num [mismatch,UnitI,agree,a,b,Prod.ext_iff]
  · by_cases b : (x 1).2 = (x 0).2
    · norm_num [mismatch,UnitI,agree,a,b,Prod.ext_iff]
    · norm_num [mismatch,UnitI,agree,a,b,Prod.ext_iff]

theorem mismatch_zero (x : Fin 2 → I) (σ : Equiv.Perm I) :
    mismatch (fun j => (σ (x j),x j)) = 0 := by
  simp only [mismatch,agree,Prod.mk.injEq,Equiv.apply_eq_iff_eq,and_self]
  ring

variable [Fintype I] [Nonempty I]

def diagonal (I : Type) [Fintype I] [Nonempty I] :=
  (Prob.uniform I).push fun i => (i,i)

theorem diagonal_fst (I : Type) [Fintype I] [Nonempty I] :
    (diagonal I).push Prod.fst = Prob.uniform I := by
  apply Prob.mean_ext
  intro g
  rw [Prob.push_mean,diagonal,Prob.push_mean]

theorem diagonal_snd (I : Type) [Fintype I] [Nonempty I] :
    (diagonal I).push Prod.snd = Prob.uniform I := by
  apply Prob.mean_ext
  intro g
  rw [Prob.push_mean,diagonal,Prob.push_mean]

theorem shuffled_zero (I : Type) [Fintype I] [Nonempty I] :
    (shuffled (diagonal I) 2).mean mismatch = 0 := by
  rw [shuffled_mean]
  have h (σ : Equiv.Perm I) :
      (((diagonal I).push (rename σ)).iid 2).mean mismatch = 0 := by
    rw [iid_map,diagonal,iid_map]
    exact (((Prob.uniform I).iid 2).congr (fun x => mismatch_zero x σ)).trans (Prob.const _ _)
  simp only [h,Prob.const]

theorem fresh_mismatch (I : Type) [Fintype I] [Nonempty I] :
    ((fresh (I:=I) (Prob.uniform I)).iid 2).mean mismatch =
      2*(1-1/(Fintype.card I:ℝ))/(Fintype.card I:ℝ) := by
  let p := fresh (I:=I) (Prob.uniform I)
  have u : p = Prob.uniform (I × I) := by
    ext x
    simp only [p,fresh,Prob.uniform,Prob.pair,Fintype.card_prod,Nat.cast_mul]
    simp [div_eq_mul_inv]
  have a : p.push Prod.fst = Prob.uniform I := by
    apply Prob.mean_ext
    intro g
    rw [Prob.push_mean]
    simp only [p,fresh,Prob.mean_pair,Prob.const]
  have b : p.push Prod.snd = Prob.uniform I := by
    apply Prob.mean_ext
    intro g
    rw [Prob.push_mean]
    simp only [p,fresh,Prob.mean_pair,Prob.const]
  change (p.iid 2).mean _ = _
  unfold mismatch
  rw [Prob.mean_sub,Prob.mean_add,Prob.mean_mul,← iid_map p Prod.fst agree,
    ← iid_map p Prod.snd agree,a,b,u,agree_mean,agree_mean,uniform_concentration,
    uniform_concentration,Fintype.card_prod,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem birthday_sharp (I : Type) [Fintype I] [Nonempty I] :
    2*(1-1/(Fintype.card I:ℝ))/(Fintype.card I:ℝ) ≤
        ((fresh (I:=I) (Prob.uniform I)).iid 2).tv (shuffled (diagonal I) 2) ∧
      ((fresh (I:=I) (Prob.uniform I)).iid 2).tv (shuffled (diagonal I) 2) ≤
        2/(Fintype.card I:ℝ) := by
  constructor
  · have h := ((fresh (I:=I) (Prob.uniform I)).iid 2).test_le (shuffled (diagonal I) 2)
      (f:=mismatch) ⟨fun x => (mismatch_unit x).1,fun x => (mismatch_unit x).2⟩
    rw [shuffled_zero,fresh_mismatch,sub_zero] at h
    exact h
  · have h := shuffle_bound (diagonal I) 2
    rw [diagonal_fst,diagonal_snd,uniform_concentration,Nat.choose_self,Nat.cast_one] at h
    exact h.trans_eq (by ring)

end
end Credit.Many

#print axioms Credit.Many.birthday
#print axioms Credit.Many.uniform_concentration
#print axioms Credit.Many.iid_map
#print axioms Credit.Many.extend
#print axioms Credit.Many.sym_distinct
#print axioms Credit.Many.sym_bound
#print axioms Credit.Many.old_score
#print axioms Credit.Many.new_score
#print axioms Credit.Many.shuffle_bound
#print axioms Credit.Many.split_snd
#print axioms Credit.Many.split_support
#print axioms Credit.Many.align
#print axioms Credit.Many.split_tv
#print axioms Credit.Many.positive_allowed
#print axioms Credit.Many.support_flow
#print axioms Credit.Many.realize
#print axioms Credit.Many.cover
#print axioms Credit.Many.tv_rename
#print axioms Credit.Many.rename_model
#print axioms Credit.Many.transfer
#print axioms Credit.Many.allocate_mean
#print axioms Credit.Many.allocate_concentration
#print axioms Credit.Many.allocate_tv
#print axioms Credit.Many.finite_types
#print axioms Credit.Many.independent_mean
#print axioms Credit.Many.enact_match
#print axioms Credit.Many.enact_pure
#print axioms Credit.Many.enact_cover
#print axioms Credit.Many.draw_p
#print axioms Credit.Many.decomposition
#print axioms Credit.Many.counts
#print axioms Credit.Many.assign
#print axioms Credit.Many.round_types
#print axioms Credit.Many.collision_control
#print axioms Credit.Many.tv_rounded
#print axioms Credit.Many.finite_weights
#print axioms Credit.Many.finite_records
#print axioms Credit.Many.ceiling
#print axioms Credit.Many.confidence
#print axioms Credit.Many.expectation
#print axioms Credit.Many.trim
#print axioms Credit.Many.sparse
#print axioms Credit.Many.compress
#print axioms Credit.Many.finite_paths
#print axioms Credit.Many.product_tv
#print axioms Credit.Many.iid_tv
#print axioms Credit.Many.postprocess
#print axioms Credit.Many.birthday_sharp
