import ManyRecords

namespace Credit.Many
noncomputable section
open Finset Real
open scoped Classical
variable {J : Type} [Fintype J] {u c : J → ℝ}

def below (u c : J → ℝ) (t : ℝ) (i : J) := if c i < t then u i else 0
def upto (u c : J → ℝ) (t : ℝ) (i : J) := if c i ≤ t then u i else 0

theorem threshold (hu : 0 ≤ u) (h : 1 ≤ mass u) (c : J → ℝ) :
    ∃ j, mass (below u c (c j)) < 1 ∧ 1 ≤ mass (upto u c (c j)) := by
  obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one h))
  obtain ⟨im,_,hm⟩ := exists_max_image univ c ⟨i,mem_univ i⟩
  let s := univ.filter fun j => 1 ≤ mass (upto u c (c j))
  have ei : upto u c (c im) = u := funext fun j => ite_eq_left (hm j (mem_univ _))
  obtain ⟨j,hj,lj⟩ := exists_min_image s c
    ⟨im,mem_filter.mpr ⟨mem_univ _,by rw [ei]; exact h⟩⟩
  refine ⟨j,?_,(mem_filter.mp hj).2⟩
  let t := univ.filter fun k => c k < c j
  by_cases e : t.Nonempty
  · obtain ⟨k,kt,q⟩ := exists_max_image t c e
    have l : mass (below u c (c j)) ≤ mass (upto u c (c k)) := by
      apply mass_mono
      intro v
      unfold below upto
      by_cases a : c v < c j
      · rw [ite_eq_left a,ite_eq_left (q v (mem_filter.mpr ⟨mem_univ _,a⟩))]
      · rw [ite_eq_right a]
        split
        · exact hu v
        · exact le_rfl
    refine lt_of_not_ge fun a => ?_
    exact (not_le.mpr (mem_filter.mp kt).2)
      (lj k (mem_filter.mpr ⟨mem_univ _,a.trans l⟩))
  · have z (v : J) : ¬ c v < c j :=
      fun a => e ⟨v,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    simp only [mass,below,ite_eq_right (z _),sum_const_zero,zero_lt_one]

theorem first_slice (hu : 0 ≤ u) (h : 1 ≤ mass u) (c : J → ℝ) :
    ∃ (j : J) (p : Prob J), p.p ≤ u ∧
      (∀ i, 0 < p.p i → c i ≤ c j) ∧ (∀ i, p.p i < u i → c j ≤ c i) := by
  obtain ⟨j,l,r⟩ := threshold hu h c
  let a := below u c (c j)
  let b := upto u c (c j)
  let t := (1-mass a)/(mass b-mass a)
  have k : 0 < mass b - mass a := sub_pos.mpr (l.trans_le r)
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr l.le) k.le
  have t1 : t ≤ 1 := (div_le_one k).mpr (sub_le_sub_right r _)
  let v := (1-t) • a + t • b
  have z : mass v = 1 := by
    rw [show v = _ from rfl,linear_mass]
    have e : t*(mass b-mass a) = 1-mass a := div_mul_cancel₀ _ k.ne'
    linarith only [e]
  have eq (i : J) : v i = (1-t)*a i+t*b i := rfl
  have nn (i : J) : 0 ≤ v i := by
    rw [eq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t1) (by
      unfold a below
      split
      · exact hu i
      · exact le_rfl)) (mul_nonneg t0 (by
      unfold b upto
      split
      · exact hu i
      · exact le_rfl))
  let p : Prob J := ⟨v,nn,z⟩
  refine ⟨j,p,fun i => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · have a1 : a i ≤ u i := by
      unfold a below
      split
      · exact le_rfl
      · exact hu i
    have b1 : b i ≤ u i := by
      unfold b upto
      split
      · exact le_rfl
      · exact hu i
    exact (add_le_add (mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr t1))
      (mul_le_mul_of_nonneg_left b1 t0)).trans_eq (by ring)
  · by_contra! q
    change 0 < v i at hi
    simp [eq,a,b,below,upto,not_lt_of_ge q.le,not_le.mpr q] at hi
  · by_contra! q
    change v i < u i at hi
    rw [eq,show a i = u i from ite_eq_left q,show b i = u i from ite_eq_left q.le] at hi
    linarith only [hi]

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real
open scoped Classical
variable {J : Type} [Fintype J] {u c : J → ℝ}

theorem on_support (p : Prob J) {f g : J → ℝ} (h : ∀ j, 0 < p.p j → f j ≤ g j) :
    p.mean f ≤ p.mean g := by
  apply sum_le_sum
  intro j _
  by_cases e : 0 < p.p j
  · exact mul_le_mul_of_nonneg_left (h j e) e.le
  · rw [le_antisymm (not_lt.mp e) (p.nn j),zero_mul,zero_mul]

theorem slices (k : ℕ) (hu : 0 ≤ u) (h : mass u = k) (hc : ∀ i, UnitI (c i))
    {l : ℝ} (hl : UnitI l) (lo : ∀ i, 0 < u i → l ≤ c i) :
    ∃ (p : Fin k → Prob J) (a : Fin k → ℝ), (∀ i, ∑ j, (p j).p i = u i) ∧
      (∀ j, UnitI (a j)) ∧ (∀ j i, 0 < (p j).p i → a j ≤ c i) ∧
      cost u c ≤ (∑ j, a j)+(1-l) := by
  induction k generalizing u l with
  | zero =>
    have e : u = 0 := by
      funext i
      have m : mass u = 0 := h.trans (Nat.cast_zero)
      exact le_antisymm ((single_le_sum (f:=u) (fun j _ => hu j)
        (mem_univ i)).trans_eq m) (hu i)
    refine ⟨Fin.elim0,Fin.elim0,fun i => ?_,fun j => Fin.elim0 j,
      fun j => Fin.elim0 j,?_⟩
    · simp [e]
    · simpa [e,cost] using sub_nonneg.mpr hl.2
  | succ k ih =>
    have m : 1 ≤ mass u := by rw [h,Nat.cast_succ]; simp
    obtain ⟨t,r,le,p,q⟩ := first_slice hu m c
    let v := fun i => u i - r.p i
    have z : 0 ≤ v := fun i => sub_nonneg.mpr (le i)
    have s : mass v = k := by
      rw [mass]
      simp only [v,sum_sub_distrib,r.sum,show ∑ i, u i = ↑(k+1) from h,Nat.cast_succ,
        add_sub_cancel_right]
    obtain ⟨π,a,A,B,C,D⟩ := ih z s (hc t) (fun i e => q i (sub_pos.mp e))
    refine ⟨Fin.cons r π,Fin.cons l a,fun i => ?_,?_,?_,?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,A,v,add_sub_cancel]
    · intro j
      cases j using Fin.cases with
      | zero => exact hl
      | succ j => exact B j
    · intro j i
      cases j using Fin.cases with
      | zero => exact fun e => lo i (lt_of_lt_of_le e (le i))
      | succ j => exact C j i
    · have e : cost v c = cost u c-r.mean c := by
        simp only [v,cost,Prob.mean,sub_mul,sum_sub_distrib]
      have f : r.mean c ≤ c t := (on_support r (g:=fun _ => c t) p).trans_eq (r.const _)
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      linarith only [D,e,f]

theorem strata (k : ℕ) (v : Prob J) (hc : ∀ i, UnitI (c i)) :
    ∃ (p : Fin k → Prob J) (a : Fin k → ℝ), (∀ i, ∑ j, (p j).p i = k*v.p i) ∧
      (∀ j, UnitI (a j)) ∧ (∀ j i, 0 < (p j).p i → a j ≤ c i) ∧
      k*v.mean c ≤ (∑ j, a j)+1 := by
  let u := fun i => (k:ℝ)*v.p i
  have z : 0 ≤ u := fun i => mul_nonneg (Nat.cast_nonneg _) (v.nn _)
  have h : mass u = k := by simp only [mass,u,← mul_sum,v.sum,mul_one]
  obtain ⟨p,a,A,B,C,D⟩ := slices k z h hc (l:=0)
    ⟨le_rfl,zero_le_one⟩ (fun i _ => (hc i).1)
  refine ⟨p,a,A,B,C,?_⟩
  simpa only [Prob.mean,cost,u,mul_assoc,← mul_sum,sub_zero] using D

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real
open scoped Classical
variable {I J Ω : Type} [Fintype I] [Fintype J] {n : ℕ}

theorem independent_mul (π : I → Prob J) (g : I → J → ℝ) :
    (independent π).mean (fun s => ∏ i, g i (s i)) = ∏ i, (π i).mean (g i) := by
  simp only [independent,Prob.mean,cost,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => (π i).p j*g i j)).symm

theorem independent_distinct (π : I → Prob J) {x : Fin n → I}
    (hx : Function.Injective x) (g : Fin n → J → ℝ) :
    (independent π).mean (fun s => ∏ j, g j (s (x j))) =
      ∏ j, (π (x j)).mean (g j) := by
  let f (i : I) (t : J) := ∏ j, if i = x j then g j t else 1
  have e (s : I → J) : (∏ j, g j (s (x j))) = ∏ i, f i (s i) := by
    unfold f
    rw [prod_comm]
    simp
  have k (i : I) : (π i).mean (f i) =
      ∏ j, if i = x j then (π i).mean (g j) else 1 := by
    by_cases h : ∃ j, i = x j
    · obtain ⟨v,rfl⟩ := h
      have t : f (x v) = g v := by
        funext a
        simp only [f,hx.eq_iff,Fintype.prod_ite_eq]
      simp only [t,hx.eq_iff,Fintype.prod_ite_eq]
    · push Not at h
      have t : f i = fun _ => 1 := by funext a; simp [f,h]
      simp [t,h,Prob.const]
  simp only [e,independent_mul,k]
  rw [prod_comm]
  simp

def clean (g : (Fin n → I × Ω) → ℝ) (x : Fin n → I × Ω) :=
  if Function.Injective (fun j => (x j).1) then g x else 0

omit [Fintype I] in
theorem clean_unit {g : (Fin n → I × Ω) → ℝ} (hg : ∀ x, UnitI (g x))
    (x : Fin n → I × Ω) : UnitI (clean g x) := by
  unfold clean
  split
  · exact hg x
  · exact ⟨le_rfl,zero_le_one⟩

omit [Fintype I] in
theorem clean_le {g : (Fin n → I × Ω) → ℝ} (hg : ∀ x, UnitI (g x))
    (x : Fin n → I × Ω) : clean g x ≤ g x := by
  unfold clean
  split
  · exact le_rfl
  · exact (hg x).1

variable [Fintype Ω]

def avg (v : Prob J) (q : J → Prob Ω) := (v.pair q).push Prod.snd

theorem avg_p (v : Prob J) (q : J → Prob Ω) (w : Ω) :
    (avg v q).p w = v.mean (fun j => (q j).p w) := by
  rw [avg,marginal]
  rfl

def redraw (u : Prob I) (π : I → Prob J) (p : I → J → Prob Ω) :=
  u.pair fun i => avg (π i) (p i)

def fixed (u : Prob I) (p : I → J → Prob Ω) (s : I → J) :=
  u.pair fun i => p i (s i)

theorem redraw_eq (u : Prob I) (π : I → Prob J) (p : I → J → Prob Ω)
    (σ : Equiv.Perm I) (g : (Fin n → I × Ω) → ℝ) :
    (((redraw u π p).push (rename σ)).iid n).mean (clean g) =
      (independent π).mean (fun s =>
        (((fixed u p s).push (rename σ)).iid n).mean (clean g)) := by
  let F := fun x : Fin n → I × Ω => clean g (fun j => rename σ (x j))
  simp only [iid_map]
  change ((redraw u π p).iid n).mean F =
    (independent π).mean (fun s => ((fixed u p s).iid n).mean F)
  change (∑ x, ((redraw u π p).iid n).p x*F x) =
    (independent π).mean (fun s => ∑ x, ((fixed u p s).iid n).p x*F x)
  rw [Prob.mean_sum]
  apply sum_congr rfl
  intro x _
  rw [Prob.mul_mean]
  by_cases hx : Function.Injective (fun j => (x j).1)
  · let h (j : Fin n) (t : J) := u.p (x j).1 * (p (x j).1 t).p (x j).2
    have r := independent_distinct π hx h
    simp only [h,Prob.mean_mul] at r
    simp only [Prob.iid,redraw,fixed,Prob.pair,avg_p,r]
  · have e : F x = 0 := by
      refine ite_eq_right (fun a => hx ?_)
      exact fun i j e => a (congrArg σ e)
    rw [e,mul_zero,mul_zero]

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden
open scoped Classical
variable {I J Ω Y : Type} [Fintype I] {d n : ℕ}

theorem sym_clean {g : (Fin n → I × Ω) → ℝ} (hg : ∀ x, UnitI (g x))
    (x y : Fin n → I) (w : Fin n → Ω) :
    sym g x w ≤ sym (clean g) y w + (clash x+clash y) := by
  by_cases hy : Function.Injective y
  · have e : sym (clean g) y w = sym g y w := by
      apply Prob.congr
      intro σ
      exact ite_eq_left (σ.injective.comp hy)
    rw [e]
    exact sym_bound hg _ _ _
  · have l := (sym_unit hg x w).2
    have u := (sym_unit (clean_unit hg) y w).1
    have k : clash y = 1 := ite_eq_right hy
    linarith only [l,u,k,clash_nn x]

variable [Nonempty I] [Fintype J] [Fintype Ω] [Fintype Y]

theorem transfer_clean (A : Prob (I × Ω)) {g : (Fin n → I × Ω) → ℝ}
    (hg : ∀ x, UnitI (g x)) {α : ℝ}
    (h : ∀ σ, ((A.push (rename σ)).iid n).mean (clean g) ≤ α) :
    ((fresh (I:=I) (A.push Prod.snd)).iid n).mean g ≤ α +
      (n.choose 2:ℝ)*(1/(Fintype.card I:ℝ)+concentration (A.push Prod.fst)) := by
  have a : (shuffled A n).mean (clean g) ≤ α := by
    rw [shuffled_mean]
    exact ((Prob.uniform (Equiv.Perm I)).mono h).trans_eq (Prob.const _ _)
  have u := ((source A).iid n).mono (fun x =>
    sym_clean hg (fun j => (x j).2) (fun j => (x j).1.1) (fun j => (x j).1.2))
  rw [Prob.mean_add,Prob.mean_add,new_score,old_score,
    ← iid_map (source A) Prod.snd clash,
    ← iid_map (source A) (fun v => v.1.1) clash,new_law,old_law] at u
  rw [mul_add,← uniform_concentration]
  exact u.trans (add_le_add a (add_le_add (birthday _ _) (birthday _ _)))

omit [Nonempty I] in
theorem all_positive {π : I → Prob J} {s : I → J} (h : 0 < (independent π).p s)
    (i : I) : 0 < (π i).p (s i) := by
  by_contra! e
  have z := le_antisymm e ((π i).nn _)
  exact h.ne' (prod_eq_zero (mem_univ i) z)

omit [Nonempty I] in
theorem redraw_fst (u : Prob I) (π : I → Prob J) (p : I → J → Prob Ω) :
    (redraw u π p).push Prod.fst = u := by
  ext i
  rw [first_mass]
  simp only [redraw,Prob.pair,← mul_sum,Prob.sum,mul_one]

theorem mixture (u : Prob I) (π : I → Prob J) (P T : I → J → Kernel Y d)
    {b : Mask Y d} {Q : Kernel Y d} (hm : ∀ i j, Match b Q (T i j))
    (hc : ∀ i j, Common b (P i j) (T i j)) {z : Prob (Path Y d)}
    (hz : (redraw u π (fun i j => (P i j).law)).push Prod.snd = z)
    {r α : ℝ} (hr : ∀ s : I → J, (∀ i, 0 < (π i).p (s i)) →
      (world u (fun i => P i (s i))).tv (model (fun i => T i (s i))) ≤ r)
    {g : (Fin n → I × Path Y d) → ℝ} (hg : ∀ x, UnitI (g x))
    (hv : Valid b Q r α g) :
    ((fresh (I:=I) z).iid n).mean g ≤ α +
      (n.choose 2:ℝ)*(1/(Fintype.card I:ℝ)+concentration u) := by
  let p := fun i j => (P i j).law
  have a (σ : Equiv.Perm I) :
      (((redraw u π p).push (rename σ)).iid n).mean (clean g) ≤ α := by
    rw [redraw_eq]
    refine (on_support (independent π) (g:=fun _ => α) ?_).trans_eq (Prob.const _ _)
    intro s hs
    let A := fun i => P i (s i)
    let B := fun i => T i (s i)
    have t := (tv_rename (world u A) (model B) σ).trans_le (hr s (all_positive hs))
    rw [rename_world,rename_model] at t
    apply le_trans (Prob.mono _ (clean_le hg))
    change (((world u A).push (rename σ)).iid n).mean g ≤ α
    rw [rename_world]
    exact hv _ _ _ (fun i => hm (σ.symm i) _) (fun i => hc (σ.symm i) _) t
  have h := transfer_clean (redraw u π p) hg a
  rw [hz,redraw_fst] at h
  exact h

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden Hidden.Signed
open scoped Classical
variable {Y J : Type} [Fintype Y] [Fintype J] {d : ℕ}

def free (Y : Type) : (d : ℕ) → Mask Y d
  | 0 => ()
  | k+1 => (true,fun _ => free Y k)

theorem free_flow (Q : Kernel Y d) (u : Path Y d → ℝ) : Hidden.Flow (free Y d) Q u := by
  induction d with
  | zero => trivial
  | succ d ih =>
    intro j
    refine ⟨fun h => ?_,ih _ _⟩
    change true = false at h
    contradiction

theorem normalize (Q : Kernel Y d) {u : Path Y d → ℝ} (hu : 0 ≤ u) :
    ∃ P : Kernel Y d, ∀ w, u w = mass u * P.law.p w := by
  obtain ⟨P,_,p⟩ := Hidden.disintegrate _ Q hu (free_flow Q u)
  exact ⟨P,p⟩

theorem keep {b : Mask Y d} {T : J → Kernel Y d} (hp : ∀ j, Pure b (T j))
    (v : Prob J) (z : Prob (Path Y d)) :
    ∃ (P : J → Kernel Y d) (c : J → ℝ), (∀ j, Common b (P j) (T j)) ∧
      (∀ j, UnitI (c j)) ∧ (∀ j w, c j*(P j).law.p w ≤ (T j).law.p w) ∧
      v.mean c = 1-z.tv (blend v T) ∧
      ∀ w, v.mean (fun j => c j*(P j).law.p w) ≤ z.p w := by
  let W := blend v T
  let a (w : Path Y d) := min (z.p w) (W.p w) / W.p w
  have h0 (w) : 0 ≤ a w := div_nonneg (le_min (z.nn _) (W.nn _)) (W.nn _)
  have h1 (w) : a w ≤ 1 := by
    by_cases h : 0 < W.p w
    · exact (div_le_one h).mpr (min_le_right _ _)
    · simp [a,le_antisymm (not_lt.mp h) (W.nn w)]
  have he (w) : a w * W.p w = min (z.p w) (W.p w) := by
    by_cases h : W.p w = 0
    · rw [h,mul_zero,min_eq_right (z.nn _)]
    · exact div_mul_cancel₀ _ h
  let u (j : J) (w : Path Y d) := a w*(T j).law.p w
  let c (j : J) := mass (u j)
  have nn (j) : 0 ≤ u j := fun w => mul_nonneg (h0 _) ((T j).law.nn _)
  have le (j) : u j ≤ (T j).law.p := fun w =>
    mul_le_of_le_one_left ((T j).law.nn _) (h1 w)
  choose P k e using fun j => thin_kernel (hp j) (Signed.self b (T j)) (nn j) (le j)
  have eq (w) : v.mean (fun j => u j w) = min (z.p w) (W.p w) := by
    change v.mean (fun j => a w*(T j).law.p w) = _
    rw [Prob.mean_mul,← blend_p]
    exact he w
  refine ⟨P,c,k,fun j => ?_,fun j w => (e j w).symm.trans_le (le j w),?_,fun w => ?_⟩
  · exact ⟨sum_nonneg (fun w _ => nn j w),(mass_mono (le j)).trans_eq (T j).law.sum⟩
  · simp only [c,mass,Prob.mean_sum,eq,Prob.tv,sub_sub_cancel,W]
  · exact (v.congr (fun j => (e j w).symm)).trans_le
      ((eq w).trans_le (min_le_left _ _))

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real
open scoped Classical
variable {k m : ℕ}

abbrev Cells (k m : ℕ) := Fin k ⊕ Fin m

def count (k m : ℕ) := (k:ℝ)+(m:ℝ)

theorem card_cells (k m : ℕ) : (Fintype.card (Cells k m):ℝ) = count k m := by
  simp [Cells,count]

def reserved (k m : ℕ) (r : ℝ) := r+(1-r)*m/count k m+1/count k m

def residual (a : Fin k → ℝ) (m : ℕ) := 1 - ∑ i, a i/count k m

variable [NeZero m]

theorem count_pos (k m : ℕ) [NeZero m] : 0 < count k m := by
  have p : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  unfold count
  positivity

theorem common_mass {a : Fin k → ℝ} (h : ∀ i, UnitI (a i)) :
    (∑ i, a i/count k m) ≤ k/count k m := by
  refine le_trans (b:=∑ _ : Fin k, 1 / count k m) (sum_le_sum fun i _ =>
    div_le_div_of_nonneg_right (h i).2 (count_pos _ _).le) ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div]
  exact le_rfl

theorem residual_nn {a : Fin k → ℝ} (h : ∀ i, UnitI (a i)) : 0 ≤ residual a m :=
  sub_nonneg.mpr ((common_mass h).trans ((div_le_one (count_pos _ _)).mpr
    (le_add_of_nonneg_right (Nat.cast_nonneg _))))

theorem residual_le {a : Fin k → ℝ} {r : ℝ}
    (h : k*(1-r) ≤ (∑ i, a i)+1) : residual a m ≤ reserved k m r := by
  have p := count_pos k m
  unfold residual reserved
  rw [show (∑ i, a i/count k m) = (∑ i, a i)/count k m by
    simp only [div_eq_mul_inv,← sum_mul]]
  field_simp
  unfold count
  linarith only [h]

def cell_law {a : Fin k → ℝ} (h : ∀ i, UnitI (a i)) (m : ℕ) [NeZero m] :
    Prob (Cells k m) where
  p := Sum.elim (fun i => a i/count k m) (fun _ => residual a m/m)
  nn i := by
    cases i with
    | inl j => exact div_nonneg (h j).1 (count_pos _ _).le
    | inr j => exact div_nonneg (residual_nn h) (Nat.cast_nonneg _)
  sum := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have p : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    rw [mul_div_cancel₀ _ p,residual,add_sub_cancel]

theorem cell_collision {a : Fin k → ℝ} (h : ∀ i, UnitI (a i)) :
    concentration (cell_law h m) ≤ 1/count k m + (residual a m)^2/m := by
  have p : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have n := count_pos k m
  unfold concentration
  rw [Fintype.sum_sum_type]
  simp only [cell_law,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply add_le_add
  · have j (i : Fin k) : (a i/count k m)^2 ≤ a i/count k m * (1/count k m) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h i).2 n.le)
        (div_nonneg (h i).1 n.le)
    refine (sum_le_sum (s:=univ) fun i _ => j i).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (div_nonneg zero_le_one n.le)
      (sub_nonneg.mp (residual_nn h))
  · exact le_of_eq (by field_simp)

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real
open scoped Classical
variable {Y J : Type} [Fintype Y] [Fintype J] {d k m : ℕ}

theorem strata_mean {v : Prob J} {π : Fin k → Prob J}
    (h : ∀ t, ∑ i, (π i).p t = k*v.p t) (f : J → ℝ) :
    ∑ i, (π i).mean f = k*v.mean f := by
  simp only [Prob.mean,cost]
  rw [sum_comm]
  simp only [← sum_mul,h,mul_assoc,← mul_sum]

def served (π : Fin k → Prob J) (a : Fin k → ℝ) (m : ℕ) (P : J → Kernel Y d)
    (w : Path Y d) :=
  ∑ i, a i/count k m * (blend (π i) P).p w

theorem served_mass (π : Fin k → Prob J) (a : Fin k → ℝ) (m : ℕ) (P : J → Kernel Y d) :
    mass (served π a m P) = ∑ i, a i/count k m := by
  unfold mass served
  rw [sum_comm]
  simp only [← mul_sum,Prob.sum,mul_one]

variable [NeZero m]

theorem served_le {v : Prob J} {π : Fin k → Prob J} {a : Fin k → ℝ}
    {P : J → Kernel Y d} {z : Prob (Path Y d)} {c : J → ℝ}
    (h : ∀ t, ∑ i, (π i).p t = k*v.p t)
    (l : ∀ i t, 0 < (π i).p t → a i ≤ c t)
    (bound : ∀ w, v.mean (fun j => c j*(P j).law.p w) ≤ z.p w) :
    served π a m P ≤ z.p := by
  intro w
  let f := fun j => c j*(P j).law.p w
  have p := count_pos k m
  have u (i : Fin k) :
      a i/count k m * (blend (π i) P).p w ≤ 1/count k m * (π i).mean f := by
    rw [blend_p,show a i/count k m = 1/count k m * a i by ring,mul_assoc,
      ← Prob.mean_mul]
    exact mul_le_mul_of_nonneg_left (on_support (π i)
      (fun t q => mul_le_mul_of_nonneg_right (l i t q) ((P t).law.nn _)))
      (div_nonneg zero_le_one p.le)
  refine (sum_le_sum (s:=univ) (fun i _ => u i)).trans ?_
  rw [← mul_sum,strata_mean h,← mul_assoc]
  have kk : 1/count k m * k ≤ 1 := by
    rw [one_div,inv_mul_eq_div]
    exact (div_le_one p).mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_left (bound w)
    (mul_nonneg (div_nonneg zero_le_one p.le) (Nat.cast_nonneg _))).trans
      (mul_le_of_le_one_left (z.nn _) kk)

omit [NeZero m] in
theorem fill {π : Fin k → Prob J} {a : Fin k → ℝ} {P : J → Kernel Y d}
    {z : Prob (Path Y d)} (Q : Kernel Y d)
    (h : served π a m P ≤ z.p) :
    ∃ R : Kernel Y d, ∀ w, served π a m P w + residual a m * R.law.p w = z.p w := by
  let u := fun w => z.p w - served π a m P w
  have e : mass u = residual a m := by
    simp only [mass,u,sum_sub_distrib,z.sum]
    rw [← show mass (served π a m P) = ∑ w, served π a m P w from rfl,served_mass]
    rfl
  obtain ⟨R,l⟩ := normalize Q (u:=u) (fun w => sub_nonneg.mpr (h w))
  refine ⟨R,fun w => ?_⟩
  rw [← e,← l]
  exact add_sub_cancel _ _

theorem filled_snd (π : Fin k → Prob J) {a : Fin k → ℝ} (h : ∀ i, UnitI (a i))
    (v : Prob J) (P : J → Kernel Y d) (R : Kernel Y d)
    {z : Prob (Path Y d)} (e : ∀ w, served π a m P w + residual a m * R.law.p w = z.p w) :
    (redraw (cell_law h m) (Sum.elim π (fun _ => v))
      (fun i t => (Sum.elim (fun _ : Fin k => P) (fun _ : Fin m => fun _ => R) i t).law)).push
        Prod.snd = z := by
  ext w
  rw [marginal,Fintype.sum_sum_type]
  simp only [redraw,Prob.pair,cell_law,Sum.elim_inl,Sum.elim_inr,
    avg_p,Prob.const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have p : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [← mul_assoc,mul_div_cancel₀ _ p]
  simp only [← blend_p]
  exact e w

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden Hidden.Signed
open scoped Classical
variable {Y : Type} [Fintype Y] {d k m n : ℕ} [NeZero m]

theorem cell_tv {a : Fin k → ℝ} (h : ∀ i, UnitI (a i))
    (P T : Cells k m → Kernel Y d)
    (le : ∀ i w, a i*(P (.inl i)).law.p w ≤ (T (.inl i)).law.p w) :
    (world (cell_law h m) P).tv (model T) ≤ residual a m := by
  let A := world (cell_law h m) P
  let B := model T
  let f := fun i : Cells k m => ∑ w, min (A.p (i,w)) (B.p (i,w))
  have l (i : Fin k) (w) : A.p (.inl i,w) ≤ B.p (.inl i,w) := by
    change a i/count k m*(P (.inl i)).law.p w ≤
      1/(Fintype.card (Cells k m):ℝ)*(T (.inl i)).law.p w
    rw [card_cells,show a i/count k m = 1/count k m * a i by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le i w) (div_nonneg zero_le_one (count_pos _ _).le)
  have e (i : Fin k) : f (.inl i) = a i/count k m := by
    simp only [f,min_eq_left (l i _)]
    change (∑ w, a i/count k m*(P (.inl i)).law.p w) = _
    rw [← mul_sum,Prob.sum,mul_one]
  have z (i : Fin m) : 0 ≤ f (.inr i) := sum_nonneg
    (fun w _ => le_min (A.nn _) (B.nn _))
  rw [Prob.tv,residual,Fintype.sum_prod_type]
  apply sub_le_sub_left
  change (∑ i, a i/count k m) ≤ ∑ i, f i
  rw [Fintype.sum_sum_type]
  simp only [e]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => z i)

def dimensionError (k m n : ℕ) (r : ℝ) :=
  (n.choose 2:ℝ)*(2/count k m+(reserved k m r)^2/m)

theorem dimension_cells {b : Mask Y d} {Q S : Kernel Y d}
    (hs : Match b Q S) (z : Prob (Path Y d)) {r α : ℝ}
    (hr : reserved k m (z.tv S.law) ≤ r)
    {g : (Fin n → Cells k m × Path Y d) → ℝ}
    (hg : ∀ x, UnitI (g x)) (hv : Valid b Q r α g) :
    ((fresh (I:=Cells k m) z).iid n).mean g ≤ α + dimensionError k m n (z.tv S.law) := by
  let T := enact b S
  let v := draw S
  obtain ⟨P,c,common,cu,dom,avg,sub⟩ := keep (enact_pure b S) v z
  rw [decomposition] at avg
  obtain ⟨π,a,px,au,lo,upper⟩ := strata k v cu
  rw [avg] at upper
  have hi : residual a m ≤ reserved k m (z.tv S.law) := residual_le upper
  obtain ⟨R,fillR⟩ := fill Q (served_le (m:=m) px lo sub)
  let p := Sum.elim π (fun _ : Fin m => v)
  let A := Sum.elim (fun _ : Fin k => P) (fun _ : Fin m => fun _ => R)
  let B := Sum.elim (fun _ : Fin k => T) (fun _ : Fin m => fun _ => masked b R Q)
  have hm (i) (t) : Match b Q (B i t) := by
    cases i with
    | inl j => exact enact_match hs t
    | inr j => exact match_symm (masked_match b R Q)
  have hc (i) (t) : Common b (A i t) (B i t) := by
    cases i with
    | inl j => exact common t
    | inr j => exact masked_common b R Q
  have tv (s : Cells k m → Script Y d) (support : ∀ i, 0 < (p i).p (s i)) :
      (world (cell_law au m) (fun i => A i (s i))).tv (model (fun i => B i (s i))) ≤ r := by
    refine le_trans (cell_tv au _ _ ?_) (hi.trans hr)
    intro i w
    exact (mul_le_mul_of_nonneg_right (lo i _ (support (.inl i)))
      ((P (s (.inl i))).law.nn w)).trans (dom _ _)
  have bound := mixture (cell_law au m) p A B hm hc (filled_snd π au v P R fillR) tv hg hv
  rw [card_cells] at bound
  refine bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) _)
  have sqr := mul_self_le_mul_self (residual_nn au) hi
  rw [← sq,← sq] at sqr
  have t := (cell_collision (m:=m) au).trans
    (add_le_add_right (div_le_div_of_nonneg_right sqr (Nat.cast_nonneg m)) (1/count k m))
  exact (add_le_add_right t (1/count k m)).trans_eq (by ring)

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden
open scoped Classical
variable {I J Y Ω : Type} [Fintype I] [Fintype J] [Fintype Y] [Fintype Ω] {d n m : ℕ}

theorem push_equiv_tv (A B : Prob I) (e : I ≃ J) :
    (A.push e).tv (B.push e) = A.tv B := by
  have h (P : Prob I) (v : I) : (P.push e).p (e v) = P.p v := by
    simp [Prob.push]
  unfold Prob.tv
  congr 1
  symm
  apply Fintype.sum_equiv e
  intro i
  rw [h,h]

def relabel (e : I ≃ J) := Equiv.prodCongr e (Equiv.refl Ω)

theorem push_equiv_world (u : Prob I) (P : I → Kernel Y d) (e : I ≃ J) :
    (world u P).push (relabel e) = world (u.push e) (fun i => P (e.symm i)) := by
  apply Prob.mean_ext
  intro g
  rw [Prob.push_mean,world,world,Prob.mean_pair,Prob.mean_pair,Prob.push_mean]
  simp [relabel]

variable [Nonempty I] [Nonempty J]

theorem push_uniform (e : I ≃ J) : (Prob.uniform I).push e = Prob.uniform J := by
  apply Prob.mean_ext
  intro g
  rw [Prob.push_mean]
  apply Fintype.sum_equiv e
  intro i
  simp [Prob.uniform,Fintype.card_congr e]

theorem push_fresh (e : I ≃ J) (z : Prob Ω) :
    (fresh (I:=I) z).push (relabel e) = fresh (I:=J) z := by
  apply Prob.mean_ext
  intro g
  rw [Prob.push_mean,fresh,fresh,Prob.mean_pair,Prob.mean_pair,← push_uniform e,Prob.push_mean]
  rfl

theorem Valid.pullback {b : Mask Y d} {Q : Kernel Y d} {r α : ℝ}
    {g : (Fin n → J × Path Y d) → ℝ} (h : Valid b Q r α g) (e : I ≃ J) :
    Valid b Q r α (fun x => g (fun i => relabel e (x i))) := by
  intro u P T ht hc he
  have a := (push_equiv_tv (world u P) (model T) (relabel e)).trans_le he
  rw [model,push_equiv_world,push_equiv_world,push_uniform] at a
  rw [← iid_map (world u P) (relabel e) g,push_equiv_world]
  exact h _ _ _ (fun i => ht (e.symm i)) (fun i => hc (e.symm i)) a

def radius (N m : ℕ) (r : ℝ) := r+(1-r)*m/N+1/N
def loss (N m n : ℕ) (r : ℝ) := (n.choose 2:ℝ)*(2/N+(radius N m r)^2/m)

theorem dimension_free {b : Mask Y d} {Q S : Kernel Y d}
    (hs : Match b Q S) (z : Prob (Path Y d)) (hm : 0 < m) (l : m ≤ Fintype.card I)
    {r α : ℝ} (hr : radius (Fintype.card I) m (z.tv S.law) ≤ r)
    {g : (Fin n → I × Path Y d) → ℝ}
    (hg : ∀ x, UnitI (g x)) (hv : Valid b Q r α g) :
    ((fresh (I:=I) z).iid n).mean g ≤ α + loss (Fintype.card I) m n (z.tv S.law) := by
  have : NeZero m := ⟨hm.ne'⟩
  let k := Fintype.card I - m
  have t : k+m = Fintype.card I := Nat.sub_add_cancel l
  have c : Fintype.card (Cells k m) = Fintype.card I := by
    simp only [Cells,Fintype.card_sum,Fintype.card_fin,t]
  have f : count k m = (Fintype.card I:ℝ) := by rw [← card_cells,c]
  let e := Fintype.equivOfCardEq c
  have a : reserved k m (z.tv S.law) ≤ r := by
    rw [reserved,f]
    exact hr
  have q := dimension_cells hs z a (fun x => hg _) (hv.pullback e)
  rw [← iid_map (fresh (I:=Cells k m) z) (relabel e) g,push_fresh,
    dimensionError,reserved,f] at q
  exact q

end
end Credit.Many

namespace Credit.Many
noncomputable section
open Finset Real Hidden
open scoped Classical
variable {I Y : Type} [Fintype I] [Nonempty I] [Fintype Y] {d n m : ℕ}

def MeanValid (b : Mask Y d) (Q : Kernel Y d)
    (G : (Fin n → I × Path Y d) → ℝ) : Prop :=
  ∀ (u : Prob I) (P T : I → Kernel Y d),
    (∀ i, Match b Q (T i)) → (∀ i, Common b (P i) (T i)) →
    ((world u P).iid n).mean G ≤ (world u P).tv (model T)

def Exceeds {Ω : Type} (r : ℝ) (L : Ω → ℝ) (x : Ω) : ℝ :=
  if r < L x then 1 else 0

def LowerValid (b : Mask Y d) (Q : Kernel Y d) (α : ℝ)
    (L : (Fin n → I × Path Y d) → ℝ) : Prop :=
  ∀ (u : Prob I) (P T : I → Kernel Y d),
    (∀ i, Match b Q (T i)) → (∀ i, Common b (P i) (T i)) →
    ((world u P).iid n).mean (Exceeds ((world u P).tv (model T)) L) ≤ α

theorem normal_mean {Ω : Type} [Fintype Ω] (U : Prob Ω) (G : Ω → ℝ) (l s : ℝ) :
    U.mean (fun x => (G x-l)/s) = (U.mean G-l)/s := by
  rw [Prob.div_mean,Prob.mean_sub,Prob.const]

theorem MeanValid.test {b : Mask Y d} {Q : Kernel Y d}
    {G : (Fin n → I × Path Y d) → ℝ} (h : MeanValid b Q G)
    (r l : ℝ) {s : ℝ} (p : 0 < s) :
    Valid b Q r ((r-l)/s) (fun x => (G x-l)/s) := by
  intro u P T hm hc ht
  rw [normal_mean]
  exact div_le_div_of_nonneg_right (sub_le_sub_right ((h u P T hm hc).trans ht) l) p.le

theorem LowerValid.test {b : Mask Y d} {Q : Kernel Y d} {α : ℝ}
    {L : (Fin n → I × Path Y d) → ℝ} (h : LowerValid b Q α L) (r : ℝ) :
    Valid b Q r α (Exceeds r L) := by
  intro u P T hm hc ht
  refine le_trans (Prob.mono _ ?_) (h u P T hm hc)
  intro x
  unfold Exceeds
  by_cases e : r < L x
  · rw [ite_eq_left e,ite_eq_left (ht.trans_lt e)]
  · rw [ite_eq_right e]
    split <;> norm_num

theorem scaled_unit {x l s : ℝ} (p : 0 < s) (h : l ≤ x ∧ x ≤ l+s) :
    UnitI ((x-l)/s) :=
  ⟨div_nonneg (sub_nonneg.mpr h.1) p.le,(div_le_one p).mpr (by linarith only [h.2])⟩

theorem dimension_signed {b : Mask Y d} {Q S : Kernel Y d}
    (hs : Match b Q S) (z : Prob (Path Y d)) (hm : 0 < m) (h : m ≤ Fintype.card I)
    {G : (Fin n → I × Path Y d) → ℝ} {l s : ℝ} (p : 0 < s)
    (hg : ∀ x, l ≤ G x ∧ G x ≤ l+s) (hv : MeanValid b Q G) :
    ((fresh (I:=I) z).iid n).mean G ≤ radius (Fintype.card I) m (z.tv S.law)
      + s * loss (Fintype.card I) m n (z.tv S.law) := by
  have e := dimension_free hs z hm h le_rfl (fun x => scaled_unit p (hg x)) (hv.test _ l p)
  rw [normal_mean,div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne'] at e
  linarith only [e]

theorem dimension_confidence {b : Mask Y d} {Q S : Kernel Y d}
    (hs : Match b Q S) (z : Prob (Path Y d)) (hm : 0 < m) (h : m ≤ Fintype.card I)
    {L : (Fin n → I × Path Y d) → ℝ} {α : ℝ} (hv : LowerValid b Q α L) :
    ((fresh (I:=I) z).iid n).mean (Exceeds (radius (Fintype.card I) m (z.tv S.law)) L)
      ≤ α + loss (Fintype.card I) m n (z.tv S.law) := by
  apply dimension_free hs z hm h le_rfl _ (hv.test _)
  intro x
  unfold Exceeds
  split <;> norm_num [UnitI]

theorem signed_limit [Nonempty Y] {b : Mask Y d} {Q S : Kernel Y d}
    {z : Prob (Path Y d)} (hs : Match b Q S) {A l s : ℝ} (p : 0 < s)
    (h : ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
      ∃ G : (Fin n → Fin (N+1) × Path Y d) → ℝ,
        (∀ x, l ≤ G x ∧ G x ≤ l+s) ∧ MeanValid b Q G ∧
        A ≤ ((fresh (I:=Fin (N+1)) z).iid n).mean G) :
    A ≤ z.tv S.law := by
  apply expectation (n:=n) (l:=l) hs p
  intro r _ L
  obtain ⟨N,k,G,unit,hv,e⟩ := h L
  refine ⟨N,k,_,fun x => scaled_unit p (unit x),hv.test r l p,?_⟩
  rw [normal_mean]
  exact div_le_div_of_nonneg_right (sub_le_sub_right e l) p.le

end
end Credit.Many

#print axioms Credit.Many.threshold
#print axioms Credit.Many.first_slice
#print axioms Credit.Many.slices
#print axioms Credit.Many.strata
#print axioms Credit.Many.independent_mul
#print axioms Credit.Many.independent_distinct
#print axioms Credit.Many.redraw_eq
#print axioms Credit.Many.sym_clean
#print axioms Credit.Many.transfer_clean
#print axioms Credit.Many.mixture
#print axioms Credit.Many.normalize
#print axioms Credit.Many.keep
#print axioms Credit.Many.common_mass
#print axioms Credit.Many.residual_nn
#print axioms Credit.Many.residual_le
#print axioms Credit.Many.cell_collision
#print axioms Credit.Many.strata_mean
#print axioms Credit.Many.served_le
#print axioms Credit.Many.fill
#print axioms Credit.Many.filled_snd
#print axioms Credit.Many.cell_tv
#print axioms Credit.Many.dimension_cells
#print axioms Credit.Many.push_equiv_tv
#print axioms Credit.Many.Valid.pullback
#print axioms Credit.Many.dimension_free
#print axioms Credit.Many.MeanValid.test
#print axioms Credit.Many.LowerValid.test
#print axioms Credit.Many.dimension_signed
#print axioms Credit.Many.dimension_confidence
#print axioms Credit.Many.signed_limit
