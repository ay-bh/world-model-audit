import ProfileRecovery
import FiniteSwitch

namespace Credit.Hidden
noncomputable section
open Finset Real

def Mask (Y : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × (Y → Mask Y n)

variable {Y : Type} {n m : ℕ}

def hidden (b : Mask Y (n+1)) : Bool := Prod.fst b
def rest (b : Mask Y (n+1)) (j : Y) : Mask Y n := Prod.snd b j
def cut (g : Path Y (n+1) → ℝ) (j : Y) : Path Y n → ℝ := fun w => g (j,w)

variable [Fintype Y]

def Match : {n : ℕ} → Mask Y n → Kernel Y n → Kernel Y n → Prop
  | 0,_,_,_ => True
  | _+1,b,Q,T => (hidden b = false → T.row = Q.row) ∧
      ∀ j, Match (rest b j) (Q.next j) (T.next j)

theorem same (b : Mask Y n) (Q : Kernel Y n) : Match b Q Q := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => rfl,fun j => ih _ _⟩

variable [Nonempty Y]

def top (x : Y → ℝ) := univ.sup' univ_nonempty x
theorem le_top (x : Y → ℝ) (j : Y) : x j ≤ top x := le_sup' x (mem_univ j)

theorem top_at (x : Y → ℝ) : ∃ j, top x = x j := by
  obtain ⟨j,_,h⟩ := exists_mem_eq_sup' univ_nonempty x
  exact ⟨j,h⟩

def ticket : {n : ℕ} → Mask Y n → Kernel Y n → (Path Y n → ℝ) → ℝ
  | 0,_,_,g => g ()
  | _+1,b,Q,g =>
      let x := fun j => ticket (rest b j) (Q.next j) (cut g j)
      if hidden b then top x else Q.row.mean x

theorem ticket_hidden (b : Mask Y (n+1)) (Q : Kernel Y (n+1)) (g : Path Y (n+1) → ℝ)
    (h : hidden b = true) :
    ticket b Q g = top (fun j => ticket (rest b j) (Q.next j) (cut g j)) := by
  simp only [ticket,h,ite_true]

theorem ticket_obs (b : Mask Y (n+1)) (Q : Kernel Y (n+1)) (g : Path Y (n+1) → ℝ)
    (h : hidden b = false) :
    ticket b Q g = Q.row.mean (fun j => ticket (rest b j) (Q.next j) (cut g j)) := by
  simp [ticket,h]

theorem ticket_attain (b : Mask Y n) (Q : Kernel Y n) (g : Path Y n → ℝ) :
    ∃ T : Kernel Y n, Match b Q T ∧ T.law.mean g = ticket b Q g := by
  induction n with
  | zero =>
    refine ⟨Q,trivial,?_⟩
    rw [Prob.mean,cost,sum_path_end]
    exact one_mul _
  | succ n ih =>
    choose T same eq using fun j => ih (rest b j) (Q.next j) (cut g j)
    let x := fun j => ticket (rest b j) (Q.next j) (cut g j)
    cases h : hidden b with
    | true =>
      obtain ⟨i,hi⟩ := top_at x
      refine ⟨(Prob.point i,T),⟨by simp [h],same⟩,?_⟩
      rw [ticket_hidden _ _ _ h]
      refine (Kernel.mean_step (n:=n) (Prob.point i,T) g).trans ?_
      change (Prob.point i).mean (fun j => (T j).law.mean (cut g j)) = top x
      rw [Prob.mean_point,hi]
      exact eq i
    | false =>
      refine ⟨(Q.row,T),⟨fun _ => rfl,same⟩,?_⟩
      rw [ticket_obs _ _ _ h]
      refine (Kernel.mean_step (n:=n) (Q.row,T) g).trans ?_
      exact Q.row.congr eq

theorem ticket_bound {b : Mask Y n} {Q T : Kernel Y n} (hm : Match b Q T)
    (g : Path Y n → ℝ) : T.law.mean g ≤ ticket b Q g := by
  induction n with
  | zero =>
    rw [Prob.mean,cost,sum_path_end]
    exact (one_mul _).le
  | succ n ih =>
    rw [Kernel.mean_step]
    apply le_trans (T.row.mono fun j => ih (hm.2 j) (cut g j))
    cases h : hidden b with
    | true =>
      rw [ticket_hidden _ _ _ h]
      exact (T.row.mono (fun j => le_top _ j)).trans_eq (T.row.const _)
    | false => rw [ticket_obs _ _ _ h,hm.1 h]

theorem ticket_unit (b : Mask Y n) (Q : Kernel Y n) {g : Path Y n → ℝ}
    (hg : ∀ w, UnitI (g w)) : UnitI (ticket b Q g) := by
  obtain ⟨T,_,e⟩ := ticket_attain b Q g
  rw [← e]
  exact T.law.mean_bound hg

theorem ticket_mix (b : Mask Y n) (Q : Kernel Y n) (g : Path Y n → ℝ)
    (a : ℝ) (ha : 0 ≤ a) :
    ticket b Q (fun w => (1-a)+a*g w) = (1-a)+a*ticket b Q g := by
  obtain ⟨T,h,e⟩ := ticket_attain b Q g
  obtain ⟨S,k,d⟩ := ticket_attain b Q (fun w => (1-a)+a*g w)
  rw [Prob.mean_add,Prob.const,Prob.mean_mul] at d
  apply le_antisymm
  · rw [← d]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ticket_bound k g) ha)
  · have u := ticket_bound h (fun w => (1-a)+a*g w)
    rw [Prob.mean_add,Prob.const,Prob.mean_mul,e] at u
    exact u

theorem raise (b : Mask Y n) (Q : Kernel Y n) {g : Path Y n → ℝ}
    (hg : ∀ w, UnitI (g w)) {v : ℝ} (hv : ticket b Q g ≤ v) (u : v ≤ 1) :
    ∃ f : Path Y n → ℝ, (∀ w, UnitI (f w)) ∧ ticket b Q f = v ∧ ∀ w, g w ≤ f w := by
  by_cases e : ticket b Q g = v
  · exact ⟨g,hg,e,fun _ => le_rfl⟩
  let a := (1-v)/(1-ticket b Q g)
  have pos : 0 < 1-ticket b Q g := sub_pos.mpr ((lt_of_le_of_ne hv e).trans_le u)
  have a0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr u) pos.le
  have a1 : a ≤ 1 := (div_le_one pos).mpr (sub_le_sub_left hv _)
  refine ⟨fun w => (1-a)+a*g w,?_,?_,?_⟩
  · intro w
    refine ⟨add_nonneg (sub_nonneg.mpr a1) (mul_nonneg a0 (hg w).1),?_⟩
    linarith only [mul_le_mul_of_nonneg_left (hg w).2 a0]
  · rw [ticket_mix b Q g a a0]
    have h : a*(1-ticket b Q g) = 1-v := div_mul_cancel₀ _ pos.ne'
    linarith only [h]
  · intro w
    linarith only [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr (hg w).2)]

theorem ticket_cont (b : Mask Y n) (Q : Kernel Y n) (g : Path Y n → ℝ) :
    Continuous (fun t => ticket b (Q.pad t) g) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    cases h : hidden b with
    | true =>
      simp only [fun T => ticket_hidden b T g h,Kernel.pad_next,top]
      exact Continuous.finset_sup'_apply (f:=fun j t => ticket (rest b j) ((Q.next j).pad t) (cut g j)) univ_nonempty (fun j _ => ih _ _ _)
    | false =>
      simp only [fun T => ticket_obs b T g h,Kernel.pad_row,Kernel.pad_next]
      exact continuous_finsetSum _ (fun j _ =>
        (Q.row.pad_cont j).mul (ih (rest b j) (Q.next j) (cut g j)))

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n : ℕ}

def Flow : {n : ℕ} → Mask Y n → Kernel Y n → (Path Y n → ℝ) → Prop
  | 0,_,_,_ => True
  | _+1,b,Q,u => ∀ j, (hidden b = false → mass (cut u j) = Q.row.p j * mass u) ∧
      Flow (rest b j) (Q.next j) (cut u j)

theorem mass_cut (u : Path Y (n+1) → ℝ) :
    mass u = ∑ j, mass (cut u j) := sum_path u
theorem cut_sum (T : Kernel Y (n+1)) (j : Y) :
    mass (cut T.law.p j) = T.row.p j := by
  simp only [mass,cut,Kernel.law_step,← mul_sum,Prob.sum,mul_one]

theorem flow_scale {b : Mask Y n} {Q : Kernel Y n} {u : Path Y n → ℝ}
    (h : Flow b Q u) (r : ℝ) : Flow b Q (fun w => r*u w) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro j
    refine ⟨fun e => ?_,ih (h j).2⟩
    change (∑ w, r*cut u j w) = Q.row.p j * ∑ w, r*u w
    rw [← mul_sum,← mul_sum]
    exact (congrArg (r * ·) ((h j).1 e)).trans (mul_left_comm _ _ _)

theorem flow_kernel {b : Mask Y n} {Q T : Kernel Y n} (h : Match b Q T) :
    Flow b Q T.law.p := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro j
    refine ⟨fun e => ?_,flow_scale (ih (h.2 j)) (T.row.p j)⟩
    rw [cut_sum,h.1 e,show mass T.law.p = 1 from T.law.sum,mul_one]

theorem disintegrate (b : Mask Y n) (Q : Kernel Y n) {u : Path Y n → ℝ}
    (hu : 0 ≤ u) (h : Flow b Q u) :
    ∃ T : Kernel Y n, Match b Q T ∧ ∀ w, u w = mass u*T.law.p w := by
  induction n with
  | zero =>
    refine ⟨Q,trivial,fun w => ?_⟩
    cases w
    rw [mass,sum_path_end]
    exact (mul_one _).symm
  | succ n ih =>
    by_cases z : mass u = 0
    · refine ⟨Q,same _ _,fun w => ?_⟩
      rw [z,zero_mul]
      exact le_antisymm ((single_le_sum (f:=u) (fun i _ => hu i)
        (mem_univ w)).trans_eq z) (hu w)
    have p : 0 < mass u := lt_of_le_of_ne
      (sum_nonneg (fun i _ => hu i)) (Ne.symm z)
    let r : Prob Y :=
      ⟨fun j => mass (cut u j)/mass u,fun j => div_nonneg
        (sum_nonneg (fun w _ => hu (j,w))) p.le,by
          simp only [div_eq_mul_inv,← sum_mul,← mass_cut,mul_inv_cancel₀ z]⟩
    choose T hm he using fun j => ih (rest b j) (Q.next j)
      (u:=cut u j) (fun w => hu (j,w)) (h j).2
    let S : Kernel Y (n+1) := (r,T)
    refine ⟨S,⟨fun e => ?_,hm⟩,?_⟩
    · ext j
      change mass (cut u j)/mass u = Q.row.p j
      rw [(h j).1 e,mul_div_cancel_right₀ _ z]
    · intro t
      obtain ⟨j,w⟩ := (show Y × Path Y n from t)
      rw [Kernel.law_step]
      change cut u j w = mass u * (mass (cut u j)/mass u * (T j).law.p w)
      rw [he j w,← mul_assoc,mul_div_cancel₀ _ z]

theorem flow_iff (b : Mask Y n) (Q : Kernel Y n) (V : Prob (Path Y n)) :
    Flow b Q V.p ↔ ∃ T : Kernel Y n, Match b Q T ∧ V = T.law := by
  constructor
  · intro h
    obtain ⟨T,e,d⟩ := disintegrate b Q V.nn h
    refine ⟨T,e,?_⟩
    ext w
    exact (d w).trans (by rw [show mass V.p = 1 from V.sum,one_mul])
  · rintro ⟨T,e,rfl⟩
    exact flow_kernel e

theorem flow_linear {b : Mask Y n} {Q : Kernel Y n} {u v : Path Y n → ℝ}
    (hu : Flow b Q u) (hv : Flow b Q v) (a c : ℝ) :
    Flow b Q (a • u+c • v) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro j
    refine ⟨fun e => ?_,ih (hu j).2 (hv j).2⟩
    change mass (a • cut u j+c • cut v j) = _
    rw [linear_mass,linear_mass,(hu j).1 e,(hv j).1 e]
    ring

theorem closed_flow (b : Mask Y n) (Q : Kernel Y n) :
    IsClosed {u | Flow b Q u} := by
  induction n with
  | zero => exact isClosed_univ
  | succ n ih =>
    have c (j : Y) : Continuous (fun u : Path Y (n+1) → ℝ => cut u j) :=
      continuous_pi fun w => continuous_apply (j,w)
    apply closed_forall
    intro j
    have l : IsClosed {u : Path Y (n+1) → ℝ |
        hidden b = false → mass (cut u j) = Q.row.p j * mass u} := by
      by_cases h : hidden b = false
      · simp only [h,true_implies]
        exact isClosed_eq (continuous_mass.comp (c j))
          (show Continuous (fun x : Path Y (n+1) → ℝ => Q.row.p j * mass x)
            from continuous_const.mul continuous_mass)
      · simp [h]
    exact l.inter ((ih (rest b j) (Q.next j)).preimage (c j))

def family (b : Mask Y n) (Q : Kernel Y n) : Set (Path Y n → ℝ) :=
  Set.Icc 0 1 ∩ {u | mass u = 1} ∩ {u | Flow b Q u}

theorem convex_family (b : Mask Y n) (Q : Kernel Y n) : Convex ℝ (family b Q) := by
  refine ((convex_Icc _ _).inter ?_).inter ?_
  · intro u hu v hv a c _ _ e
    change mass (a • u + c • v) = 1
    rw [linear_mass,show mass u = 1 from hu,show mass v = 1 from hv,mul_one,mul_one,e]
  · intro u hu v hv a c _ _ _
    exact flow_linear hu hv a c

theorem compact_family (b : Mask Y n) (Q : Kernel Y n) : IsCompact (family b Q) :=
  (isCompact_Icc.inter_right (isClosed_eq continuous_mass continuous_const)).inter_right
    (closed_flow b Q)

theorem mem_family {b : Mask Y n} {Q : Kernel Y n} {V : Prob (Path Y n)}
    (h : Flow b Q V.p) : V.p ∈ family b Q :=
  ⟨⟨⟨V.nn,V.le_one⟩,V.sum⟩,h⟩

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n : ℕ}

theorem saddle (b : Mask Y n) (Q : Kernel Y n) (U : Prob (Path Y n)) :
    ∃ V : Prob (Path Y n), Flow b Q V.p ∧
      ∃ f : Path Y n → ℝ, f ∈ Set.Icc 0 1 ∧
        ∀ W : Prob (Path Y n), Flow b Q W.p →
          ∀ g : Path Y n → ℝ, g ∈ Set.Icc 0 1 →
          U.mean g - V.mean g ≤ U.mean f - W.mean f := by
  let X := family b Q
  let Z := Set.Icc (0 : Path Y n → ℝ) 1
  let F := fun u f : Path Y n → ℝ => cost U.p f - cost u f
  have cx : Convex ℝ X := convex_family b Q
  have cz : Convex ℝ Z := convex_Icc _ _
  have kx : IsCompact X := compact_family b Q
  have kz : IsCompact Z := isCompact_Icc
  have nz : Z.Nonempty := ⟨0,le_refl _,fun _ => zero_le_one⟩
  have left (f : Path Y n → ℝ) : Continuous (fun u => F u f) :=
    continuous_const.sub (continuous_finsetSum _ fun z _ => (continuous_apply z).mul continuous_const)
  have right (u : Path Y n → ℝ) : Continuous (F u) :=
    (continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_apply z)).sub
      (continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_apply z))
  have l (f : Path Y n → ℝ) : ConvexOn ℝ X (fun u => F u f) := by
    refine ⟨cx,?_⟩
    intro u _ v _ a b _ _ h
    simp only [F]
    rw [linear_left,smul_eq_mul,smul_eq_mul]
    linarith [congrArg (fun z => z * cost U.p f) h]
  have g (u : Path Y n → ℝ) : ConcaveOn ℝ Z (F u) := by
    refine ⟨cz,?_⟩
    intro f _ k _ a b _ _ _
    unfold F
    rw [linear_right,linear_right,smul_eq_mul,smul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨u,hu,f,hf,eq⟩ := Sion.exists_isSaddlePointOn (f := F)
    (show (family b Q).Nonempty from ⟨Q.law.p,mem_family (flow_kernel (same b Q))⟩) cx kx (fun f _ => (left f).continuousOn.lowerSemicontinuousOn)
    (fun f _ => (l f).quasiconvexOn) cz nz kz
    (fun v _ => (right v).continuousOn.upperSemicontinuousOn)
    (fun v _ => (g v).quasiconcaveOn)
  let V : Prob (Path Y n) := ⟨u,hu.1.1.1,hu.1.2⟩
  exact ⟨V,hu.2,f,hf,fun W hw g hg => eq W.p (mem_family hw) g hg⟩

variable [Nonempty Y]

def Nearest (b : Mask Y n) (P Q T : Kernel Y n) : Prop :=
  Match b Q T ∧ ∀ R : Kernel Y n, Match b Q R →
    P.law.tv T.law ≤ P.law.tv R.law

theorem projection (b : Mask Y n) (P Q : Kernel Y n) :
    ∃ T : Kernel Y n, Nearest b P Q T ∧
      ∃ f : Path Y n → ℝ, (∀ w, UnitI (f w)) ∧
        P.law.mean f-ticket b Q f = P.law.tv T.law := by
  obtain ⟨V,hv,f,hf,h⟩ := saddle b Q P.law
  obtain ⟨T,ht,rfl⟩ := (flow_iff _ _ _).mp hv
  obtain ⟨W,hw,e⟩ := ticket_attain b Q f
  obtain ⟨g,hg,eg,_⟩ := P.law.best_test T.law
  have low : P.law.tv T.law ≤ P.law.mean f-ticket b Q f := by
    rw [← eg,← e]
    exact h W.law (flow_kernel hw) _ hg
  have high (R : Kernel Y n) (hr : Match b Q R) :
      P.law.mean f-ticket b Q f ≤ P.law.tv R.law :=
    (sub_le_sub le_rfl (ticket_bound hr f)).trans (P.law.test_le _ hf)
  exact ⟨T,⟨ht,fun R hr => low.trans (high R hr)⟩,f,
    fun w => ⟨hf.1 w,hf.2 w⟩,(high T ht).antisymm low⟩

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n m : ℕ}

def dummy (m : ℕ) (j : Y) : Bag Y m := name (fun _ => j)

def pay (m : ℕ) : {n : ℕ} → Mask Y n → Kernel Y n → Path Y n → (Logs Y m n → ℝ) → ℝ
  | 0,_,_,_,f => f ()
  | _+1,b,Q,w,f =>
    let j := Prod.fst w
    let u := Prod.snd w
    let g := fun i => pay m (rest b j) (Q.next j) u (cell f i j)
    if hidden b then g (dummy m j) else (insertLaw m Q.row j).mean g

theorem pay_hidden {b : Mask Y (n+1)} (h : hidden b = true)
    (Q : Kernel Y (n+1)) (j : Y) (w : Path Y n) (f : Logs Y m (n+1) → ℝ) :
    pay m b Q (j,w) f = pay m (rest b j) (Q.next j) w (cell f (dummy m j) j) := by
  simp [pay,h]

theorem pay_obs {b : Mask Y (n+1)} (h : hidden b = false)
    (Q : Kernel Y (n+1)) (j : Y) (w : Path Y n) (f : Logs Y m (n+1) → ℝ) :
    pay m b Q (j,w) f = (insertLaw m Q.row j).mean
      (fun i => pay m (rest b j) (Q.next j) w (cell f i j)) := by
  simp [pay,h]

theorem pay_match {b : Mask Y n} {Q T : Kernel Y n} (hm : Match b Q T)
    (w : Path Y n) (f : Logs Y m n → ℝ) : pay m b Q w f = pay m b T w f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨j,u⟩ := (show Y × Path Y n from w)
    cases h : hidden b with
    | true =>
      rw [pay_hidden h,pay_hidden h]
      exact ih (hm.2 j) _ _
    | false =>
      rw [pay_obs h,pay_obs h,hm.1 h]
      exact Prob.congr _ fun i => ih (hm.2 j) _ _

theorem pay_unit (b : Mask Y n) (Q : Kernel Y n) (w : Path Y n)
    {f : Logs Y m n → ℝ} (hf : ∀ z, UnitI (f z)) : UnitI (pay m b Q w f) := by
  induction n with
  | zero => exact hf _
  | succ n ih =>
    obtain ⟨j,u⟩ := (show Y × Path Y n from w)
    have hc (i : Bag Y m) : UnitI (pay m (rest b j) (Q.next j) u (cell f i j)) :=
      ih _ _ _ fun z => hf (i,j,z)
    cases h : hidden b with
    | true =>
      rw [pay_hidden h]
      exact hc _
    | false =>
      rw [pay_obs h]
      exact Prob.mean_bound _ hc

def score (b : Mask Y n) (P Q : Kernel Y n) (f : Logs Y m n → ℝ) :=
  P.law.mean fun w => pay m b Q w f

def Exact (b : Mask Y n) (f : Logs Y m n → ℝ) (v : ℝ) : Prop :=
  (∀ z, UnitI (f z)) ∧ ∀ Q : Kernel Y n, score b Q Q f = v

def Valid (b : Mask Y n) (f : Logs Y m n → ℝ) (v : ℝ) : Prop :=
  (∀ z, UnitI (f z)) ∧ ∀ Q : Kernel Y n, score b Q Q f ≤ v

theorem Exact.valid {b : Mask Y n} {f : Logs Y m n → ℝ} {v : ℝ}
    (h : Exact b f v) : Valid b f v :=
  ⟨h.1,fun Q => (h.2 Q).le⟩

theorem upper {b : Mask Y n} {P Q T : Kernel Y n} {f : Logs Y m n → ℝ} {v : ℝ}
    (h : Valid b f v) (hm : Match b Q T) : score b P Q f-v ≤ P.law.tv T.law := by
  have k : T.law.mean (fun w => pay m b Q w f) ≤ v :=
    (T.law.congr fun w => pay_match hm w f).trans_le (h.2 T)
  exact (sub_le_sub le_rfl k).trans (P.law.test_le _
    ⟨fun w => (pay_unit b Q w h.1).1,fun w => (pay_unit b Q w h.1).2⟩)

theorem exact_hidden {b : Mask Y (n+1)} (h : hidden b = true)
    {s : Y → Logs Y m n → ℝ} {v : ℝ} (hs : ∀ j, Exact (rest b j) (s j) v) :
    Exact b (m:=m) (fun z => s (Prod.fst (Prod.snd z)) (Prod.snd (Prod.snd z))) v := by
  refine ⟨fun z => (hs _).1 _,?_⟩
  intro Q
  rw [score,Kernel.mean_step]
  refine Eq.trans (Q.row.congr (g:=fun _ => v) ?_) (Q.row.const _)
  intro j
  simp only [pay_hidden h]
  exact (hs j).2 (Q.next j)

theorem exact_obs {b : Mask Y (n+1)} (h : hidden b = false)
    {s : Bag Y m → Y → Logs Y m n → ℝ} {a : Bag Y m → Y → ℝ} {v : ℝ}
    (hs : ∀ i j, Exact (rest b j) (s i j) (a i j))
    (e : ∀ i, (select i).mean (a i) = v) :
    Exact b (m:=m) (fun z => s (Prod.fst z) (Prod.fst (Prod.snd z)) (Prod.snd (Prod.snd z))) v := by
  refine ⟨fun z => (hs _ _).1 _,?_⟩
  intro Q
  rw [score,Kernel.mean_step]
  refine Eq.trans ?_ ((exchange Q.row a).trans
    (((bagLaw m Q.row).congr e).trans (Prob.const _ _)))
  apply Q.row.congr
  intro j
  simp only [pay_obs h]
  refine (commute _ _ _).trans ?_
  apply Prob.congr
  intro i
  exact (hs i j).2 (Q.next j)

variable [Nonempty Y]

theorem pay_cont {X : Type} [TopologicalSpace X] {t : X → ℝ} (ht : Continuous t)
    (b : Mask Y n) (Q : Kernel Y n) (w : Path Y n) {F : X → Logs Y m n → ℝ}
    (h : ∀ z, Continuous fun x => F x z) :
    Continuous (fun x => pay m b (Q.pad (t x)) w (F x)) := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    obtain ⟨j,u⟩ := (show Y × Path Y n from w)
    have c (i : Bag Y m) := ih (rest b j) (Q.next j) u (F := fun x => cell (F x) i j)
      (fun z => h (i,j,z))
    cases e : hidden b with
    | true =>
      simp only [pay_hidden e,Kernel.pad_next]
      exact c _
    | false =>
      simp only [pay_obs e,Kernel.pad_row,Kernel.pad_next]
      apply continuous_finsetSum
      intro i _
      exact ((continuous_insert Q.row.pad_cont j i).comp ht).mul (c i)

theorem score_cont (b : Mask Y n) (Q : Kernel Y n) :
    Continuous (fun F : Logs Y m n → ℝ => score b Q Q F) := by
  have c (w : Path Y n) : Continuous (fun F : Logs Y m n → ℝ => pay m b Q w F) := by
    have t := pay_cont (m:=m) (t:=fun _ => (0:ℝ)) continuous_const b Q w
      (F:=fun F => F) (fun z => continuous_apply z)
    simpa only [Kernel.pad_zero] using t
  exact continuous_finsetSum _ fun w _ => continuous_const.mul (c w)

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Y] {n m : ℕ} {γ : ℝ}

theorem recover_aux (H : Profile γ) (hγ : 0 ≤ γ) (k : H.Criterion Y m)
    (b : Mask Y n) (Q : Kernel Y n) (hq : Q.Full)
    {g : Path Y n → ℝ} (hg : ∀ w, UnitI (g w))
    {ρ : Prob Z} {a : Z → ℝ} (ha : H.Admissible (ticket b Q g) ρ a) :
    ∃ f : Z → Logs Y m n → ℝ, (∀ z, Exact b (f z) (a z)) ∧
      ∀ w, affine γ (g w) ≤ ρ.mean (fun z => pay m b Q w (f z)) := by
  induction n generalizing Z with
  | zero =>
    refine ⟨fun z _ => a z,fun z => ⟨fun _ => ha.1 z,?_⟩,?_⟩
    · intro T
      exact T.law.const _
    · intro w
      cases w
      exact ha.2.1.symm.le
  | succ n ih =>
    have unit (j : Y) (u : Path Y n) : UnitI (cut g j u) := hg (j,u)
    have hx (j : Y) := ticket_unit (rest b j) (Q.next j) (unit j)
    cases h : hidden b with
    | true =>
      have bound (j : Y) : ticket (rest b j) (Q.next j) (cut g j) ≤ ticket b Q g := by
        rw [ticket_hidden b Q g h]
        exact le_top _ j
      choose f hf price over using fun j => raise (rest b j) (Q.next j)
        (unit j) (bound j) (ticket_unit b Q hg).2
      have hnext (j : Y) : H.Admissible (ticket (rest b j) (Q.next j) (f j)) ρ a := by
        rw [price j]
        exact ha
      choose F ok value using fun j => ih (rest b j) (Q.next j) (hq.2 j) (hf j) (hnext j)
      let test : Z → Logs Y m (n+1) → ℝ :=
        fun z t => F (Prod.fst (Prod.snd t)) z (Prod.snd (Prod.snd t))
      refine ⟨test,fun z => exact_hidden h (s:=fun j => F j z) (fun j => ok j z),?_⟩
      intro w
      obtain ⟨j,u⟩ := (show Y × Path Y n from w)
      simp only [pay_hidden h]
      apply le_trans _ (value j u)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (over j u) hγ)
    | false =>
      let x := fun j => ticket (rest b j) (Q.next j) (cut g j)
      have hx' : H.Admissible (Q.row.mean x) ρ a := by
        rw [ticket_obs b Q g h] at ha
        exact ha
      obtain ⟨credit,next,bal⟩ := H.step k Q.row hq.1 hx hx'
      choose F ok value using fun j => ih (rest b j) (Q.next j) (hq.2 j) (unit j) (next j)
      let test : Z → Logs Y m (n+1) → ℝ := fun z t =>
        F (Prod.fst (Prod.snd t)) (Prod.fst t,z) (Prod.snd (Prod.snd t))
      refine ⟨test,fun z => exact_obs h (s:=fun i j => F j (i,z))
        (a:=fun i j => credit j (i,z)) (fun i j => ok j (i,z)) (fun i => bal i z),?_⟩
      intro w
      obtain ⟨j,u⟩ := (show Y × Path Y n from w)
      have e := value j u
      rw [augmented,Prob.mean_pair] at e
      apply e.trans_eq
      simp only [pay_obs h]
      exact commute (insertLaw m Q.row j) ρ
        (fun i z => pay m (rest b j) (Q.next j) u (F j (i,z)))

def Covers (b : Mask Y n) (Q : Kernel Y n) (g : Path Y n → ℝ)
    (γ : ℝ) (f : Logs Y m n → ℝ) : Prop :=
  Exact b f (affine γ (ticket b Q g)) ∧ ∀ w, affine γ (g w) ≤ pay m b Q w f

theorem positive (H : Profile γ) (hγ : 0 ≤ γ) (k : H.Criterion Y m)
    (b : Mask Y n) (Q : Kernel Y n) (hq : Q.Full)
    {g : Path Y n → ℝ} (hg : ∀ w, UnitI (g w)) :
    ∃ f : Logs Y m n → ℝ, Covers b Q g γ f := by
  obtain ⟨F,ok,val⟩ := recover_aux H hγ k b Q hq hg (H.single (ticket_unit b Q hg))
  refine ⟨F (),ok (),fun w => ?_⟩
  exact (val w).trans_eq (Prob.mean_point () (fun z => pay m b Q w (F z)))

private def witnesses (b : Mask Y n) (Q : Kernel Y n) (g : Path Y n → ℝ)
    (m : ℕ) (γ : ℝ) :=
  (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0 : Logs Y m n → ℝ) 1) ∩
  {z | (∀ T : Kernel Y n, score b T T z.2 = affine γ (ticket b (Q.pad z.1) g)) ∧
    ∀ w, affine γ (g w) ≤ pay m b (Q.pad z.1) w z.2}

private theorem compact_witnesses (b : Mask Y n) (Q : Kernel Y n) (g : Path Y n → ℝ)
    (m : ℕ) (γ : ℝ) : IsCompact (witnesses b Q g m γ) := by
  have t : Continuous (fun z : ℝ × (Logs Y m n → ℝ) =>
      affine γ (ticket b (Q.pad z.1) g)) :=
    continuous_const.add (continuous_const.mul ((ticket_cont b Q g).comp continuous_fst))
  have y (w : Path Y n) : Continuous (fun z : ℝ × (Logs Y m n → ℝ) =>
      pay m b (Q.pad z.1) w z.2) :=
    pay_cont continuous_fst b Q w (fun x => (continuous_apply x).comp continuous_snd)
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    ((closed_forall fun T => isClosed_eq ((score_cont b T).comp continuous_snd) t).inter
      (closed_forall fun w => isClosed_le continuous_const (y w)))

theorem recover (m : ℕ) (b : Mask Y n) (Q : Kernel Y n) {g : Path Y n → ℝ}
    (hg : ∀ w, UnitI (g w)) :
    ∃ f : Logs Y m n → ℝ, Covers b Q g (fraction m) f := by
  have p : Set.Ioc (0:ℝ) 1 ⊆ Prod.fst '' witnesses b Q g m (fraction m) := by
    intro t e
    obtain ⟨f,⟨hf,ok⟩,val⟩ := positive _ (fraction_nonneg m) (Hinge.sharp_shape Y m)
      b (Q.pad t) (Q.pad_pos e.1) hg
    exact ⟨(t,f),⟨⟨⟨e.1.le,e.2⟩,⟨fun z => (hf z).1,fun z => (hf z).2⟩⟩,ok,val⟩,rfl⟩
  have closed := ((compact_witnesses b Q g m (fraction m)).image continuous_fst).isClosed
  have k : (0:ℝ) ∈ closure (Set.Ioc (0:ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact unit_zero
  obtain ⟨⟨t,F⟩,⟨⟨_,l⟩,ok,val⟩,e⟩ := closure_minimal p closed k
  change t = 0 at e
  subst t
  simp only [Kernel.pad_zero] at ok val
  exact ⟨F,⟨fun z => ⟨l.1 z,l.2 z⟩,ok⟩,val⟩

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] [Nonempty Y] {n m : ℕ}

theorem lower (m : ℕ) (b : Mask Y n) (P Q : Kernel Y n) :
    ∃ T : Kernel Y n, Nearest b P Q T ∧
      ∃ v : ℝ, UnitI v ∧ ∃ f : Logs Y m n → ℝ, Exact b f v ∧
        fraction m * P.law.tv T.law ≤ score b P Q f - v := by
  obtain ⟨T,near,g,hg,t⟩ := projection b P Q
  obtain ⟨f,h,e⟩ := recover m b Q hg
  have a : UnitI (affine (fraction m) (ticket b Q g)) :=
    (Hinge.shape (Hinge.sqrt_large m)).affine_unit (ticket_unit b Q hg)
  refine ⟨T,near,_,a,f,h,?_⟩
  have k := P.law.mono e
  rw [affine_mean] at k
  rw [← t]
  unfold score
  refine le_trans ?_ (sub_le_sub k le_rfl)
  unfold affine
  exact le_of_eq (by ring)

def Eligible (exactSize : Bool) (b : Mask Y n) (f : Logs Y m n → ℝ) (v : ℝ) : Prop :=
  if exactSize then Exact b f v else Valid b f v

omit [Nonempty Y] in
theorem Exact.eligible {b : Mask Y n} {f : Logs Y m n → ℝ} {v : ℝ}
    (e : Bool) (h : Exact b f v) : Eligible e b f v := by
  cases e
  · exact h.valid
  · exact h

omit [Nonempty Y] in
theorem Eligible.valid {e : Bool} {b : Mask Y n} {f : Logs Y m n → ℝ} {v : ℝ}
    (h : Eligible e b f v) : Valid b f v := by
  cases e
  · exact h
  · exact Exact.valid h

def Plans (e : Bool) (m : ℕ) (b : Mask Y n) :=
  {z : ℝ × (Logs Y m n → ℝ) | UnitI z.1 ∧ Eligible e b z.2 z.1}

theorem plans_compact (e : Bool) (m : ℕ) (b : Mask Y n) : IsCompact (Plans e m b) := by
  have c (T : Kernel Y n) :
      Continuous (fun z : ℝ × (Logs Y m n → ℝ) => score b T T z.2) :=
    (score_cont b T).comp continuous_snd
  let cube := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:Logs Y m n → ℝ) 1
  have cc : IsCompact cube := isCompact_Icc.prod isCompact_Icc
  cases e with
  | true =>
    have h : Plans true m b = cube ∩ {z | ∀ T, score b T T z.2 = z.1} := by
      ext z
      exact ⟨fun k => ⟨⟨k.1,⟨fun i => (k.2.1 i).1,fun i => (k.2.1 i).2⟩⟩,k.2.2⟩,
        fun k => ⟨k.1.1,⟨fun i => ⟨k.1.2.1 i,k.1.2.2 i⟩,k.2⟩⟩⟩
    rw [h]
    exact cc.inter_right (closed_forall fun T => isClosed_eq (c T) continuous_fst)
  | false =>
    have h : Plans false m b = cube ∩ {z | ∀ T, score b T T z.2 ≤ z.1} := by
      ext z
      exact ⟨fun k => ⟨⟨k.1,⟨fun i => (k.2.1 i).1,fun i => (k.2.1 i).2⟩⟩,k.2.2⟩,
        fun k => ⟨k.1.1,⟨fun i => ⟨k.1.2.1 i,k.1.2.2 i⟩,k.2⟩⟩⟩
    rw [h]
    exact cc.inter_right (closed_forall fun T => isClosed_le (c T) continuous_fst)

def Best (e : Bool) (m : ℕ) (b : Mask Y n) (P Q : Kernel Y n) (D : ℝ) : Prop :=
  (∃ v : ℝ, UnitI v ∧ ∃ f : Logs Y m n → ℝ, Eligible e b f v ∧ score b P Q f-v=D) ∧
  ∀ v : ℝ, UnitI v → ∀ f : Logs Y m n → ℝ, Eligible e b f v → score b P Q f-v ≤ D

theorem optimum (e : Bool) (m : ℕ) (b : Mask Y n) (P Q : Kernel Y n) :
    ∃ D : ℝ, Best e m b P Q D := by
  obtain ⟨_,_,v,hv,f,k,_⟩ := lower m b P Q
  have ne : (Plans e m b).Nonempty := ⟨(v,f),hv,Exact.eligible e k⟩
  have c (w : Path Y n) : Continuous (fun F : Logs Y m n → ℝ => pay m b Q w F) := by
    have t := pay_cont (m:=m) (t:=fun _ => (0:ℝ)) continuous_const b Q w
      (F:=fun F => F) (fun z => continuous_apply z)
    simpa only [Kernel.pad_zero] using t
  have d : Continuous (fun F : Logs Y m n → ℝ => score b P Q F) :=
    continuous_finsetSum _ fun w _ => continuous_const.mul (c w)
  let g := fun z : ℝ × (Logs Y m n → ℝ) => score b P Q z.2-z.1
  have u : Continuous g := (d.comp continuous_snd).sub continuous_fst
  obtain ⟨z,h,l⟩ := (plans_compact e m b).exists_isMaxOn ne u.continuousOn
  exact ⟨g z,⟨_,h.1,_,h.2,rfl⟩,fun a ha y hy => l (a:=(a,y)) ⟨ha,hy⟩⟩

theorem retention {e : Bool} {b : Mask Y n} {P Q T : Kernel Y n} {D : ℝ}
    (h : Best e m b P Q D) (near : Nearest b P Q T) :
    fraction m * P.law.tv T.law ≤ D ∧ D ≤ P.law.tv T.law ∧
      P.law.tv T.law ≤ P.law.tv Q.law := by
  obtain ⟨S,matchS,v,hv,f,k,g⟩ := lower m b P Q
  have l := mul_le_mul_of_nonneg_left (near.2 _ matchS.1) (fraction_nonneg m)
  refine ⟨l.trans (g.trans (h.2 v hv f (Exact.eligible _ k))),?_,near.2 _ (same b Q)⟩
  obtain ⟨w,_,t,ht,rfl⟩ := h.1
  exact upper ht.valid near.1

theorem no_action_replies (e : Bool) (m : ℕ) (b : Mask Y n) (P Q : Kernel Y n) :
    ∃ T : Kernel Y n, Nearest b P Q T ∧ ∃ D : ℝ, Best e m b P Q D ∧
      ((√(size m)-1)/(√(size m)+1)) * P.law.tv T.law ≤ D ∧
      D ≤ P.law.tv T.law ∧ P.law.tv T.law ≤ P.law.tv Q.law := by
  obtain ⟨T,ht,_⟩ := projection b P Q
  obtain ⟨D,h⟩ := optimum e m b P Q
  exact ⟨T,ht,D,h,retention h ht⟩

theorem rate {e : Bool} {b : Mask Y n} {P Q T : Kernel Y n} {D : ℝ}
    (h : Best e m b P Q D) (near : Nearest b P Q T) :
    0 ≤ P.law.tv T.law - D ∧ P.law.tv T.law - D ≤
      2 * P.law.tv T.law / (√(size m)+1) := by
  obtain ⟨l,u,_⟩ := retention h near
  refine ⟨sub_nonneg.mpr u,?_⟩
  rw [fraction_id] at l
  rw [show 2*P.law.tv T.law/(√(size m)+1) =
      2/(√(size m)+1)*P.law.tv T.law by ring]
  linarith only [l]

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}

def FixedExact (b : Mask Y n) (Q : Kernel Y n) (f : Path Y n → ℝ) (w : ℝ) : Prop :=
  (∀ x, UnitI (f x)) ∧ ∀ S : Kernel Y n, Match b Q S → S.law.mean f = w

theorem dominate (b : Mask Y n) (Q : Kernel Y n) {g : Path Y n → ℝ}
    (hg : ∀ w, UnitI (g w)) :
    ∃ f : Path Y n → ℝ, FixedExact b Q f (ticket b Q g) ∧ ∀ w, g w ≤ f w := by
  induction n with
  | zero =>
    refine ⟨g,⟨hg,fun T _ => ?_⟩,fun _ => le_rfl⟩
    rw [Prob.mean,cost,sum_path_end]
    exact one_mul _
  | succ n ih =>
    have unit (j : Y) (u : Path Y n) : UnitI (cut g j u) := hg (j,u)
    cases h : hidden b with
    | true =>
      have bound (j : Y) : ticket (rest b j) (Q.next j) (cut g j) ≤ ticket b Q g := by
        rw [ticket_hidden b Q g h]
        exact le_top _ j
      choose A ok price over using fun j => raise (rest b j) (Q.next j)
        (unit j) (bound j) (ticket_unit b Q hg).2
      choose F exactF monoF using fun j => ih (rest b j) (Q.next j) (ok j)
      refine ⟨fun w => F (Prod.fst w) (Prod.snd w),⟨fun w => (exactF _).1 _,?_⟩,
        fun w => (over _ _).trans (monoF _ _)⟩
      intro T ht
      rw [Kernel.mean_step]
      refine Eq.trans (T.row.congr (g:=fun _ => ticket b Q g) ?_) (T.row.const _)
      intro j
      exact ((exactF j).2 _ (ht.2 j)).trans (price j)
    | false =>
      choose F exactF monoF using fun j => ih (rest b j) (Q.next j) (unit j)
      refine ⟨fun w => F (Prod.fst w) (Prod.snd w),⟨fun w => (exactF _).1 _,?_⟩,
        fun w => monoF _ _⟩
      intro T ht
      rw [Kernel.mean_step,ticket_obs b Q g h,ht.1 h]
      exact Q.row.congr fun j => (exactF j).2 _ (ht.2 j)

theorem known_model (b : Mask Y n) (P Q : Kernel Y n) :
    ∃ T : Kernel Y n, Nearest b P Q T ∧
      (∃ w : ℝ, UnitI w ∧ ∃ f : Path Y n → ℝ, FixedExact b Q f w ∧
        P.law.mean f-w = P.law.tv T.law) ∧
      ∀ w : ℝ, ∀ f : Path Y n → ℝ, (∀ x, UnitI (f x)) →
        (∀ S : Kernel Y n, Match b Q S → S.law.mean f ≤ w) →
        P.law.mean f-w ≤ P.law.tv T.law := by
  obtain ⟨T,near,g,hg,h⟩ := projection b P Q
  have high (w : ℝ) (f : Path Y n → ℝ) (hf : ∀ x, UnitI (f x))
      (k : ∀ S : Kernel Y n, Match b Q S → S.law.mean f ≤ w) :
      P.law.mean f-w ≤ P.law.tv T.law :=
    (sub_le_sub le_rfl (k T near.1)).trans (P.law.test_le _
      ⟨fun x => (hf x).1,fun x => (hf x).2⟩)
  obtain ⟨f,e,m⟩ := dominate b Q hg
  refine ⟨T,near,⟨_,ticket_unit b Q hg,f,e,?_⟩,high⟩
  exact (high _ _ e.1 (fun S k => (e.2 S k).le)).antisymm
    (h.symm.trans_le (sub_le_sub (P.law.mono m) le_rfl))

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n : ℕ}

def Common : {n : ℕ} → Mask Y n → Kernel Y n → Kernel Y n → Prop
  | 0,_,_,_ => True
  | _+1,b,P,Q => (hidden b = true → P.row = Q.row) ∧
      ∀ j, Common (rest b j) (P.next j) (Q.next j)

def masked : {n : ℕ} → Mask Y n → Kernel Y n → Kernel Y n → Kernel Y n
  | 0,_,_,_ => ()
  | _+1,b,P,T => (if hidden b then P.row else T.row,
      fun j => masked (rest b j) (P.next j) (T.next j))

theorem masked_common (b : Mask Y n) (P T : Kernel Y n) :
    Common b P (masked b P T) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun h => ?_,fun j => ih _ _ _⟩
    change P.row = if hidden b then P.row else T.row
    simp [h]

theorem masked_match (b : Mask Y n) (P T : Kernel Y n) :
    Match b (masked b P T) T := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun h => ?_,fun j => ih _ _ _⟩
    change T.row = if hidden b then P.row else T.row
    simp [h]

theorem masked_eq {b : Mask Y n} {P Q T : Kernel Y n}
    (h : Common b P Q) (k : Match b Q T) : masked b P T = Q := by
  induction n with
  | zero =>
    cases (show Unit from Q)
    rfl
  | succ n ih =>
    have r : (if hidden b then P.row else T.row) = Q.row := by
      cases e : hidden b
      · exact k.1 e
      · exact h.1 e
    have c : (fun j => masked (rest b j) (P.next j) (T.next j)) = Q.next :=
      funext fun j => ih (h.2 j) (k.2 j)
    rw [masked,r,c]
    rfl

def enc (Y : Type) [Fintype Y] : Y ↪ ℕ :=
  (Fintype.equivFin Y).toEmbedding.trans Fin.valEmbedding

variable [Nonempty Y]

def dec (Y : Type) [Fintype Y] [Nonempty Y] : ℕ → Y := Function.invFun (enc Y)

theorem dec_enc (j : Y) : dec Y (enc Y j) = j :=
  Function.leftInverse_invFun (enc Y).injective j

def row (p t : Prob Y) (h : Bool) : Sharp.Row :=
  let q := if h then p else t
  let s := if h then t else p
  { μ := { supp := univ.map (enc Y)
           w := fun i => q.p (dec Y i)
           pos := fun _ _ => q.nn _
           total := by rw [sum_map]; simp only [dec_enc,q.sum] }
    alt := fun i => s.p (dec Y i)
    pos := fun _ _ => s.nn _
    total := by rw [sum_map]; simp only [dec_enc,s.sum] }

def tree : {n : ℕ} → Mask Y n → Kernel Y n → Kernel Y n → Sharp.Tree
  | 0,_,_,_ => .leaf
  | _+1,b,P,T => .node (!hidden b) (row P.row T.row (hidden b))
      (fun i => tree (rest b (dec Y i)) (P.next (dec Y i)) (T.next (dec Y i)))

theorem eval_step (b : Mask Y (n+1)) (P T : Kernel Y (n+1))
    (g : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :
    (tree b P T).eval g x y z =
      ∑ j, (tree (rest b j) (P.next j) (T.next j)).eval g
        (x*P.row.p j) (y*T.row.p j) (z*(masked b P T).row.p j) := by
  rw [tree,Sharp.Tree.eval]
  change (∑ i ∈ univ.map (enc Y), _) = _
  rw [sum_map]
  apply sum_congr rfl
  intro j _
  simp only [dec_enc]
  cases h : hidden b <;>
    simp [Sharp.Row.p,Sharp.Row.q,Sharp.pick,row,masked,Kernel.row,h,dec_enc]

theorem leaf_sum (b : Mask Y n) (P T : Kernel Y n)
    (g : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :
    (tree b P T).eval g x y z =
      ∑ w, g (x*P.law.p w) (y*T.law.p w) (z*(masked b P T).law.p w) := by
  induction n generalizing x y z with
  | zero =>
    rw [sum_path_end]
    change g x y z = g (x*1) (y*1) (z*1)
    simp
  | succ n ih =>
    rw [eval_step,sum_path]
    apply sum_congr rfl
    intro j _
    rw [ih]
    apply sum_congr rfl
    intro w _
    simp only [Kernel.law_step,← mul_assoc]
    rfl

theorem tv_alternate (b : Mask Y n) (P T : Kernel Y n) :
    (tree b P T).tv true = P.law.tv T.law := by
  rw [Sharp.Tree.tv,leaf_sum]
  simp only [Sharp.Tree.gap,Sharp.pick,ite_true,one_mul,Prob.tv_abs]
  ring

theorem tv_physical (b : Mask Y n) (P T : Kernel Y n) :
    (tree b P T).tv false = P.law.tv (masked b P T).law := by
  rw [Sharp.Tree.tv,leaf_sum]
  simp only [Sharp.Tree.gap,Sharp.pick,Bool.false_eq_true,ite_false,one_mul,Prob.tv_abs]
  ring

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y : Type} {n m d : ℕ}

def moves : {n : ℕ} → Mask Y n → Bool → Path Y n → ℕ
  | 0,_,s,_ => if s then 1 else 0
  | _+1,b,s,w => moves (rest b (Prod.fst w)) (!hidden b) (Prod.snd w) +
      if (!hidden b) = s then 0 else 1

def turns : {n : ℕ} → Mask Y n → Path Y n → ℕ
  | 0,_,_ => 0
  | _+1,b,w => moves (rest b (Prod.fst w)) (!hidden b) (Prod.snd w)

def fixed (Y : Type) : (es : List Bool) → Mask Y es.length
  | [] => ()
  | e::es => (!e,fun _ => fixed Y es)

variable [Fintype Y] [Nonempty Y]

theorem moves_attained (b : Mask Y n) (P T : Kernel Y n) (s : Bool) :
    ∃ w, (tree b P T).cost s = moves b s w := by
  induction n generalizing s with
  | zero => exact ⟨(),rfl⟩
  | succ n ih =>
    let r := row P.row T.row (hidden b)
    let f := fun i => tree (rest b (dec Y i)) (P.next (dec Y i)) (T.next (dec Y i))
    obtain ⟨i,_,hi⟩ := r.μ.supp.exists_mem_eq_sup r.μ.nonempty (fun i => (f i).cost (!hidden b))
    obtain ⟨w,hw⟩ := ih (rest b (dec Y i)) (P.next (dec Y i)) (T.next (dec Y i)) (!hidden b)
    refine ⟨(dec Y i,w),?_⟩
    change r.μ.supp.sup (fun i => (f i).cost (!hidden b)) + _ = _
    rw [hi]
    exact congrArg (fun z => z + if (!hidden b) = s then 0 else 1) hw

theorem turns_attained (b : Mask Y n) (P T : Kernel Y n) :
    ∃ w, (tree b P T).changes = turns b w := by
  cases n with
  | zero => exact ⟨(),rfl⟩
  | succ n =>
    let r := row P.row T.row (hidden b)
    let f := fun i => tree (rest b (dec Y i)) (P.next (dec Y i)) (T.next (dec Y i))
    obtain ⟨i,_,hi⟩ := r.μ.supp.exists_mem_eq_sup r.μ.nonempty (fun i => (f i).cost (!hidden b))
    obtain ⟨w,hw⟩ := moves_attained (rest b (dec Y i)) (P.next (dec Y i))
      (T.next (dec Y i)) (!hidden b)
    exact ⟨(dec Y i,w),hi.trans hw⟩

theorem follows (es : List Bool) (P T : Kernel Y es.length) :
    Sharp.Tree.Follows es (tree (fixed Y es) P T) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    change Sharp.Tree.Follows (e::es) (tree (n:=es.length+1) (fixed Y (e::es)) P T)
    rw [tree]
    refine ⟨Bool.not_not e,fun i _ => ih _ _⟩

theorem from_changes {b : Mask Y n} {P Q T : Kernel Y n}
    (hp : Common b P Q) (ht : Match b Q T) (h : (tree b P T).changes ≤ d) :
    P.law.tv Q.law ≤ Sharp.frontier d (P.law.tv T.law) := by
  have e := Sharp.tv_bound _ _ h
  rw [tv_alternate,tv_physical,masked_eq hp ht] at e
  exact e

theorem turns_bound {b : Mask Y n} {P Q T : Kernel Y n}
    (hp : Common b P Q) (ht : Match b Q T) (h : ∀ w, turns b w ≤ d) :
    P.law.tv Q.law ≤ Sharp.frontier d (P.law.tv T.law) := by
  obtain ⟨w,k⟩ := turns_attained b P T
  exact from_changes hp ht (k.trans_le (h w))

theorem fixed_bound (es : List Bool) {P Q T : Kernel Y es.length}
    (hp : Common (fixed Y es) P Q) (ht : Match (fixed Y es) Q T) :
    P.law.tv Q.law ≤ Sharp.frontier (Sharp.count es) (P.law.tv T.law) :=
  from_changes hp ht (follows es P T).changes_eq.le

theorem linear {e : Bool} {b : Mask Y n} {P Q : Kernel Y n} {D : ℝ}
    (hp : Common b P Q) (h : ∀ w, turns b w ≤ d) (best : Best e m b P Q D) :
    fraction m * P.law.tv Q.law ≤ d*D := by
  obtain ⟨T,k,_⟩ := projection b P Q
  have g := (retention best k).1
  have l := (turns_bound hp k.1 h).trans (Sharp.frontier_linear _
    (P.law.tv_nn T.law) (P.law.tv_one T.law))
  apply (mul_le_mul_of_nonneg_left l (fraction_nonneg m)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] [DecidableEq Y] {n : ℕ}

def binary (l r : Y) (p : ℕ → ℝ)
    (h : ∀ i ∈ ({0,1} : Finset ℕ), 0 ≤ p i) (k : ∑ i ∈ ({0,1} : Finset ℕ), p i = 1) :
    Prob Y where
  p y := (if y=l then p 0 else 0)+(if y=r then p 1 else 0)
  nn y := add_nonneg (by split; exact h 0 (by simp); exact le_rfl)
    (by split; exact h 1 (by simp); exact le_rfl)
  sum := by
    rw [sum_pair (by decide : (0:ℕ) ≠ 1)] at k
    simp [sum_add_distrib,k]

variable [Nonempty Y]

theorem bit_node {l r : Y} (ne : l ≠ r) (e : Bool) (es : List Bool)
    (v : Sharp.Row) (next : ℕ → Sharp.Tree) (eq : v.μ.supp = {0,1})
    (P T : Kernel Y (es.length+1))
    (p0 : P.row.p l = v.p e 0) (p1 : P.row.p r = v.p e 1)
    (t0 : T.row.p l = v.q e 0) (t1 : T.row.p r = v.q e 1)
    (extra : ∀ j, j ≠ l → j ≠ r → P.row.p j = 0 ∧ T.row.p j = 0)
    (left : (tree (fixed Y es) (P.next l) (T.next l)).EquivGap (next 0))
    (right : (tree (fixed Y es) (P.next r) (T.next r)).EquivGap (next 1)) :
    (tree (n:=es.length+1) (fixed Y (e::es)) P T).EquivGap (.node e v next) := by
  let b : Mask Y (es.length+1) := fixed Y (e::es)
  let f := fun (s : Bool) (x y z : ℝ) (j : Y) =>
    (tree (fixed Y es) (P.next j) (T.next j)).eval (Sharp.Tree.gap s)
      (x*P.row.p j) (y*T.row.p j) (z*(masked b P T).row.p j)
  have a0 : (masked b P T).row.p l = v.μ.w 0 := by
    cases e
    · exact p0
    · exact t0
  have a1 : (masked b P T).row.p r = v.μ.w 1 := by
    cases e
    · exact p1
    · exact t1
  intro s x y z
  rw [eval_step,Sharp.Tree.eval,eq,sum_pair (by decide : (0:ℕ) ≠ 1)]
  have restrict : (∑ j ∈ ({l,r} : Finset Y), f s x y z j) = ∑ j, f s x y z j := by
    apply sum_subset (subset_univ _)
    intro j _ h
    simp only [mem_insert,mem_singleton,not_or] at h
    obtain ⟨p,t⟩ := extra j h.1 h.2
    have zero : (masked b P T).row.p j = 0 := by
      cases e
      · exact p
      · exact t
    simp only [f,p,t,zero,mul_zero,Sharp.Tree.gap_zero]
  refine restrict.symm.trans ?_
  rw [sum_pair ne]
  simp only [f,p0,p1,t0,t1,a0,a1]
  exact congrArg₂ (· + ·) (left _ _ _ _) (right _ _ _ _)

theorem bit_tree {l r : Y} (ne : l ≠ r) (es : List Bool)
    (t : Sharp.Tree) (follows : Sharp.Tree.Follows es t) (bin : t.Binary) :
    ∃ P T : Kernel Y es.length, (tree (fixed Y es) P T).EquivGap t := by
  induction es generalizing t with
  | nil =>
    cases t with
    | leaf => exact ⟨(),(),fun _ _ _ _ => rfl⟩
    | node => exact False.elim follows
  | cons e es ih =>
    cases t with
    | leaf => exact False.elim follows
    | node b v next =>
      obtain ⟨he,hf⟩ := follows
      subst b
      obtain ⟨eq,hb⟩ := bin
      have z : 0 ∈ v.μ.supp := by simp [eq]
      have o : 1 ∈ v.μ.supp := by simp [eq]
      obtain ⟨PL,TL,hl⟩ := ih (next 0) (hf _ z) (hb _ z)
      obtain ⟨PR,TR,hr⟩ := ih (next 1) (hf _ o) (hb _ o)
      let p := binary l r (v.p e) (by rw [← eq]; exact fun _ i => v.p_pos e i)
        (by rw [← eq]; exact v.p_total e)
      let t := binary l r (v.q e) (by rw [← eq]; exact fun _ i => v.q_pos e i)
        (by rw [← eq]; exact v.q_total e)
      let P : Kernel Y (es.length+1) := (p,fun i => if i=l then PL else PR)
      let T : Kernel Y (es.length+1) := (t,fun i => if i=l then TL else TR)
      refine ⟨P,T,bit_node ne e es v next eq P T ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp [P,Kernel.row,p,binary,ne]
      · simp [P,Kernel.row,p,binary,ne.symm]
      · simp [T,Kernel.row,t,binary,ne]
      · simp [T,Kernel.row,t,binary,ne.symm]
      · intro j a b
        simp [P,T,Kernel.row,p,t,binary,a,b]
      · simpa only [P,T,Kernel.next,ite_true] using hl
      · simpa only [P,T,Kernel.next,ite_eq_right ne.symm] using hr

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {d : ℕ} {u v : ℝ}

theorem zero_frontier (d : ℕ) : Sharp.frontier d 0 = 0 := by
  obtain ⟨t,_,_,_,_,h⟩ := Sharp.binary_attains d 0 le_rfl zero_le_one
  exact le_antisymm ((Sharp.frontier_linear d le_rfl zero_le_one).trans_eq (mul_zero _))
    ((t.tv_unit false).1.trans_eq h)

theorem high_frontier (hd : 2 ≤ d) (hv : 1/2 ≤ v) (ht : v ≤ 1) :
    Sharp.frontier d v = 2*v-v^2 := by
  have e := (Sharp.frontier_spec d (show 0 ≤ v by linarith) ht).1
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact e
  | k+3 =>
    have nz : v ≠ 0 := by linarith
    simpa only [Sharp.Formula,ite_eq_right nz,ite_eq_left hv] using e

theorem one_frontier (hd : 1 ≤ d) : Sharp.frontier d 1 = 1 := by
  rcases hd.eq_or_lt with e|e
  · subst d
    exact (Sharp.frontier_spec 1 zero_le_one le_rfl).1
  · rw [high_frontier e (by norm_num) le_rfl]
    norm_num

theorem below_one (hd : 1 ≤ d) (hu : 0 ≤ u) (hu' : u < 1) : Sharp.frontier d u < 1 := by
  rcases hd.eq_or_lt with e|e
  · subst d
    exact lt_of_eq_of_lt (show Sharp.frontier 1 u = u from
      (Sharp.frontier_spec 1 hu hu'.le).1) hu'
  · let v := max u (1/2)
    have h : v < 1 := max_lt hu' (by norm_num)
    apply lt_of_le_of_lt (Sharp.frontier_mono (le_refl d) hu (le_max_left u (1/2)) h.le)
    rw [high_frontier e (le_max_right _ _) h.le]
    have k := sq_pos_of_pos (sub_pos.mpr h)
    change 2*v-v^2 < 1
    linarith only [k]

theorem strict (hd : 1 ≤ d) (hu : 0 ≤ u) (h : u < v) (hv : v ≤ 1) :
    Sharp.frontier d u < Sharp.frontier d v := by
  have p : 0 < 1-u := sub_pos.mpr (h.trans_le hv)
  let t := (1-v)/(1-u)
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hv) p.le
  have t1 : t < 1 := (div_lt_one p).mpr (sub_lt_sub_left h 1)
  have c := Sharp.frontier_concave d (v:=u) (w:=1) (p:=t)
    ⟨t0,t1.le⟩ ⟨hu,(h.trans_le hv).le⟩ ⟨zero_le_one,le_rfl⟩
  have mix : Sharp.mix t u 1 = v := by
    have k : t*(1-u)=1-v := div_mul_cancel₀ _ p.ne'
    unfold Sharp.mix
    linarith only [k]
  rw [mix,one_frontier hd] at c
  apply lt_of_lt_of_le _ c
  unfold Sharp.mix
  linarith only [mul_pos (sub_pos.mpr t1) (sub_pos.mpr (below_one hd hu (h.trans_le hv)))]

theorem frontier_cont (hd : 1 ≤ d) :
    ContinuousOn (Sharp.frontier d) (Set.Icc (0:ℝ) 1) := by
  have pd : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [Metric.continuousOn_iff]
  intro z hz ε he
  refine ⟨ε/d,div_pos he pd,?_⟩
  intro x hx h
  have k : (d:ℝ)*|x-z| < ε := by
    rw [Real.dist_eq] at h
    rw [mul_comm]
    exact (lt_div_iff₀ pd).mp h
  rw [Real.dist_eq]
  rcases le_total z x with a|a
  · rw [abs_of_nonneg (sub_nonneg.mpr a)] at k
    rw [abs_of_nonneg (sub_nonneg.mpr (Sharp.frontier_mono (le_refl d) hz.1 a hx.2))]
    exact (Sharp.frontier_lipschitz d hz.1 a hx.2).trans_lt k
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr a)] at k
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (Sharp.frontier_mono (le_refl d) hx.1 a hz.2))]
    exact (Sharp.frontier_lipschitz d hx.1 a hz.2).trans_lt k

theorem inverse_unique (hd : 1 ≤ d) (hv : UnitI v) :
    ∃! u, UnitI u ∧ Sharp.frontier d u = v := by
  have h : v ∈ Set.Icc (Sharp.frontier d 0) (Sharp.frontier d 1) := by
    rw [zero_frontier,one_frontier hd]
    exact hv
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc zero_le_one (frontier_cont hd) h
  refine ⟨u,⟨hu,e⟩,?_⟩
  rintro z ⟨hz,k⟩
  rcases lt_trichotomy u z with a|a|a
  · exact False.elim ((strict hd hu.1 a hz.2).ne (e.trans k.symm))
  · exact a.symm
  · exact False.elim ((strict hd hz.1 a hu.2).ne (k.trans e.symm))

open scoped Classical in
def inverse (d : ℕ) (v : ℝ) :=
  if h : 1 ≤ d ∧ UnitI v then Classical.choose (inverse_unique h.1 h.2).exists else 0

theorem inverse_spec (hd : 1 ≤ d) (hv : UnitI v) :
    UnitI (inverse d v) ∧ Sharp.frontier d (inverse d v) = v := by
  rw [inverse,dite_eq_left (show 1 ≤ d ∧ UnitI v from ⟨hd,hv⟩)]
  exact Classical.choose_spec (inverse_unique hd hv).exists

theorem inverse_le (hd : 1 ≤ d) (hv : UnitI v) (hu : UnitI u)
    (h : v ≤ Sharp.frontier d u) : inverse d v ≤ u := by
  by_contra! e
  obtain ⟨i,t⟩ := inverse_spec hd hv
  exact (strict hd hu.1 e i.2).not_ge (t.trans_le h)

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Real Filter
variable {Y : Type} [Fintype Y] [Nonempty Y] {n m d : ℕ} {v : ℝ}

omit [Nonempty Y] in
theorem tv_unit (P Q : Kernel Y n) : UnitI (P.law.tv Q.law) :=
  ⟨P.law.tv_nn Q.law,P.law.tv_one Q.law⟩

theorem lower_switch {b : Mask Y n} {P Q T : Kernel Y n}
    (hd : 1 ≤ d) (hp : Common b P Q) (ht : Match b Q T) (h : ∀ w, turns b w ≤ d) :
    inverse d (P.law.tv Q.law) ≤ P.law.tv T.law :=
  inverse_le hd (tv_unit P Q) (tv_unit P T) (turns_bound hp ht h)

theorem price_hidden {b : Mask Y n} {P Q : Kernel Y n} {e : Bool} {D : ℝ}
    (hd : 1 ≤ d) (hp : Common b P Q) (h : ∀ w, turns b w ≤ d)
    (k : Best e m b P Q D) : fraction m * inverse d (P.law.tv Q.law) ≤ D := by
  obtain ⟨T,ht,_⟩ := projection b P Q
  exact (mul_le_mul_of_nonneg_left (lower_switch hd hp ht.1 h)
    (fraction_nonneg m)).trans (retention k ht).1

theorem lower_fixed (es : List Bool) (hd : 1 ≤ Sharp.count es)
    {P Q T : Kernel Y es.length}
    (hp : Common (fixed Y es) P Q) (ht : Match (fixed Y es) Q T) :
    inverse (Sharp.count es) (P.law.tv Q.law) ≤ P.law.tv T.law :=
  inverse_le hd (tv_unit P Q) (tv_unit P T) (fixed_bound es hp ht)

theorem price_fixed (es : List Bool) (hd : 1 ≤ Sharp.count es)
    {P Q : Kernel Y es.length} {e : Bool} {D : ℝ}
    (hp : Common (fixed Y es) P Q) (k : Best e m (fixed Y es) P Q D) :
    fraction m * inverse (Sharp.count es) (P.law.tv Q.law) ≤ D := by
  obtain ⟨T,ht,_⟩ := projection (fixed Y es) P Q
  exact (mul_le_mul_of_nonneg_left (lower_fixed es hd hp ht.1)
    (fraction_nonneg m)).trans (retention k ht).1

theorem sharp_projection {l r : Y} (ne : l ≠ r) (es : List Bool)
    (hd : 1 ≤ Sharp.count es) (hv : UnitI v) :
    ∃ P Q T : Kernel Y es.length, Common (fixed Y es) P Q ∧ P.law.tv Q.law = v ∧
      Nearest (fixed Y es) P Q T ∧ P.law.tv T.law = inverse (Sharp.count es) v := by
  classical
  have hn : es ≠ [] := by
    rintro rfl
    exact Nat.not_succ_le_zero _ hd
  obtain ⟨ht,e⟩ := inverse_spec hd hv
  obtain ⟨t,hf,hb,u,w⟩ := (Sharp.fixed_mask es hn _ ht.1 ht.2).2
  obtain ⟨P,T,g⟩ := bit_tree ne es t hf hb
  let b := fixed Y es
  let Q := masked b P T
  have vh : P.law.tv Q.law = v :=
    (tv_physical b P T).symm.trans ((g.tv_eq false).trans (w.trans e))
  have th : P.law.tv T.law = inverse (Sharp.count es) v :=
    (tv_alternate b P T).symm.trans ((g.tv_eq true).trans u)
  refine ⟨P,Q,T,masked_common b P T,vh,⟨masked_match b P T,?_⟩,th⟩
  intro R hr
  have h := lower_fixed es hd (masked_common b P T) hr
  rw [th,← vh]
  exact h

theorem many_replies {b : Mask Y n} {P Q T : Kernel Y n} {e : Bool} {D : ℕ → ℝ}
    (near : Nearest b P Q T) (best : ∀ m, Best e m b P Q (D m)) :
    Tendsto D atTop (nhds (P.law.tv T.law)) := by
  have grow : Tendsto (fun m => √(size m)+1) atTop atTop := by
    have a : Tendsto size atTop atTop :=
      tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (Real.tendsto_sqrt_atTop.comp a)
  have g : Tendsto (fun m => P.law.tv T.law-2*P.law.tv T.law/(√(size m)+1)) atTop
      (nhds (P.law.tv T.law)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x:=P.law.tv T.law)).sub (grow.const_div_atTop (2*P.law.tv T.law))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le g tendsto_const_nhds
    (fun m => sub_le_comm.mp (rate (best m) near).2)
    (fun m => (retention (best m) near).2.1)

theorem sharp_policy {l r : Y} (ne : l ≠ r) (es : List Bool)
    (hd : 1 ≤ Sharp.count es) (hv : UnitI v) :
    (∀ (P Q : Kernel Y es.length), Common (fixed Y es) P Q → P.law.tv Q.law = v →
      ∀ (e : Bool) (m : ℕ) (D : ℝ), Best e m (fixed Y es) P Q D →
      fraction m * inverse (Sharp.count es) v ≤ D) ∧
    ∃ P Q : Kernel Y es.length, Common (fixed Y es) P Q ∧ P.law.tv Q.law = v ∧
      ∀ e : Bool, ∃ D : ℕ → ℝ, (∀ m, Best e m (fixed Y es) P Q (D m)) ∧
        (∀ m, D m ≤ inverse (Sharp.count es) v) ∧
        Tendsto D atTop (nhds (inverse (Sharp.count es) v)) := by
  constructor
  · rintro P Q hp rfl e m D k
    exact price_fixed es hd hp k
  obtain ⟨P,Q,T,hp,hv,near,r⟩ := sharp_projection ne es hd hv
  refine ⟨P,Q,hp,hv,fun e => ?_⟩
  choose D h using fun m => optimum e m (fixed Y es) P Q
  rw [← r]
  exact ⟨D,h,fun m => (retention (h m) near).2.1,many_replies near h⟩

def six : List Bool := [false,true,false,true,false,true,false,true,false,true,false,true]

theorem six_pairs (hv : UnitI v) :
    Sharp.count six = 12 ∧
    (∀ (P Q : Kernel (Fin 4) six.length), Common (fixed (Fin 4) six) P Q →
      P.law.tv Q.law = v → ∀ (e : Bool) (m : ℕ) (D : ℝ),
      Best e m (fixed (Fin 4) six) P Q D → fraction m * inverse 12 v ≤ D) ∧
    ∃ P Q : Kernel (Fin 4) six.length, Common (fixed (Fin 4) six) P Q ∧
      P.law.tv Q.law = v ∧ ∀ e : Bool, ∃ D : ℕ → ℝ,
        (∀ m, Best e m (fixed (Fin 4) six) P Q (D m)) ∧
        (∀ m, D m ≤ inverse 12 v) ∧ Tendsto D atTop (nhds (inverse 12 v)) := by
  have n : Sharp.count six = 12 := by decide
  refine ⟨n,?_⟩
  have h := sharp_policy (by decide : (0:Fin 4) ≠ 1) six (by decide) hv
  rw [n] at h
  exact h

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n m d : ℕ}

def Prune : {n : ℕ} → Mask Y n → Mask Y n → Kernel Y n → Prop
  | 0,_,_,_ => True
  | _+1,b,c,Q =>
      (hidden b = true → hidden c = false → ∀ j, 0 < Q.row.p j → Q.row.p j = 1) ∧
      ∀ j, Prune (rest b j) (rest c j) (Q.next j)

theorem prune_pointwise {b c : Mask Y n} {P Q T : Kernel Y n}
    (hp : Common b P Q) (k : Match b Q T) (hd : Prune b c Q) :
    ∃ A : Kernel Y n, Match b Q A ∧ Match c Q A ∧
      ∀ w, 0 < P.law.p w → T.law.p w ≤ A.law.p w := by
  induction n with
  | zero => exact ⟨T,trivial,trivial,fun _ _ => le_rfl⟩
  | succ n ih =>
    choose A mb mc h using fun j => ih (hp.2 j) (k.2 j) (hd.2 j)
    let r := if hidden c then T.row else Q.row
    let S : Kernel Y (n+1) := (r,A)
    have l : hidden b = false → r = Q.row := by
      intro e
      simp [r,k.1 e]
    have u : hidden c = false → r = Q.row := by
      intro e
      simp [r,e]
    refine ⟨S,⟨l,mb⟩,⟨u,mc⟩,?_⟩
    intro w
    obtain ⟨j,t⟩ := (show Y × Path Y n from w)
    intro e
    rw [Kernel.law_step] at e
    have a : 0 < P.row.p j := pos_of_mul_pos_left e ((P.next j).law.nn _)
    have g : 0 < (P.next j).law.p t := pos_of_mul_pos_right e (P.row.nn j)
    have z : T.row.p j ≤ r.p j := by
      cases hc : hidden c with
      | true => simp [r,hc]
      | false =>
        rw [u hc]
        cases hb : hidden b with
        | false => exact (congrArg (fun p => Prob.p p j) (k.1 hb)).le
        | true =>
          rw [hp.1 hb] at a
          rw [hd.1 hb hc j a]
          exact T.row.le_one j
    rw [Kernel.law_step,Kernel.law_step]
    exact mul_le_mul z (h j t g) ((T.next j).law.nn t) (r.nn j)

theorem prune {b c : Mask Y n} {P Q T : Kernel Y n}
    (hp : Common b P Q) (near : Nearest b P Q T) (hd : Prune b c Q) :
    ∃ A : Kernel Y n, Nearest b P Q A ∧ Match c Q A ∧ P.law.tv A.law = P.law.tv T.law := by
  obtain ⟨A,mb,mc,h⟩ := prune_pointwise hp near.1 hd
  have le : P.law.tv A.law ≤ P.law.tv T.law := by
    apply sub_le_sub le_rfl
    apply sum_le_sum
    intro w _
    rcases (P.law.nn w).eq_or_lt with z|z
    · rw [← z,min_eq_left (A.law.nn w),min_eq_left (T.law.nn w)]
    · exact min_le_min le_rfl (h w z)
  exact ⟨A,⟨mb,fun R k => le.trans (near.2 R k)⟩,mc,le.antisymm (near.2 _ mb)⟩

variable [Nonempty Y]

theorem neutral_turns {b c : Mask Y n} {P Q T : Kernel Y n}
    (hp : Common b P Q) (hc : Common c P Q)
    (near : Nearest b P Q T) (hd : Prune b c Q) (h : ∀ w, turns c w ≤ d) :
    P.law.tv Q.law ≤ Sharp.frontier d (P.law.tv T.law) := by
  obtain ⟨A,_,mc,k⟩ := prune hp near hd
  rw [← k]
  exact turns_bound hc mc h

def allObserved (Y : Type) : (n : ℕ) → Mask Y n
  | 0 => ()
  | n+1 => (false,fun _ => allObserved Y n)

omit [Nonempty Y] in
theorem observed_only (n : ℕ) {Q T : Kernel Y n} (h : Match (allObserved Y n) Q T) :
    Q = T := by
  induction n with
  | zero =>
    cases (show Unit from Q)
    cases (show Unit from T)
    rfl
  | succ n ih =>
    have r := (h.1 rfl).symm
    have t : Q.next = T.next := funext fun j => ih (h.2 j)
    exact Prod.ext r t

omit [Nonempty Y] in
theorem deterministic {b : Mask Y n} {P Q T : Kernel Y n}
    (hp : Common b P Q) (near : Nearest b P Q T) (hd : Prune b (allObserved Y n) Q) :
    P.law.tv T.law = P.law.tv Q.law := by
  obtain ⟨A,_,mc,k⟩ := prune hp near hd
  rw [← k,observed_only _ mc]

theorem deterministic_retention {b : Mask Y n} {P Q : Kernel Y n} {D : ℝ} {e : Bool}
    (hp : Common b P Q) (hd : Prune b (allObserved Y n) Q) (h : Best e m b P Q D) :
    fraction m * P.law.tv Q.law ≤ D ∧ D ≤ P.law.tv Q.law := by
  obtain ⟨T,k,_⟩ := projection b P Q
  obtain ⟨l,u,_⟩ := retention h k
  rw [deterministic hp k hd] at l u
  exact ⟨l,u⟩

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n : ℕ}

def blend (p q : Prob Y) {a : ℝ} (ha : UnitI a) : Prob Y where
  p i := a*p.p i+(1-a)*q.p i
  nn i := add_nonneg (mul_nonneg ha.1 (p.nn _))
    (mul_nonneg (sub_nonneg.mpr ha.2) (q.nn _))
  sum := by rw [sum_add_distrib,← mul_sum,← mul_sum,p.sum,q.sum]; ring

theorem blend_pos (p q : Prob Y) {a : ℝ} (ha : UnitI a)
    (hp : ∀ i, 0 < p.p i) (hq : ∀ i, 0 < q.p i) (i : Y) :
    0 < (blend p q ha).p i := by
  rcases ha.1.eq_or_lt with z|z
  · simp [blend,← z,hq]
  · exact add_pos_of_pos_of_nonneg (mul_pos z (hp i))
      (mul_nonneg (sub_nonneg.mpr ha.2) (q.nn i))

theorem blend_same (q : Prob Y) {a : ℝ} (ha : UnitI a) : blend q q ha = q := by
  ext i
  simp only [blend]
  ring

theorem mix_kernel {b : Mask Y n} {P Q : Kernel Y n}
    (hp : P.Full) (hq : Q.Full) (hc : Common b P Q) {a : ℝ} (ha : UnitI a) :
    ∃ A : Kernel Y n, A.Full ∧ Common b A Q ∧ A.law = blend P.law Q.law ha := by
  induction n generalizing a with
  | zero =>
    refine ⟨P,hp,hc,?_⟩
    ext i
    change (1:ℝ) = a*1+(1-a)*1
    ring
  | succ n ih =>
    let r := blend P.row Q.row ha
    have pos : ∀ j, 0 < r.p j := blend_pos P.row Q.row ha hp.1 hq.1
    let t := fun j => a*P.row.p j/r.p j
    have k (j : Y) : UnitI (t j) := by
      refine ⟨div_nonneg (mul_nonneg ha.1 (P.row.nn j)) (pos j).le,
        (div_le_one (pos j)).mpr ?_⟩
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.2) (Q.row.nn j))
    choose A full same eq using fun j => ih (hp.2 j) (hq.2 j) (hc.2 j) (k j)
    let M : Kernel Y (n+1) := (r,A)
    refine ⟨M,⟨pos,full⟩,⟨fun h => ?_,same⟩,?_⟩
    · change blend P.row Q.row ha = Q.row
      rw [hc.1 h,blend_same]
    · ext w
      obtain ⟨j,u⟩ := (show Y × Path Y n from w)
      change r.p j * (A j).law.p u =
        a*(P.row.p j*(P.next j).law.p u)+(1-a)*(Q.row.p j*(Q.next j).law.p u)
      rw [eq j]
      change r.p j*(t j*(P.next j).law.p u+(1-t j)*(Q.next j).law.p u) = _
      have w1 : r.p j*t j = a*P.row.p j := mul_div_cancel₀ _ (pos j).ne'
      have w2 : r.p j*(1-t j) = (1-a)*Q.row.p j := by
        rw [mul_sub,mul_one,w1]
        change (a*P.row.p j+(1-a)*Q.row.p j)-_ = _
        ring
      rw [mul_add,← mul_assoc,w1,← mul_assoc (r.p j),w2]
      ring

theorem blend_tv (p q : Prob Y) {a : ℝ} (ha : UnitI a) :
    (blend p q ha).tv q = a*p.tv q := by
  have e (i : Y) : |(blend p q ha).p i-q.p i| = a*|p.p i-q.p i| := by
    rw [show (blend p q ha).p i-q.p i = a*(p.p i-q.p i) by
      simp only [blend]; ring,abs_mul,abs_of_nonneg ha.1]
  have k := (blend p q ha).tv_abs q
  simp only [e,← mul_sum,Prob.tv_abs] at k
  linarith only [k]

theorem blend_reverse (p q : Prob Y) {a : ℝ} (ha : UnitI a) :
    p.tv (blend p q ha) = (1-a)*p.tv q := by
  have e (i : Y) : |p.p i-(blend p q ha).p i| = (1-a)*|p.p i-q.p i| := by
    rw [show p.p i-(blend p q ha).p i = (1-a)*(p.p i-q.p i) by
      simp only [blend]; ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha.2)]
  have k := p.tv_abs (blend p q ha)
  simp only [e,← mul_sum,Prob.tv_abs] at k
  linarith only [k]

theorem change_tv (p q t : Prob Y) {a : ℝ} (ha : UnitI a) :
    (blend p q ha).tv t ≤ p.tv t+(1-a)*p.tv q := by
  obtain ⟨g,hg,e,_⟩ := (blend p q ha).best_test t
  have h : (blend p q ha).mean g-p.mean g ≤ (1-a)*p.tv q := by
    have k := p.test_le (blend p q ha) (f:=fun i => 1-g i)
      ⟨fun i => sub_nonneg.mpr (hg.2 i),fun i => sub_le_self _ (hg.1 i)⟩
    rw [Prob.mean_sub,Prob.mean_sub,Prob.const,Prob.const,blend_reverse] at k
    linarith only [k]
  linarith only [e,h,p.test_le t hg]

variable [Nonempty Y]

theorem common_pad {b : Mask Y n} {P Q : Kernel Y n} (h : Common b P Q) (t : ℝ) :
    Common b (P.pad t) (Q.pad t) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun e => ?_,fun j => ih (h.2 j)⟩
    rw [Kernel.pad_row,Kernel.pad_row,h.1 e]

theorem match_pad {b : Mask Y n} {Q T : Kernel Y n} (h : Match b Q T) (t : ℝ) :
    Match b (Q.pad t) (T.pad t) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun e => ?_,fun j => ih (h.2 j)⟩
    rw [Kernel.pad_row,Kernel.pad_row,h.1 e]

theorem pad_mass (P : Kernel Y n) (w : Path Y n) :
    Continuous fun t => (P.pad t).law.p w := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    obtain ⟨j,u⟩ := (show Y × Path Y n from w)
    simp only [Kernel.law_step,Kernel.pad_row,Kernel.pad_next]
    exact (P.row.pad_cont j).mul (ih (P.next j) u)

theorem pad_tv (P Q : Kernel Y n) :
    Continuous fun t => (P.pad t).law.tv (Q.pad t).law :=
  continuous_const.sub (continuous_finsetSum _ fun w _ =>
    (pad_mass P w).min (pad_mass Q w))

end
end Credit.Hidden

namespace Credit.Hidden
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] [Nonempty Y] {n d : ℕ} {v ε : ℝ}

theorem above (hd : 1 ≤ d) (hv : 0 ≤ v) (hv' : v < 1) (he : 0 < ε) :
    ∃ s : ℝ, UnitI s ∧ v < Sharp.frontier d s ∧
      s + Sharp.frontier d s - v < inverse d v + ε := by
  let r := inverse d v
  obtain ⟨hr,e⟩ := inverse_spec hd (show UnitI v from ⟨hv,hv'.le⟩)
  have k : r < 1 := by
    apply lt_of_le_of_ne hr.2
    intro h
    exact hv'.ne (e.symm.trans ((congrArg (Sharp.frontier d) h).trans (one_frontier hd)))
  let a := min (1-r) (ε/((d:ℝ)+2))
  have a0 : 0 < a := lt_min (sub_pos.mpr k) (div_pos he (by positivity))
  have a1 : r+a ≤ 1 := by linarith only [show a ≤ 1-r from min_le_left _ _]
  have a2 : a*((d:ℝ)+2) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < (d:ℝ)+2)).mp (min_le_right _ _)
  have l := Sharp.frontier_lipschitz d hr.1 (show r ≤ r+a from le_add_of_nonneg_right a0.le) a1
  refine ⟨r+a,⟨add_nonneg hr.1 a0.le,a1⟩,?_,?_⟩
  · exact e.symm.trans_lt (strict hd hr.1 (lt_add_of_pos_right r a0) a1)
  · change r+a+Sharp.frontier d (r+a)-v < r+ε
    change Sharp.frontier d r = v at e
    linarith only [e,l,a2,a0]

theorem positive_adjust {b : Mask Y n} {P Q T : Kernel Y n}
    (hp : Common b P Q) (ht : Match b Q T) {c : ℝ}
    (hv : 0 ≤ v) (h : v < P.law.tv Q.law) (k : P.law.tv T.law + P.law.tv Q.law-v < c) :
    ∃ A B C : Kernel Y n, A.Full ∧ B.Full ∧ C.Full ∧
      Common b A B ∧ Match b B C ∧ A.law.tv B.law = v ∧ A.law.tv C.law < c := by
  let f := fun t => (P.pad t).law.tv (Q.pad t).law
  let g := fun t => (P.pad t).law.tv (T.pad t).law + f t-v
  have fg : Continuous g := ((pad_tv P T).add (pad_tv P Q)).sub continuous_const
  have o : IsOpen ({t | v < f t} ∩ {t | g t < c}) :=
    (isOpen_lt continuous_const (pad_tv P Q)).inter (isOpen_lt fg continuous_const)
  have z : (0:ℝ) ∈ ({t | v < f t} ∩ {t | g t < c}) := by
    exact ⟨by simpa only [Set.mem_ofPred_eq,f,Kernel.pad_zero] using h,
      by simpa only [Set.mem_ofPred_eq,g,f,Kernel.pad_zero] using k⟩
  have d : (0:ℝ) ∈ closure (Set.Ioc (0:ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact unit_zero
  obtain ⟨t,⟨l,u⟩,a,_⟩ := mem_closure_iff.mp d _ o z
  change v < f t at l
  have ft : 0 < f t := hv.trans_lt l
  have ratio : UnitI (v/f t) := ⟨div_nonneg hv ft.le,(div_le_one ft).mpr l.le⟩
  obtain ⟨A,full,com,e⟩ := mix_kernel (P.pad_pos a) (Q.pad_pos a) (common_pad hp t) ratio
  refine ⟨A,Q.pad t,T.pad t,full,Q.pad_pos a,T.pad_pos a,com,match_pad ht t,?_,?_⟩
  · rw [e,blend_tv]
    exact div_mul_cancel₀ _ ft.ne'
  · rw [e]
    apply lt_of_le_of_lt (change_tv _ _ _ ratio)
    change (P.pad t).law.tv (T.pad t).law + (1-v/f t)*f t < c
    change (P.pad t).law.tv (T.pad t).law + f t-v < c at u
    rw [sub_mul,one_mul,div_mul_cancel₀ _ ft.ne']
    linarith only [u]

theorem positive_sharp {l r : Y} (ne : l ≠ r) (es : List Bool)
    (hd : 1 ≤ Sharp.count es) (hv : 0 < v) (hv' : v < 1) (he : 0 < ε) :
    ∃ P Q T : Kernel Y es.length, P.Full ∧ Q.Full ∧ T.Full ∧
      Common (fixed Y es) P Q ∧ Match (fixed Y es) Q T ∧ P.law.tv Q.law = v ∧
      inverse (Sharp.count es) v ≤ P.law.tv T.law ∧
      P.law.tv T.law < inverse (Sharp.count es) v + ε ∧
      ∀ (e : Bool) (m : ℕ) (D : ℝ), Best e m (fixed Y es) P Q D →
        fraction m * inverse (Sharp.count es) v ≤ D ∧ D < inverse (Sharp.count es) v + ε := by
  obtain ⟨s,hs,lo,hi⟩ := above hd hv.le hv' he
  obtain ⟨w,_,_,_,_,t⟩ := Sharp.binary_attains (Sharp.count es) s hs.1 hs.2
  have seg : UnitI (Sharp.frontier (Sharp.count es) s) := t ▸ w.tv_unit false
  obtain ⟨P,Q,T,hp,hq,near,k⟩ := sharp_projection ne es hd seg
  have e : P.law.tv T.law = s :=
    k.trans ((inverse_unique hd seg).unique (inverse_spec hd seg) ⟨hs,rfl⟩)
  have j : P.law.tv T.law+P.law.tv Q.law-v < inverse (Sharp.count es) v+ε := by
    rw [e,hq]
    exact hi
  obtain ⟨A,B,C,a,b,c,com,mat,eq,lt⟩ := positive_adjust hp near.1 hv.le (lo.trans_eq hq.symm) j
  refine ⟨A,B,C,a,b,c,com,mat,eq,?_,lt,?_⟩
  · rw [← eq]
    exact lower_fixed es hd com mat
  · intro exactSize m D best
    have z := price_fixed es hd com best
    rw [eq] at z
    obtain ⟨v,_,f,k,rfl⟩ := best.1
    exact ⟨z,lt_of_le_of_lt (upper k.valid mat) lt⟩

end
end Credit.Hidden

#print axioms Credit.Hidden.ticket_attain
#print axioms Credit.Hidden.ticket_bound
#print axioms Credit.Hidden.raise
#print axioms Credit.Hidden.disintegrate
#print axioms Credit.Hidden.flow_iff
#print axioms Credit.Hidden.projection
#print axioms Credit.Hidden.upper
#print axioms Credit.Hidden.exact_hidden
#print axioms Credit.Hidden.exact_obs
#print axioms Credit.Hidden.recover_aux
#print axioms Credit.Hidden.recover
#print axioms Credit.Hidden.lower
#print axioms Credit.Hidden.optimum
#print axioms Credit.Hidden.retention
#print axioms Credit.Hidden.no_action_replies
#print axioms Credit.Hidden.rate
#print axioms Credit.Hidden.dominate
#print axioms Credit.Hidden.known_model
#print axioms Credit.Hidden.masked_eq
#print axioms Credit.Hidden.leaf_sum
#print axioms Credit.Hidden.tv_alternate
#print axioms Credit.Hidden.tv_physical
#print axioms Credit.Hidden.turns_bound
#print axioms Credit.Hidden.fixed_bound
#print axioms Credit.Hidden.linear
#print axioms Credit.Hidden.bit_tree
#print axioms Credit.Hidden.strict
#print axioms Credit.Hidden.inverse_unique
#print axioms Credit.Hidden.price_hidden
#print axioms Credit.Hidden.price_fixed
#print axioms Credit.Hidden.sharp_projection
#print axioms Credit.Hidden.many_replies
#print axioms Credit.Hidden.sharp_policy
#print axioms Credit.Hidden.six_pairs
#print axioms Credit.Hidden.prune
#print axioms Credit.Hidden.neutral_turns
#print axioms Credit.Hidden.deterministic_retention
#print axioms Credit.Hidden.mix_kernel
#print axioms Credit.Hidden.positive_adjust
#print axioms Credit.Hidden.positive_sharp
