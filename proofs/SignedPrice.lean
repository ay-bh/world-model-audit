import HiddenPolicy

namespace Credit.Hidden.Signed
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n : ℕ}

def Safe (b : Mask Y n) (Q : Kernel Y n) (g : Path Y n → ℝ) : Prop :=
  ∀ A T : Kernel Y n, Match b Q T → Common b A T → A.law.mean g ≤ A.law.tv T.law

def Best (b : Mask Y n) (P Q : Kernel Y n) (v : ℝ) : Prop :=
  (∃ g, Safe b Q g ∧ P.law.mean g = v) ∧ ∀ g, Safe b Q g → P.law.mean g ≤ v

def Pure : {n : ℕ} → Mask Y n → Kernel Y n → Prop
  | 0,_,_ => True
  | _+1,b,T => (hidden b = true → ∃ j, T.row = Prob.point j) ∧
      ∀ j, Pure (rest b j) (T.next j)

def flip : {n : ℕ} → Mask Y n → Mask Y n
  | 0,_ => ()
  | _+1,b => (!hidden b,fun j => flip (rest b j))

theorem flip_match (b : Mask Y n) (A T : Kernel Y n) :
    Match (flip b) T A ↔ Common b A T := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · intro h
      refine ⟨fun e => h.1 ?_,fun j => (ih _ _ _).mp (h.2 j)⟩
      change (!hidden b) = false
      simp [e]
    · intro h
      refine ⟨fun e => h.1 ?_,fun j => (ih _ _ _).mpr (h.2 j)⟩
      change (!hidden b) = false at e
      simpa using e

theorem self (b : Mask Y n) (T : Kernel Y n) : Common b T T := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => rfl,fun j => ih _ _⟩

theorem thin {b : Mask Y n} {A T : Kernel Y n} {u : Path Y n → ℝ}
    (hp : Pure b T) (hc : Common b A T) (hu : 0 ≤ u) (h : u ≤ A.law.p) :
    Flow (flip b) T u := by
  classical
  induction n with
  | zero => trivial
  | succ n ih =>
    intro j
    refine ⟨fun e => ?_,ih (hp.2 j) (hc.2 j) (u:=cut u j)
      (fun w => hu (j,w)) (fun w => (h (j,w)).trans ?_)⟩
    · change (!hidden b) = false at e
      have hb : hidden b = true := by simpa using e
      obtain ⟨i,k⟩ := hp.1 hb
      have z (y : Y) (ne : i ≠ y) : mass (cut u y) = 0 := by
        have t : mass (cut A.law.p y) = 0 := by
          rw [cut_sum,hc.1 hb,k]
          simp [Prob.point,ne]
        exact le_antisymm ((mass_mono (u:=cut u y) (v:=cut A.law.p y) (fun w => h (y,w))).trans_eq t)
          (sum_nonneg (fun w _ => hu (y,w)))
      have l : mass u = mass (cut u i) := by
        rw [mass_cut]
        exact sum_eq_single_of_mem i (mem_univ _) fun y _ hn => z y hn.symm
      by_cases ne : i=j
      · subst j
        simp [l,k,Prob.point]
      · simp [z j ne,k,Prob.point,ne]
    · rw [Kernel.law_step]
      exact mul_le_of_le_one_left ((A.next j).law.nn w) (A.row.le_one j)

theorem thin_kernel {b : Mask Y n} {A T : Kernel Y n} {u : Path Y n → ℝ}
    (hp : Pure b T) (hc : Common b A T) (hu : 0 ≤ u) (h : u ≤ A.law.p) :
    ∃ S : Kernel Y n, Common b S T ∧ ∀ w, u w = mass u*S.law.p w := by
  obtain ⟨S,k,e⟩ := disintegrate _ _ hu (thin hp hc hu h)
  exact ⟨S,(flip_match _ _ _).mp k,e⟩

theorem dirac (w : Path Y n) :
    ∃ A : Kernel Y n, ∀ g, A.law.mean g = g w := by
  induction n with
  | zero =>
    refine ⟨(),fun g => ?_⟩
    cases w
    rw [Prob.mean,cost,sum_path_end]
    exact one_mul _
  | succ n ih =>
    obtain ⟨j,t⟩ := (show Y × Path Y n from w)
    obtain ⟨S,h⟩ := ih t
    let A : Kernel Y (n+1) := (Prob.point j,fun _ => S)
    refine ⟨A,fun g => ?_⟩
    rw [Kernel.mean_step]
    change (Prob.point j).mean (fun y => S.law.mean (cut g y)) = g (j,t)
    rw [Prob.mean_point,h]
    rfl

theorem match_symm {b : Mask Y n} {A T : Kernel Y n} (h : Match b A T) : Match b T A := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun e => (h.1 e).symm, fun j => ih (h.2 j)⟩

theorem Safe.ceiling {b : Mask Y n} {Q : Kernel Y n} {g : Path Y n → ℝ}
    (h : Safe b Q g) (w : Path Y n) : g w ≤ 1 := by
  obtain ⟨A,k⟩ := dirac w
  rw [← k g]
  exact (h _ _ (match_symm (masked_match b A Q)) (masked_common b A Q)).trans (A.law.tv_one _)

variable [Nonempty Y]

theorem pure_ticket (b : Mask Y n) (Q : Kernel Y n) (g : Path Y n → ℝ) :
    ∃ T : Kernel Y n, Match b Q T ∧ Pure b T ∧ T.law.mean g = ticket b Q g := by
  induction n with
  | zero =>
    refine ⟨Q,trivial,trivial,?_⟩
    rw [Prob.mean,cost,sum_path_end]
    exact one_mul _
  | succ n ih =>
    choose T same pure eq using fun j => ih (rest b j) (Q.next j) (cut g j)
    let x := fun j => ticket (rest b j) (Q.next j) (cut g j)
    cases h : hidden b with
    | true =>
      obtain ⟨i,hi⟩ := top_at x
      refine ⟨(Prob.point i,T),⟨by simp [h],same⟩,⟨fun _ => ⟨i,rfl⟩,pure⟩,?_⟩
      rw [ticket_hidden _ _ _ h]
      refine (Kernel.mean_step (n:=n) (Prob.point i,T) g).trans ?_
      change (Prob.point i).mean (fun j => (T j).law.mean (cut g j)) = top x
      rw [Prob.mean_point,hi]
      exact eq i
    | false =>
      refine ⟨(Q.row,T),⟨fun _ => rfl,same⟩,⟨by simp [h],pure⟩,?_⟩
      rw [ticket_obs _ _ _ h]
      refine (Kernel.mean_step (n:=n) (Q.row,T) g).trans ?_
      exact Q.row.congr eq

end
end Credit.Hidden.Signed

namespace Credit.Hidden.Signed
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n : ℕ} {Ω : Type} [Fintype Ω]

theorem scale_cost {u : Ω → ℝ} {p : Prob Ω} (e : ∀ i, u i = mass u*p.p i)
    (g : Ω → ℝ) : cost u g = mass u*p.mean g := by
  simp only [cost,Prob.mean,← mul_assoc,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [e i]

theorem overlap {p q : Prob Ω} {u : Ω → ℝ} (hp : u ≤ p.p) (hq : u ≤ q.p) :
    p.tv q ≤ 1-mass u :=
  sub_le_sub le_rfl (mass_mono (fun i => le_min (hp i) (hq i)))

theorem Safe.restricted {b : Mask Y n} {Q T : Kernel Y n} {g u : Path Y n → ℝ}
    (h : Safe b Q g) (ht : Match b Q T) (hp : Pure b T)
    (h0 : 0 ≤ u) (hu : u ≤ T.law.p) : cost u g ≤ mass u*(1-mass u) := by
  obtain ⟨A,hc,k⟩ := thin_kernel hp (self b T) h0 hu
  have a0 : 0 ≤ mass u := sum_nonneg fun i _ => h0 i
  have a1 : mass u ≤ 1 := (mass_mono hu).trans_eq T.law.sum
  have l : u ≤ A.law.p := fun i =>
    (k i).trans_le (mul_le_of_le_one_left (A.law.nn i) a1)
  rw [scale_cost k]
  exact mul_le_mul_of_nonneg_left ((h A T ht hc).trans (overlap l hu)) a0

def excess (g : Ω → ℝ) (c : ℝ) (i : Ω) := max (g i-c) 0
def part (p : Prob Ω) (g : Ω → ℝ) (c : ℝ) (i : Ω) :=
  if c < g i then p.p i else 0

theorem part_range (p : Prob Ω) (g : Ω → ℝ) (c : ℝ) :
    0 ≤ part p g c ∧ part p g c ≤ p.p := by
  constructor <;> intro i <;> simp only [part,Pi.zero_apply] <;> split <;> first | exact p.nn _ | exact le_rfl

theorem excess_id (p : Prob Ω) (g : Ω → ℝ) (c : ℝ) :
    p.mean (excess g c) = cost (part p g c) g - c*mass (part p g c) := by
  rw [Prob.mean,cost,cost,mass,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold excess part
  split
  · next h =>
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    ring
  · next h =>
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    ring

theorem Safe.pure_excess {b : Mask Y n} {Q T : Kernel Y n} {g : Path Y n → ℝ}
    (h : Safe b Q g) (ht : Match b Q T) (hp : Pure b T) (m : ℝ) :
    T.law.mean (excess g (1-2*m)) ≤ m^2 := by
  obtain ⟨u,v⟩ := part_range T.law g (1-2*m)
  rw [excess_id]
  linarith only [h.restricted ht hp u v,sq_nonneg (mass (part T.law g (1-2*m))-m)]

theorem test_scaled (p q : Prob Ω) {g : Ω → ℝ} {a : ℝ}
    (h0 : 0 ≤ g) (h : ∀ i, g i ≤ a) (ha : 0 ≤ a) :
    p.mean g - q.mean g ≤ a*p.tv q := by
  rcases ha.eq_or_lt with z|z
  · have f : g = fun _ => 0 := funext fun i => le_antisymm ((h i).trans_eq z.symm) (h0 i)
    rw [f,Prob.const,Prob.const,← z]
    simp
  · have k := p.test_le q (f:=fun i => g i/a)
      ⟨fun i => div_nonneg (h0 i) z.le,fun i => (div_le_one z).mpr (h i)⟩
    rw [Prob.div_mean,Prob.div_mean,← sub_div] at k
    rw [mul_comm]
    exact (div_le_iff₀ z).mp k

variable [Nonempty Y]

theorem Safe.excess_bound {b : Mask Y n} {Q T : Kernel Y n} {g : Path Y n → ℝ}
    (h : Safe b Q g) (ht : Match b Q T) (m : ℝ) :
    T.law.mean (excess g (1-2*m)) ≤ m^2 := by
  obtain ⟨W,hw,p,e⟩ := pure_ticket b Q (excess g (1-2*m))
  exact (ticket_bound ht _).trans (e.symm.trans_le (h.pure_excess hw p m))

theorem Safe.upper {b : Mask Y n} {P Q T : Kernel Y n} {g : Path Y n → ℝ}
    (h : Safe b Q g) (ht : Match b Q T) :
    P.law.mean g ≤ 2*P.law.tv T.law-(P.law.tv T.law)^2 := by
  let d := P.law.tv T.law
  let m := 1-d
  let c := 1-2*m
  have m0 : 0 ≤ m := sub_nonneg.mpr (P.law.tv_one T.law)
  have bound : ∀ w, excess g c w ≤ 2*m := by
    intro w
    refine max_le ?_ (by positivity)
    unfold c
    linarith only [h.ceiling w]
  have t := test_scaled P.law T.law (fun w => le_max_right (g w-c) 0) bound (by positivity)
  have u : T.law.mean (excess g c) ≤ m^2 := h.excess_bound ht m
  have k := P.law.mono (f:=g) (g:=fun w => c + excess g c w)
    (fun w => sub_le_iff_le_add'.mp (le_max_left _ _))
  rw [Prob.mean_add,Prob.const] at k
  change P.law.mean (excess g c)-T.law.mean (excess g c) ≤ 2*m*d at t
  change P.law.mean g ≤ 2*d-d^2
  linarith only [k,t,u,show c=1-2*m from rfl,
    show m^2 = 1-2*d+d^2 by unfold m; ring,
    show 2*m*d = 2*d-2*d^2 by unfold m; ring,show m=1-d from rfl]

theorem lower (b : Mask Y n) (P Q : Kernel Y n) :
    ∃ T : Kernel Y n, Nearest b P Q T ∧
      ∃ g : Path Y n → ℝ, Safe b Q g ∧ P.law.mean g = P.law.tv T.law := by
  obtain ⟨T,hT,⟨v,_,f,h,e⟩,_⟩ := known_model b P Q
  refine ⟨T,hT,fun w => f w-v,?_,by rw [Prob.mean_sub,Prob.const,e]⟩
  intro A S hs _
  rw [Prob.mean_sub,Prob.const,← h.2 S hs]
  exact A.law.test_le S.law ⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩

end
end Credit.Hidden.Signed

namespace Credit.Hidden.Signed
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n : ℕ}

def violation (A T : Kernel Y n) (g : Path Y n → ℝ) (x y : ℝ) :=
  x*A.law.mean g - x + common A.law T.law x y

theorem violation_one (A T : Kernel Y n) (g : Path Y n → ℝ) :
    violation A T g 1 1 = A.law.mean g-A.law.tv T.law := by
  simp only [violation,common,Prob.tv,one_mul]
  ring

theorem violation_scale (A T : Kernel Y n) (g : Path Y n → ℝ)
    (x y : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    violation A T g (x*a) (y*a) = a*violation A T g x y := by
  rw [violation,violation,mul_comm x a,mul_comm y a,common_scale _ _ ha]
  ring

theorem violation_step (A T : Kernel Y (n+1)) (g : Path Y (n+1) → ℝ) (x y : ℝ) :
    violation A T g x y = ∑ j, violation (A.next j) (T.next j) (cut g j)
      (x*A.row.p j) (y*T.row.p j) := by
  have c : common A.law T.law x y = ∑ j, common (A.next j).law (T.next j).law
      (x*A.row.p j) (y*T.row.p j) := by
    rw [common,sum_path]
    simp only [common,Kernel.law_step,mul_assoc]
  rw [violation,c,Kernel.mean_step]
  simp only [violation,sum_add_distrib,sum_sub_distrib]
  rw [← mul_sum,A.row.sum,mul_one]
  unfold Prob.mean cost
  rw [mul_sum]
  simp only [mul_assoc,cut]

theorem violation_hidden (A T : Kernel Y (n+1)) (g : Path Y (n+1) → ℝ) (x y : ℝ)
    (h : A.row = T.row) :
    violation A T g x y =
      T.row.mean (fun j => violation (A.next j) (T.next j) (cut g j) x y) := by
  rw [violation_step,h]
  exact sum_congr rfl (fun i _ => violation_scale _ _ _ _ _ (T.row.nn i))

variable [Nonempty Y]

theorem purify {b : Mask Y n} {Q A T : Kernel Y n} (k : Match b Q T)
    (h : Common b A T) (g : Path Y n → ℝ) (x y : ℝ) :
    ∃ P S : Kernel Y n, Match b Q S ∧ Pure b S ∧ Common b P S ∧
      violation A T g x y ≤ violation P S g x y := by
  induction n generalizing x y with
  | zero => exact ⟨A,T,k,trivial,h,le_rfl⟩
  | succ n ih =>
    cases e : hidden b with
    | false =>
      choose P S matchS pureS same val using fun j =>
        ih (k.2 j) (h.2 j) (cut g j) (x*A.row.p j) (y*T.row.p j)
      let U : Kernel Y (n+1) := (A.row,P)
      let V : Kernel Y (n+1) := (T.row,S)
      refine ⟨U,V,⟨k.1,matchS⟩,⟨by simp [e],pureS⟩,⟨h.1,same⟩,?_⟩
      rw [violation_step,violation_step]
      exact sum_le_sum fun j _ => val j
    | true =>
      choose P S matchS pureS same val using fun j =>
        ih (k.2 j) (h.2 j) (cut g j) x y
      let v := fun j => violation (P j) (S j) (cut g j) x y
      obtain ⟨i,hi⟩ := top_at v
      let U : Kernel Y (n+1) := (Prob.point i,P)
      let V : Kernel Y (n+1) := (Prob.point i,S)
      refine ⟨U,V,⟨by simp [e],matchS⟩,⟨fun _ => ⟨i,rfl⟩,pureS⟩,⟨fun _ => rfl,same⟩,?_⟩
      rw [violation_hidden A T g x y (h.1 e),violation_hidden U V g x y rfl]
      apply (T.row.mono val).trans
      change T.row.mean v ≤ (Prob.point i).mean v
      rw [Prob.mean_point,← hi]
      exact (T.row.mono (fun j => le_top v j)).trans_eq (T.row.const _)

theorem pure_iff (b : Mask Y n) (Q : Kernel Y n) (g : Path Y n → ℝ) :
    Safe b Q g ↔ ∀ A T : Kernel Y n, Match b Q T → Pure b T →
      Common b A T → A.law.mean g ≤ A.law.tv T.law := by
  refine ⟨fun h A T k _ e => h A T k e,?_⟩
  intro h A T k e
  obtain ⟨P,S,s,p,c,t⟩ := purify k e g 1 1
  rw [violation_one,violation_one] at t
  linarith only [t,h P S s p c]

end
end Credit.Hidden.Signed

namespace Credit.Hidden.Signed
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}

def Allowed : {n : ℕ} → Mask Y n → Kernel Y n → Path Y n → Prop
  | 0,_,_,_ => True
  | _+1,b,T,w => (hidden b = true → T.row = Prob.point (Prod.fst w)) ∧
      Allowed (rest b (Prod.fst w)) (T.next (Prod.fst w)) (Prod.snd w)

def peak (b : Mask Y n) (T : Kernel Y n) (g : Path Y n → ℝ) :=
  ticket (flip b) T g

theorem peak_point {b : Mask Y (n+1)} {T : Kernel Y (n+1)} (e : hidden b = true)
    (g : Path Y (n+1) → ℝ) {j : Y} (k : T.row = Prob.point j) :
    peak b T g = peak (rest b j) (T.next j) (cut g j) := by
  have h : hidden (flip b) = false := by
    change (!hidden b)=false
    simp [e]
  rw [peak,ticket_obs _ _ _ h,k,Prob.mean_point]
  rfl

theorem peak_top {b : Mask Y (n+1)} {T : Kernel Y (n+1)} (e : hidden b = false)
    (g : Path Y (n+1) → ℝ) :
    peak b T g = top (fun j => peak (rest b j) (T.next j) (cut g j)) := by
  have h : hidden (flip b) = true := by
    change (!hidden b)=true
    simp [e]
  rw [peak,ticket_hidden _ _ _ h]
  rfl

theorem peak_attain {b : Mask Y n} {T : Kernel Y n} (hp : Pure b T)
    (g : Path Y n → ℝ) : ∃ w, Allowed b T w ∧ peak b T g = g w := by
  induction n with
  | zero => exact ⟨(),trivial,rfl⟩
  | succ n ih =>
    cases e : hidden b with
    | true =>
      obtain ⟨j,k⟩ := hp.1 e
      obtain ⟨w,h,a⟩ := ih (hp.2 j) (cut g j)
      exact ⟨(j,w),⟨fun _ => k,h⟩,(peak_point e g k).trans a⟩
    | false =>
      obtain ⟨j,k⟩ := top_at (fun j => peak (rest b j) (T.next j) (cut g j))
      obtain ⟨w,h,a⟩ := ih (hp.2 j) (cut g j)
      exact ⟨(j,w),⟨by simp [e],h⟩,(peak_top e g).trans (k.trans a)⟩

theorem peak_bound {b : Mask Y n} {T : Kernel Y n}
    {w : Path Y n} (h : Allowed b T w) (g : Path Y n → ℝ) : g w ≤ peak b T g := by
  induction n with
  | zero =>
    cases w
    exact le_rfl
  | succ n ih =>
    revert h
    obtain ⟨j,u⟩ := (show Y × Path Y n from w)
    intro h
    have z := ih h.2 (cut g j)
    cases e : hidden b with
    | true =>
      rw [peak_point e g (h.1 e)]
      exact z
    | false =>
      rw [peak_top e g]
      exact z.trans (le_top _ _)

theorem peak_max {b : Mask Y n} {T : Kernel Y n} (hp : Pure b T)
    (g : Path Y n → ℝ) (c : ℝ) :
    peak b T (fun w => max (g w) c) = max (peak b T g) c := by
  obtain ⟨w,hw,e⟩ := peak_attain hp (fun w => max (g w) c)
  obtain ⟨x,hx,k⟩ := peak_attain hp g
  refine le_antisymm (e.trans_le (max_le_max (peak_bound hw g) le_rfl)) ?_
  rw [k]
  exact peak_bound hx (fun w => max (g w) c)

theorem peak_law (b : Mask Y n) (T : Kernel Y n) (g : Path Y n → ℝ) :
    ∃ A, Common b A T ∧ A.law.mean g = peak b T g := by
  obtain ⟨A,h,e⟩ := ticket_attain (flip b) T g
  exact ⟨A,(flip_match b A T).mp h,e⟩

end
end Credit.Hidden.Signed

namespace Credit.Hidden.Signed
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n : ℕ} {Ω : Type} [Fintype Ω]

def floorPay (g : Ω → ℝ) (c : ℝ) (w : Ω) := max (g w) c

theorem floor_id (p : Prob Ω) (g : Ω → ℝ) (c : ℝ) :
    p.mean (floorPay g c) = cost (part p g c) g+(1-mass (part p g c))*c := by
  have e : floorPay g c = fun w => c+excess g c w := by
    funext w
    unfold floorPay excess
    rw [add_max]
    simp [add_sub_cancel]
  rw [e,Prob.mean_add,Prob.const,excess_id]
  ring

theorem floor_le (p : Prob Ω) (g : Ω → ℝ) (c : ℝ)
    {u : Ω → ℝ} (hu : 0 ≤ u) (h : u ≤ p.p) :
    cost u g+(1-mass u)*c ≤ p.mean (floorPay g c) := by
  have each (i : Ω) : u i*g i+(p.p i-u i)*c ≤ p.p i*floorPay g c i := by
    have a := mul_le_mul_of_nonneg_left (le_max_left (g i) c) (show 0 ≤ u i from hu i)
    have b := mul_le_mul_of_nonneg_left (le_max_right (g i) c) (sub_nonneg.mpr (h i))
    unfold floorPay
    linarith only [a,b]
  have k := sum_le_sum (s:=univ) fun i _ => each i
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,p.sum] at k
  exact k

theorem complete_sub {b : Mask Y n} {T W : Kernel Y n} {u : Path Y n → ℝ}
    (hp : Pure b T) (hw : Common b W T) (h0 : 0 ≤ u) (h : u ≤ T.law.p)
    (g : Path Y n → ℝ) :
    ∃ A, Common b A T ∧ A.law.tv T.law ≤ 1-mass u ∧
      A.law.mean g = cost u g+(1-mass u)*W.law.mean g := by
  let v := (1:ℝ) • u + (1-mass u) • W.law.p
  have positive : 0 ≤ 1-mass u := sub_nonneg.mpr ((mass_mono h).trans_eq T.law.sum)
  have high : u ≤ v := by
    intro w
    simp only [v,one_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg positive (W.law.nn w))
  have unit : mass v = 1 := by
    unfold v
    rw [linear_mass,show mass W.law.p = 1 from W.law.sum]
    ring
  have f : Flow (flip b) T v :=
    flow_linear (thin hp (self b T) h0 h)
      (flow_kernel ((flip_match b W T).mpr hw)) 1 (1-mass u)
  let V : Prob (Path Y n) := ⟨v,h0.trans high,unit⟩
  obtain ⟨A,ha,e⟩ := (flow_iff _ _ V).mp f
  refine ⟨A,(flip_match b A T).mp ha,?_,?_⟩
  · rw [← e]
    exact overlap high h
  · rw [← e]
    change cost ((1:ℝ) • u + (1-mass u) • W.law.p) g = _
    rw [linear_left,one_mul]
    rfl

variable [Nonempty Y]

theorem pure_bound {b : Mask Y n} {T A : Kernel Y n} (hp : Pure b T)
    (ha : Common b A T) (g : Path Y n → ℝ) :
    A.law.mean g-A.law.tv T.law ≤ T.law.mean (floorPay g (peak b T g-1)) := by
  let u := fun w => min (A.law.p w) (T.law.p w)
  let v := fun w => A.law.p w-u w
  have hu : 0 ≤ u := fun w => le_min (A.law.nn w) (T.law.nn w)
  have hv : 0 ≤ v := fun w => sub_nonneg.mpr (min_le_left _ _)
  obtain ⟨B,hB,k⟩ := thin_kernel hp ha hv (fun w => sub_le_self _ (hu w))
  have l : B.law.mean g ≤ peak b T g := ticket_bound ((flip_match _ _ _).mpr hB) _
  have m : mass v = 1-mass u := by rw [mass]; simp only [v,sum_sub_distrib,A.law.sum,mass]
  have c : A.law.mean g-cost u g = cost v g := by
    simp only [Prob.mean,cost,v,sub_mul,sum_sub_distrib]
  have d := mul_le_mul_of_nonneg_left l (show 0 ≤ mass v from sum_nonneg fun w _ => hv w)
  rw [← scale_cost k,m] at d
  apply le_trans _ (floor_le T.law g (peak b T g-1) hu (fun w => min_le_right _ _))
  change A.law.mean g-(1-mass u) ≤ _
  linarith only [c,d]

theorem pure_max {b : Mask Y n} {T : Kernel Y n} (hp : Pure b T)
    (g : Path Y n → ℝ) :
    ∃ A, Common b A T ∧
      A.law.mean g-A.law.tv T.law = T.law.mean (floorPay g (peak b T g-1)) := by
  obtain ⟨W,hw,m⟩ := peak_law b T g
  obtain ⟨u,v⟩ := part_range T.law g (peak b T g-1)
  obtain ⟨A,ha,t,e⟩ := complete_sub hp hw u v g
  refine ⟨A,ha,(pure_bound hp ha g).antisymm ?_⟩
  rw [floor_id,e,m]
  linarith only [t]

theorem criterion (b : Mask Y n) (Q : Kernel Y n) (g : Path Y n → ℝ) :
    Safe b Q g ↔ ∀ T : Kernel Y n, Match b Q T → Pure b T →
      T.law.mean (fun w => max (g w) (peak b T g-1)) ≤ 0 := by
  rw [pure_iff]
  constructor
  · intro h T ht hp
    obtain ⟨A,ha,e⟩ := pure_max hp g
    exact e.ge.trans (sub_nonpos.mpr (h A T ht hp ha))
  · intro h A T ht hp ha
    exact sub_nonpos.mp ((pure_bound hp ha g).trans (h T ht hp))

end
end Credit.Hidden.Signed

namespace Credit.Hidden.Signed
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n : ℕ} {b : Mask Y n} {P Q : Kernel Y n}

theorem safe_closed (b : Mask Y n) (Q : Kernel Y n) :
    IsClosed {g : Path Y n → ℝ | Safe b Q g} := by
  apply closed_forall
  intro A
  apply closed_forall
  intro T
  by_cases k : Match b Q T
  · by_cases h : Common b A T
    · simp only [k,h,true_implies]
      have c : Continuous A.law.mean :=
        continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
      exact isClosed_le c continuous_const
    · simp [h]
  · simp [k]

variable [Nonempty Y]

theorem Safe.truncate {g : Path Y n → ℝ} (h : Safe b Q g) :
    Safe b Q (fun w => max (g w) (-1)) := by
  rw [criterion]
  intro T ht hp
  rw [peak_max hp]
  rcases le_total (peak b T g) 0 with k|k
  · have s := (flip_match b T T).mpr (self b T)
    apply (ticket_bound s _).trans
    change peak b T (fun w =>
      max (max (g w) (-1)) (max (peak b T g) (-1)-1)) ≤ 0
    rw [peak_max hp,peak_max hp]
    have u : max (peak b T g) (-1) ≤ 0 := max_le k (by norm_num)
    exact max_le u ((sub_le_self _ zero_le_one).trans u)
  · have a : -1 ≤ peak b T g := le_trans (by norm_num) k
    have c : -1 ≤ peak b T g-1 := by linarith only [k]
    simp only [max_eq_left a,max_assoc,max_eq_right c]
    exact (criterion _ _ _).mp h T ht hp

theorem optimum (b : Mask Y n) (P Q : Kernel Y n) :
    ∃ g : Path Y n → ℝ, (∀ w, -1 ≤ g w ∧ g w ≤ 1) ∧ Safe b Q g ∧
      Best b P Q (P.law.mean g) := by
  let cube := Set.Icc (fun _ : Path Y n => (-1:ℝ)) (fun _ => 1)
  let F := cube ∩ {g : Path Y n → ℝ | Safe b Q g}
  have c : IsCompact F := isCompact_Icc.inter_right (safe_closed b Q)
  have ne : F.Nonempty := by
    refine ⟨fun _ => 0,⟨fun _ => by norm_num,fun _ => zero_le_one⟩,?_⟩
    intro A T _ _
    rw [Prob.const]
    exact A.law.tv_nn _
  have d : Continuous P.law.mean :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  obtain ⟨g,k,m⟩ := c.exists_isMaxOn ne d.continuousOn
  refine ⟨g,fun w => ⟨k.1.1 w,k.1.2 w⟩,k.2,⟨g,k.2,rfl⟩,?_⟩
  intro f hf
  let a := fun w => max (f w) (-1)
  have h : a ∈ F := ⟨⟨fun _ => le_max_right _ _,hf.truncate.ceiling⟩,hf.truncate⟩
  exact (P.law.mono (fun w => le_max_left (f w) (-1))).trans (m h)

theorem bound {T : Kernel Y n} {C : ℝ}
    (near : Nearest b P Q T) (best : Best b P Q C) :
    P.law.tv T.law ≤ C ∧ C ≤ 2*P.law.tv T.law-(P.law.tv T.law)^2 := by
  obtain ⟨S,k,g,h,e⟩ := lower b P Q
  refine ⟨(near.2 S k.1).trans (e.ge.trans (best.2 g h)),?_⟩
  obtain ⟨f,hf,rfl⟩ := best.1
  exact hf.upper near.1

theorem signed_price (b : Mask Y n) (P Q : Kernel Y n) :
    ∃ T : Kernel Y n, Nearest b P Q T ∧ ∃ C : ℝ, Best b P Q C ∧
      P.law.tv T.law ≤ C ∧ C ≤ 2*P.law.tv T.law-(P.law.tv T.law)^2 := by
  obtain ⟨T,h,_⟩ := projection b P Q
  obtain ⟨g,_,_,k⟩ := optimum b P Q
  exact ⟨T,h,P.law.mean g,k,bound h k⟩

omit [Nonempty Y] in
theorem price_le {C : ℝ} (hp : Common b P Q) (best : Best b P Q C) :
    C ≤ P.law.tv Q.law := by
  obtain ⟨g,h,rfl⟩ := best.1
  exact h P Q (same _ _) hp

end
end Credit.Hidden.Signed

namespace Credit.Hidden.Signed
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n : ℕ}

def tape (Y : Type) (n : ℕ) : Mask Y (n+1) := (true,fun _ => allObserved Y n)
def centered (Q : Kernel Y (n+1)) (f : Path Y (n+1) → ℝ) (w : Path Y (n+1)) : ℝ :=
  f w-(Q.next (Prod.fst w)).law.mean (cut f (Prod.fst w))

theorem centered_value {P Q T : Kernel Y (n+1)} (f : Path Y (n+1) → ℝ)
    (h : Common (tape Y n) P T) (k : Match (tape Y n) Q T) :
    P.law.mean (centered Q f) = P.law.mean f-T.law.mean f := by
  have a : P.row = T.row := h.1 rfl
  have c (j : Y) : Q.next j = T.next j := observed_only _ (k.2 j)
  unfold centered
  rw [Prob.mean_sub,Kernel.mean_step T f]
  congr 1
  rw [Kernel.mean_step,a]
  apply T.row.congr
  intro j
  exact (Prob.const _ _).trans (congrArg (fun R : Kernel Y n => R.law.mean (cut f j)) (c j))

theorem tape_price {P Q : Kernel Y (n+1)} (h : Common (tape Y n) P Q) :
    Best (tape Y n) P Q (P.law.tv Q.law) := by
  obtain ⟨f,hf,e,_⟩ := P.law.best_test Q.law
  refine ⟨⟨centered Q f,?_,(centered_value f h (same _ Q)).trans e⟩,
    fun g hg => hg P Q (same _ Q) h⟩
  intro A T ht ha
  rw [centered_value f ha ht]
  exact A.law.test_le T.law hf

namespace Tape
variable {x : ℝ}

def coin (hx : UnitI x) : Prob Bool where
  p a := if a then x else 1-x
  nn a := by cases a; exact sub_nonneg.mpr hx.2; exact hx.1
  sum := by simp

def last (r : Prob Bool) : Kernel Bool 1 := (r,fun _ => ())
def actual (hx : UnitI x) : Kernel Bool 2 :=
  (coin hx,fun _ => last (Prob.point true))
def modelRow (hx : UnitI x) (a : Bool) : Kernel Bool 1 :=
  last (if a then Prob.point false else coin (x:=1-x)
    ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)
def model (hx : UnitI x) : Kernel Bool 2 := (coin hx,modelRow hx)
def alternate (hx : UnitI x) : Kernel Bool 2 := (Prob.point false,modelRow hx)

theorem common_tape (hx : UnitI x) : Common (tape Bool 1) (actual hx) (model hx) :=
  ⟨fun _ => rfl,fun _ => ⟨fun h => False.elim (Bool.false_ne_true h),fun _ => trivial⟩⟩

theorem match_tape (hx : UnitI x) : Match (tape Bool 1) (model hx) (alternate hx) :=
  ⟨fun h => False.elim (Bool.false_ne_true h.symm),fun _ => ⟨fun _ => rfl,fun _ => trivial⟩⟩

theorem physical_tv (hx : UnitI x) :
    (actual hx).law.tv (model hx).law = 2*x-x^2 := by
  rw [Prob.tv,sum_path]
  simp only [Fintype.sum_bool,sum_path,sum_path_end,Kernel.law_step]
  simp [actual,model,modelRow,last,Kernel.row,Kernel.next,coin,Prob.point,Kernel.law]
  have a : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  have b : (1-x)*(1-x) ≤ 1-x := mul_le_of_le_one_right a (sub_le_self _ hx.1)
  rw [min_eq_right hx.1,min_eq_right b,min_eq_left (mul_nonneg a hx.1),min_eq_left hx.1]
  ring

theorem alternate_tv (hx : UnitI x) :
    (actual hx).law.tv (alternate hx).law = x := by
  rw [Prob.tv,sum_path]
  simp only [Fintype.sum_bool,sum_path,sum_path_end,Kernel.law_step]
  simp [actual,alternate,modelRow,last,Kernel.row,Kernel.next,coin,Prob.point,Kernel.law]
  rw [min_eq_right hx.1,min_eq_left hx.1]
  ring

theorem nearest_tape (hx : UnitI x) :
    Nearest (tape Bool 1) (actual hx) (model hx) (alternate hx) := by
  refine ⟨match_tape hx,?_⟩
  intro T ht
  obtain ⟨g,hg,e⟩ := (tape_price (common_tape hx)).1
  have le := hg.upper (P:=actual hx) ht
  rw [e,physical_tv] at le
  rw [alternate_tv]
  by_contra! h
  have diff : 0 < 2-x-(actual hx).law.tv T.law := by linarith only [hx.2,h]
  nlinarith only [le,mul_pos (sub_pos.mpr h) diff]

end Tape

theorem tape_sharp {x : ℝ} (hx : UnitI x) :
    ∃ P Q T : Kernel Bool 2, Common (tape Bool 1) P Q ∧ Nearest (tape Bool 1) P Q T ∧
      P.law.tv T.law = x ∧ P.law.tv Q.law = 2*x-x^2 ∧ Best (tape Bool 1) P Q (2*x-x^2) := by
  refine ⟨_,_,_,Tape.common_tape hx,Tape.nearest_tape hx,Tape.alternate_tv hx,
    Tape.physical_tv hx,?_⟩
  rw [← Tape.physical_tv hx]
  exact tape_price (Tape.common_tape hx)

end
end Credit.Hidden.Signed

#print axioms Credit.Hidden.Signed.flip_match
#print axioms Credit.Hidden.Signed.thin
#print axioms Credit.Hidden.Signed.thin_kernel
#print axioms Credit.Hidden.Signed.Safe.ceiling
#print axioms Credit.Hidden.Signed.pure_ticket
#print axioms Credit.Hidden.Signed.Safe.restricted
#print axioms Credit.Hidden.Signed.Safe.pure_excess
#print axioms Credit.Hidden.Signed.Safe.excess_bound
#print axioms Credit.Hidden.Signed.Safe.upper
#print axioms Credit.Hidden.Signed.lower
#print axioms Credit.Hidden.Signed.violation_hidden
#print axioms Credit.Hidden.Signed.purify
#print axioms Credit.Hidden.Signed.pure_iff
#print axioms Credit.Hidden.Signed.peak_attain
#print axioms Credit.Hidden.Signed.peak_bound
#print axioms Credit.Hidden.Signed.peak_max
#print axioms Credit.Hidden.Signed.pure_bound
#print axioms Credit.Hidden.Signed.pure_max
#print axioms Credit.Hidden.Signed.criterion
#print axioms Credit.Hidden.Signed.Safe.truncate
#print axioms Credit.Hidden.Signed.optimum
#print axioms Credit.Hidden.Signed.bound
#print axioms Credit.Hidden.Signed.signed_price
#print axioms Credit.Hidden.Signed.price_le
#print axioms Credit.Hidden.Signed.centered_value
#print axioms Credit.Hidden.Signed.tape_price
#print axioms Credit.Hidden.Signed.Tape.physical_tv
#print axioms Credit.Hidden.Signed.Tape.alternate_tv
#print axioms Credit.Hidden.Signed.Tape.nearest_tape
#print axioms Credit.Hidden.Signed.tape_sharp
