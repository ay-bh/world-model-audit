import FiniteCredit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Credit
noncomputable section
open Finset Real

structure Rank (D : Type) [DecidableEq D] where
  cap : Finset D → ℝ
  zero : cap ∅ = 0
  one : ∀ S, cap S ≤ 1
  mono : ∀ {S T}, S ⊆ T → cap S ≤ cap T
  dr : ∀ {S T} {i : D}, S ⊆ T → i ∉ T →
    cap (insert i T)-cap T ≤ cap (insert i S)-cap S

namespace Rank
variable {D : Type} [DecidableEq D]

def Base (R : Rank D) (s : Finset D) (u : D → ℝ) :=
  (∑ i ∈ s, u i) = R.cap s ∧ ∀ A ⊆ s, (∑ i ∈ A, u i) ≤ R.cap A

theorem base_empty (R : Rank D) : R.Base ∅ 0 := by
  refine ⟨by simp [R.zero],?_⟩
  intro A h
  rw [subset_empty.mp h,R.zero,sum_empty]

theorem Base.bounds {R : Rank D} {s : Finset D} {u : D → ℝ} (h : R.Base s u)
    {i : D} (e : i ∈ s) : 0 ≤ u i ∧ u i ≤ R.cap {i} := by
  have a := h.2 (s.erase i) (erase_subset _ _)
  have b := R.mono (erase_subset i s)
  have c := h.1
  rw [← sum_erase_add _ _ e] at c
  exact ⟨by linarith only [a,b,c],by simpa using h.2 {i} (singleton_subset_iff.mpr e)⟩

def extend (R : Rank D) (s : Finset D) (i : D) (u : D → ℝ) :=
  Function.update u i (R.cap (insert i s)-R.cap s)

theorem extend_eq {i j : D} (R : Rank D) (s : Finset D) (u : D → ℝ) (h : j ≠ i) :
    R.extend s i u j = u j := Function.update_of_ne h _ _

theorem extend_sum (R : Rank D) {A s : Finset D} {i : D} (u : D → ℝ) (hi : i ∉ A) :
    ∑ j ∈ A, R.extend s i u j = ∑ j ∈ A, u j := by
  apply sum_congr rfl
  intro j e
  exact R.extend_eq _ _ (by rintro rfl; exact hi e)

theorem Base.extend {R : Rank D} {s : Finset D} {i : D} {u : D → ℝ}
    (h : R.Base s u) (hi : i ∉ s) : R.Base (insert i s) (R.extend s i u) := by
  constructor
  · rw [sum_insert hi,R.extend_sum _ hi,h.1]
    simp [Rank.extend]
  intro A ha
  by_cases e : i ∈ A
  · have k : A.erase i ⊆ s := by
      intro j hj
      exact (mem_insert.mp (ha (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
    rw [← sum_erase_add _ _ e,R.extend_sum _ (notMem_erase _ _)]
    have p := R.dr k hi
    rw [insert_erase e] at p
    rw [show R.extend s i u i = _ from Function.update_self _ _ _]
    linarith only [p,h.2 _ k]
  · have k : A ⊆ s := by
      intro j hj
      rcases mem_insert.mp (ha hj) with f|f
      · subst j
        exact (e hj).elim
      · exact f
    rw [R.extend_sum _ e]
    exact h.2 _ k

end Rank
end
end Credit

namespace Credit.Rank
noncomputable section
open Finset Real

variable {D Y : Type} [DecidableEq D] [Fintype Y]

def mix (q : Prob Y) (u : Y → D → ℝ) : D → ℝ := fun i => q.mean fun j => u j i

def Cover (q : Prob Y) (R : Y → Rank D) (v : D → ℝ) :=
  ∀ A : Finset D, (∑ i ∈ A, v i) ≤ q.mean (fun j => (R j).cap A)

theorem mix_sum {q : Prob Y} {R : Y → Rank D} {u : Y → D → ℝ}
    {s : Finset D} (h : ∀ j, (R j).Base s (u j)) :
    (∑ i ∈ s, mix q u i) = q.mean (fun j => (R j).cap s) := by
  unfold mix
  rw [← q.mean_fin]
  exact q.congr (fun j => (h j).1)

private theorem raise_cost {s : Finset D} {c v u : D → ℝ} {i : D} (hi : i ∈ s)
    (p : 0 ≤ c i) (a : (∑ j ∈ s, v j) ≤ ∑ j ∈ s, u j)
    (h : (∑ j ∈ s.erase i, v j*(c j-c i)) ≤ ∑ j ∈ s.erase i, u j*(c j-c i)) :
    (∑ j ∈ s, v j*c j) ≤ ∑ j ∈ s, u j*c j := by
  have e (w : D → ℝ) :
      (∑ j ∈ s.erase i, w j*(c j-c i)) = (∑ j ∈ s, w j*c j)-(∑ j ∈ s, w j)*c i := by
    have k := sum_erase_add s (fun j => w j*(c j-c i)) hi
    simp only [sub_self,mul_zero,add_zero] at k
    rw [k]
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
  rw [e v,e u] at h
  linarith only [h,mul_le_mul_of_nonneg_right a p]

theorem greedy {q : Prob Y} {R : Y → Rank D} {v : D → ℝ} (h : Cover q R v)
    (s : Finset D) (c : D → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∃ u : Y → D → ℝ, (∀ j, (R j).Base s (u j)) ∧
      (∑ i ∈ s, v i*c i) ≤ ∑ i ∈ s, mix q u i*c i := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨0,fun _ => base_empty _,by simp⟩
    obtain ⟨i,e,k⟩ := exists_min_image s c hs
    have p (j : D) (f : j ∈ s.erase i) : 0 ≤ c j-c i :=
      sub_nonneg.mpr (k j (mem_erase.mp f).2)
    obtain ⟨u,b,t⟩ := ih (s.erase i) (erase_ssubset e) (fun j => c j-c i) p
    let w : Y → D → ℝ := fun j => (R j).extend (s.erase i) i (u j)
    have a (j : Y) : (R j).Base s (w j) := by
      have l := (b j).extend (notMem_erase i s)
      rw [insert_erase e] at l
      exact l
    refine ⟨w,a,raise_cost e (hc i e) ((h s).trans_eq (mix_sum a).symm) ?_⟩
    apply t.trans_eq
    apply sum_congr rfl
    intro d hd
    have y : mix q w d = mix q u d :=
      q.congr fun j => (R j).extend_eq _ _ (mem_erase.mp hd).1
    rw [y]

end
end Credit.Rank

namespace Credit
noncomputable section
open Finset Real

theorem closed_forall {X ι : Type} [TopologicalSpace X] {P : X → ι → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact isClosed_iInter h

namespace Rank
variable {D Y : Type} [DecidableEq D] [Fintype D] [Fintype Y]

def bases (R : Y → Rank D) := {u : Y → D → ℝ | ∀ j, (R j).Base univ (u j)}

omit [Fintype Y] in
theorem bases_convex (R : Y → Rank D) : Convex ℝ (bases R) := by
  intro u hu v hv a b ha hb h j
  have e (s : Finset D) : (∑ i ∈ s, (a • u + b • v) j i) =
      a*(∑ i ∈ s, u j i)+b*(∑ i ∈ s, v j i) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,mul_sum]
  constructor
  · rw [e,(hu j).1,(hv j).1,← add_mul,h,one_mul]
  intro s hs
  rw [e]
  apply (add_le_add (mul_le_mul_of_nonneg_left ((hu j).2 s hs) ha)
    (mul_le_mul_of_nonneg_left ((hv j).2 s hs) hb)).trans_eq
  rw [← add_mul,h,one_mul]

omit [Fintype Y] in
theorem bases_compact (R : Y → Rank D) : IsCompact (bases R) := by
  apply (isCompact_Icc (a := (0 : Y → D → ℝ)) (b := 1)).of_isClosed_subset
  · have c (s : Finset D) (j : Y) :
        Continuous (fun u : Y → D → ℝ => ∑ i ∈ s, u j i) :=
      continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_apply j))
    apply closed_forall
    intro j
    have e : {u : Y → D → ℝ | (R j).Base univ (u j)} =
        {u | (∑ i, u j i) = (R j).cap univ} ∩
        {u | ∀ s, (∑ i ∈ s, u j i) ≤ (R j).cap s} := by
      ext u
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Base,subset_univ,forall_const]
    rw [e]
    exact (isClosed_eq (c univ j) continuous_const).inter
      (closed_forall fun s => isClosed_le (c s j) continuous_const)
  · intro u hu
    exact ⟨fun j i => ((hu j).bounds (mem_univ i)).1,
      fun j i => ((hu j).bounds (mem_univ i)).2.trans ((R j).one _)⟩

omit [DecidableEq D] [Fintype D] in
theorem mix_linear (q : Prob Y) (u v : Y → D → ℝ) (a b : ℝ) :
    mix q (a • u + b • v) = a • mix q u + b • mix q v := by
  funext i
  simp only [mix,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Prob.mean_add,Prob.mean_mul]

theorem decompose {q : Prob Y} {R : Y → Rank D} {v : D → ℝ} (h : Cover q R v)
    (endpoints : (∑ i, v i) = q.mean (fun j => (R j).cap univ)) :
    ∃ u : Y → D → ℝ, (∀ j, (R j).Base univ (u j)) ∧ mix q u = v := by
  let X := bases R
  let Z := Set.Icc (0 : D → ℝ) 1
  let F := fun (u : Y → D → ℝ) (c : D → ℝ) => cost v c - cost (mix q u) c
  obtain ⟨w,k,_⟩ := greedy h univ (fun _ => 0) (fun _ _ => le_rfl)
  have nx : X.Nonempty := ⟨w,k⟩
  have nz : Z.Nonempty := ⟨0,le_refl _,fun _ => zero_le_one⟩
  have l (c : D → ℝ) : Continuous (fun u => F u c) := by
    apply continuous_const.sub
    apply continuous_finsetSum
    intro i _
    exact (continuous_finsetSum _ fun j _ => continuous_const.mul
      ((continuous_apply i).comp (continuous_apply j))).mul continuous_const
  have r (u : Y → D → ℝ) : Continuous (F u) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).sub
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
  have a (c : D → ℝ) : ConvexOn ℝ X (fun u => F u c) := by
    refine ⟨bases_convex _,?_⟩
    intro s _ t _ d e _ _ g
    simp only [F,mix_linear,linear_left,smul_eq_mul]
    linarith only [congrArg (fun z => z*cost v c) g]
  have b (u : Y → D → ℝ) : ConcaveOn ℝ Z (F u) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro s _ t _ d e _ _ _
    simp only [F,linear_right,smul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨u,hu,c,hc,z⟩ := Sion.exists_isSaddlePointOn (f := F)
    nx (bases_convex _) (bases_compact _) (fun c _ => (l c).continuousOn.lowerSemicontinuousOn)
    (fun c _ => (a c).quasiconvexOn) (convex_Icc _ _) nz isCompact_Icc
    (fun u _ => (r u).continuousOn.upperSemicontinuousOn) (fun u _ => (b u).quasiconcaveOn)
  obtain ⟨t,ht,p⟩ := greedy h univ c (fun i _ => hc.1 i)
  have v_le (i : D) : v i ≤ mix q u i := by
    let f : D → ℝ := fun j => if i = j then 1 else 0
    have m : f ∈ Z := by
      constructor
      · intro j
        change 0 ≤ f j
        unfold f
        split <;> norm_num
      · intro j
        change f j ≤ 1
        unfold f
        split <;> norm_num
    have x := (z t ht f m).trans (sub_nonpos.mpr p)
    simpa [F,cost,f] using x
  have e : (∑ i, v i) = ∑ i, mix q u i := endpoints.trans (mix_sum hu).symm
  exact ⟨u,hu,funext fun i =>
    ((sum_eq_sum_iff_of_le (fun j _ => v_le j)).mp e i (mem_univ i)).symm⟩

end Rank
end
end Credit

namespace Credit
noncomputable section
open Finset Real

def UnitI (x : ℝ) := 0 ≤ x ∧ x ≤ 1
theorem unit_zero : UnitI 0 := ⟨le_rfl,zero_le_one⟩
theorem unit_one : UnitI 1 := ⟨zero_le_one,le_rfl⟩

def affine (γ x : ℝ) := (1-γ)/2+γ*x

theorem affine_mean {Y : Type} [Fintype Y] (q : Prob Y) (γ : ℝ) (x : Y → ℝ) :
    q.mean (fun j => affine γ (x j)) = affine γ (q.mean x) := by
  simp only [affine,Prob.mean_add,Prob.mean_mul,Prob.const]

structure Profile (γ : ℝ) where
  L : ℝ → ℝ → ℝ
  slope : ℝ → ℝ → ℝ
  zero : ∀ {x}, UnitI x → L x 0 = 0
  endpt : ∀ {x}, UnitI x → L x 1 = affine γ x
  bounds : ∀ {x p}, UnitI x → UnitI p → UnitI (slope x p)
  support : ∀ {x p r}, UnitI x → UnitI p → UnitI r →
    L x r - L x p ≤ slope x p*(r-p)

namespace Profile
variable {γ : ℝ} (H : Profile γ) {x a b c : ℝ}

theorem mono (hx : UnitI x) (ha : UnitI a) (hb : UnitI b) (e : a ≤ b) :
    H.L x a ≤ H.L x b := by
  linarith only [H.support hx hb ha,
    mul_nonpos_of_nonneg_of_nonpos (H.bounds hx hb).1 (sub_nonpos.mpr e)]

theorem range (hx : UnitI x) (ha : UnitI a) : 0 ≤ H.L x a ∧ H.L x a ≤ a := by
  have e := H.zero hx
  refine ⟨e.symm.trans_le (H.mono hx unit_zero ha ha.1),?_⟩
  linarith only [H.support hx unit_zero ha,e,
    mul_le_mul_of_nonneg_right (H.bounds hx unit_zero).2 ha.1]

include H in
theorem affine_unit (hx : UnitI x) : UnitI (affine γ x) := by
  rw [← H.endpt hx]
  exact H.range hx unit_one

theorem slope_anti (hx : UnitI x) (ha : UnitI a) (hb : UnitI b) (e : a ≤ b) :
    H.slope x b ≤ H.slope x a := by
  rcases e.eq_or_lt with rfl|e
  · exact le_rfl
  apply le_of_mul_le_mul_right _ (sub_pos.mpr e)
  linarith only [H.support hx hb ha,H.support hx ha hb]

theorem increment (hx : UnitI x) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (e : a ≤ b) (k : b+c ≤ 1) :
    H.L x (b+c) - H.L x b ≤ H.L x (a+c) - H.L x a := by
  have u : UnitI a := ⟨ha,by linarith⟩
  have v : UnitI b := ⟨ha.trans e,by linarith⟩
  have w : UnitI (a+c) := ⟨add_nonneg ha hc,by linarith⟩
  have z : UnitI (b+c) := ⟨add_nonneg v.1 hc,k⟩
  rcases le_total (a+c) b with g|g
  · linarith only [H.support hx v z,H.support hx w u,
      mul_le_mul_of_nonneg_right (H.slope_anti hx w v g) hc]
  · linarith only [H.support hx w z,H.support hx v u,
      mul_le_mul_of_nonneg_right (H.slope_anti hx v w g) (sub_nonneg.mpr e)]

end Profile

namespace Prob
variable {D : Type} [Fintype D]
def weight (p : Prob D) (s : Finset D) := ∑ i ∈ s, p.p i

theorem weight_mono (p : Prob D) {s t : Finset D} (h : s ⊆ t) : p.weight s ≤ p.weight t :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => p.nn _)

theorem weight_full (p : Prob D) : p.weight univ = 1 := p.sum
theorem weight_unit (p : Prob D) (s : Finset D) : UnitI (p.weight s) :=
  ⟨sum_nonneg (fun _ _ => p.nn _),(p.weight_mono (subset_univ _)).trans_eq p.weight_full⟩

theorem weight_step [DecidableEq D] (p : Prob D) {s : Finset D} {i : D} (h : i ∉ s) :
    p.weight (insert i s) = p.weight s+p.p i := by rw [weight,weight,sum_insert h,add_comm]

theorem part [DecidableEq D] (p : Prob D) (s : Finset D) (f : D → ℝ) :
    (∑ i ∈ s, p.p i*f i) = p.mean (fun i => if i ∈ s then f i else 0) := by
  simp only [mean,cost,mul_ite,mul_zero,← sum_filter]
  rw [show univ.filter (fun i => i ∈ s) = s by ext; simp]

theorem weight_id [DecidableEq D] (p : Prob D) (s : Finset D) :
    p.weight s = p.mean (fun i => if i ∈ s then 1 else 0) := by
  simpa only [weight,mul_one] using p.part s (fun _ => 1)

end Prob

namespace Profile
variable {γ : ℝ} (H : Profile γ) {x : ℝ} {D : Type} [Fintype D]

def rank [DecidableEq D] (hx : UnitI x) (p : Prob D) : Rank D where
  cap s := H.L x (p.weight s)
  zero := by rw [Prob.weight,sum_empty,H.zero hx]
  one s := (H.range hx (p.weight_unit s)).2.trans (p.weight_unit s).2
  mono h := H.mono hx (p.weight_unit _) (p.weight_unit _) (p.weight_mono h)
  dr := by
    intro s t i h hi
    rw [p.weight_step hi,p.weight_step (show i ∉ s from fun e => hi (h e))]
    exact H.increment hx (p.weight_unit _).1 (p.nn i) (p.weight_mono h)
      ((p.weight_step hi).symm.trans_le (p.weight_unit _).2)

def Admissible (x : ℝ) (p : Prob D) (a : D → ℝ) :=
  (∀ i, UnitI (a i)) ∧ p.mean a = affine γ x ∧
    ∀ s : Finset D, (∑ i ∈ s, p.p i*a i) ≤ H.L x (p.weight s)

theorem base_bound [DecidableEq D] {hx : UnitI x} {p : Prob D} {u : D → ℝ}
    (h : (H.rank hx p).Base univ u) (i : D) : 0 ≤ u i ∧ u i ≤ p.p i := by
  have k := h.bounds (mem_univ i)
  refine ⟨k.1,k.2.trans ?_⟩
  have e := H.range hx (p.weight_unit {i})
  exact e.2.trans_eq (sum_singleton _ _)

theorem admissible_of_base [DecidableEq D] {hx : UnitI x} {p : Prob D} {u a : D → ℝ}
    (h : (H.rank hx p).Base univ u) (b : ∀ i, UnitI (a i)) (k : ∀ i, p.p i*a i = u i) :
    H.Admissible x p a := by
  have id (s : Finset D) : (∑ i ∈ s, p.p i*a i) = ∑ i ∈ s, u i :=
    sum_congr rfl fun i _ => k i
  refine ⟨b,?_,fun s => (id s).trans_le (h.2 _ (subset_univ _))⟩
  have v : (H.rank hx p).cap univ = affine γ x := by
    change H.L x (p.weight univ) = _
    rw [p.weight_full,H.endpt hx]
  exact (id univ).trans (h.1.trans v)

end Profile
end
end Credit

namespace Credit
noncomputable section
open Finset Real

variable {Y Z : Type} [Fintype Y] [Fintype Z] {m : ℕ}

def augmented (m : ℕ) (q : Prob Y) (ρ : Prob Z) (j : Y) : Prob (Bag Y m × Z) :=
  (insertLaw m q j).pair (fun _ => ρ)

namespace Profile
variable {γ : ℝ} (H : Profile γ)

def Criterion (Y : Type) [Fintype Y] (m : ℕ) :=
  ∀ (q : Prob Y) (x : Y → ℝ), (∀ j, UnitI (x j)) →
    ∀ R : Bag Y m → ℝ, (∀ i, UnitI (R i)) →
      (bagLaw m q).mean (fun i => H.L (q.mean x) (R i)) ≤
      q.mean (fun j => H.L (x j) ((insertLaw m q j).mean R))

def target (m : ℕ) (q : Prob Y) (ρ : Prob Z) (a : Z → ℝ) (d : Bag Y m × Z) :=
  (bagLaw m q).p d.1 * (ρ.p d.2 * a d.2)

theorem split_assets (k : H.Criterion Y m) (q : Prob Y) {x : Y → ℝ} (hx : ∀ j, UnitI (x j))
    {ρ : Prob Z} {a : Z → ℝ} (ha : H.Admissible (q.mean x) ρ a)
    [DecidableEq (Bag Y m × Z)] :
    ∃ u : Y → Bag Y m × Z → ℝ,
      (∀ j, (H.rank (hx j) (augmented m q ρ j)).Base univ (u j)) ∧
      Rank.mix q u = target m q ρ a := by
  classical
  apply Rank.decompose
  · intro s
    let A := fun i => univ.filter (fun z => (i,z) ∈ s)
    let R := fun i => ρ.weight (A i)
    have e (j : Y) : (augmented m q ρ j).weight s = (insertLaw m q j).mean R := by
      rw [Prob.weight_id,augmented,Prob.mean_pair]
      apply Prob.congr
      intro i
      rw [show R i = _ from ρ.weight_id (A i)]
      simp only [A,mem_filter,mem_univ,true_and]
    apply le_trans _ ((k q x hx R (fun i => ρ.weight_unit (A i))).trans_eq _)
    · have v : (∑ d ∈ s, target m q ρ a d) =
          (bagLaw m q).mean (fun i => ∑ z ∈ A i, ρ.p z*a z) := by
        let f := fun d : Bag Y m × Z => a d.2
        have t := ((bagLaw m q).pair (fun _ => ρ)).part s f
        rw [Prob.mean_pair] at t
        simp only [A,Prob.part ρ,mem_filter,mem_univ,true_and]
        simpa only [f,target,Prob.pair,mul_assoc] using t
      rw [v]
      exact (bagLaw m q).mono fun i => ha.2.2 (A i)
    · exact q.congr fun j => congrArg (H.L (x j)) (e j).symm
  · have endpt (j : Y) :
        (H.rank (hx j) (augmented m q ρ j)).cap univ = affine γ (x j) := by
      change H.L (x j) ((augmented m q ρ j).weight univ) = _
      rw [Prob.weight_full,H.endpt (hx j)]
    have g : (∑ d, target m q ρ a d) = ρ.mean a := by
      rw [Fintype.sum_prod_type]
      simp only [target,← mul_sum,← sum_mul,Prob.sum,one_mul]
      rfl
    rw [g,ha.2.1]
    exact (affine_mean q γ x).symm.trans (q.congr fun j => (endpt j).symm)

theorem step (k : H.Criterion Y m) (q : Prob Y) (hq : ∀ j, 0 < q.p j)
    {x : Y → ℝ} (hx : ∀ j, UnitI (x j)) {ρ : Prob Z} {a : Z → ℝ}
    (ha : H.Admissible (q.mean x) ρ a) :
    ∃ g : Y → Bag Y m × Z → ℝ,
      (∀ j, H.Admissible (x j) (augmented m q ρ j) (g j)) ∧
      (∀ i z, (select i).mean (fun j => g j (i,z)) = a z) := by
  classical
  obtain ⟨u,b,e⟩ := H.split_assets k q hx ha
  let g := fun (j : Y) (d : Bag Y m × Z) =>
    if ρ.p d.2 = 0 then a d.2 else u j d/(augmented m q ρ j).p d
  have bounds (j : Y) (d : Bag Y m × Z) : UnitI (g j d) := by
    unfold g
    split
    · exact ha.1 _
    have y := H.base_bound (b j) d
    exact ⟨div_nonneg y.1 (Prob.nn _ _),div_le_one_of_le₀ y.2 (Prob.nn _ _)⟩
  have id (j : Y) (d : Bag Y m × Z) : (augmented m q ρ j).p d*g j d = u j d := by
    rcases ((augmented m q ρ j).nn d).eq_or_lt with h|h
    · have z := H.base_bound (b j) d
      rw [← h,zero_mul]
      exact z.1.antisymm (z.2.trans_eq h.symm)
    · have p : 0 < ρ.p d.2 := pos_of_mul_pos_right h ((insertLaw m q j).nn d.1)
      rw [show g j d = _ from ite_eq_right p.ne',mul_div_cancel₀ _ h.ne']
  refine ⟨g,fun j => H.admissible_of_base (b j) (bounds j) (id j),?_⟩
  intro i z
  rcases (ρ.nn z).eq_or_lt with f|f
  · simp only [g,f.symm,ite_true,Prob.const]
  have r := mul_pos (bag_positive q hq i) f
  apply mul_left_cancel₀ r.ne'
  have t : (bagLaw m q).p i * ρ.p z * (select i).mean (fun j => g j (i,z)) =
      Rank.mix q u (i,z) := by
    rw [Prob.mean,cost,mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only
    rw [← id j (i,z)]
    change _ = q.p j * ((insertLaw m q j).p i * ρ.p z * g j (i,z))
    rw [← mul_assoc (q.p j),← mul_assoc (q.p j),bag_identity]
    ring
  rw [t,e,target]
  ring

end Profile
end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n m : ℕ}

def Kernel.Full : {n : ℕ} → Kernel Y n → Prop
  | 0,_ => True
  | _+1,Q => (∀ j, 0 < Q.row.p j) ∧ ∀ j, (Q.next j).Full

def given (m : ℕ) : {n : ℕ} → Kernel Y n → Path Y n → (Logs Y m n → ℝ) → ℝ
  | 0,_,_,f => f ()
  | _+1,Q,w,f => (insertLaw m Q.row (Prod.fst w)).mean (fun i =>
      given m (Q.next (Prod.fst w)) (Prod.snd w) (cell f i (Prod.fst w)))

theorem given_step (Q : Kernel Y (n+1)) (j : Y) (w : Path Y n)
    (f : Logs Y m (n+1) → ℝ) :
    given m Q (j,w) f = (insertLaw m Q.row j).mean
      (fun i => given m (Q.next j) w (cell f i j)) := rfl

theorem commute {D : Type} [Fintype D] (p : Prob D) (q : Prob Y) (g : D → Y → ℝ) :
    p.mean (fun i => q.mean (g i)) = q.mean (fun j => p.mean (fun i => g i j)) := by
  simp only [Prob.mean,cost,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_left_comm _ _ _))

theorem observed_given (P Q : Kernel Y n) (f : Logs Y m n → ℝ) :
    (observe m P Q).mean f = P.law.mean (fun w => given m Q w f) := by
  induction n with
  | zero =>
    rw [Prob.mean,cost,sum_end,Prob.mean,cost,sum_path_end]
    rfl
  | succ n ih =>
    rw [observe_step,step_mean,Kernel.mean_step]
    apply P.row.congr
    intro j
    simp only [given_step,ih]
    exact commute _ _ _

namespace Book
variable {B : Type}

def Balanced (r : B → Prob Y) : {n : ℕ} → Book B Y n → Prop
  | 0,_ => True
  | _+1,s => ∀ i, ((r i).mean (fun j => (s.next i j).start) = s.start) ∧
      ∀ j, (s.next i j).Balanced r

end Book

variable {B : Type} [Fintype B] [Nonempty B]

def Priced (r : B → Prob Y) : {n : ℕ} → (Trace B Y n → ℝ) → Prop
  | 0,_ => True
  | _+1,f => ∀ i, ((r i).mean (fun j => price r (cell f i j)) = price r f) ∧
      ∀ j, Priced r (cell f i j)

theorem Book.Balanced.priced {r : B → Prob Y} {s : Book B Y n} (h : s.Balanced r) :
    price r s.out = s.start ∧ Priced r s.out := by
  induction n with
  | zero => exact ⟨rfl,trivial⟩
  | succ n ih =>
    have k (i : B) (j : Y) := ih ((h i).2 j)
    have e (i : B) : (r i).mean (fun j => price r (cell s.out i j)) = s.start := by
      simp only [Book.out_cell,fun i j => (k i j).1]
      exact (h i).1
    obtain ⟨i,g⟩ := price_attained r s.out
    have a := g.trans (e i)
    exact ⟨a,fun b => ⟨(e b).trans a.symm,fun j => (k b j).2⟩⟩

theorem Priced.balanced {r : B → Prob Y} {f : Trace B Y n → ℝ} (h : Priced r f) :
    (replicate r f).Balanced r := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro i
    refine ⟨?_,fun j => ih ((h i).2 j)⟩
    change (r i).mean (fun j => (replicate r (cell f i j)).start) = (replicate r f).start
    simp only [replicate_start]
    exact (h i).1

theorem priced_closed (r : B → Prob Y) (n : ℕ) :
    IsClosed {f : Trace B Y n → ℝ | Priced r f} := by
  induction n with
  | zero => exact isClosed_univ
  | succ n ih =>
    have c (i : B) (j : Y) : Continuous (fun f : Trace B Y (n+1) → ℝ => cell f i j) :=
      continuous_pi (fun t => continuous_apply (i,j,t))
    have d (i : B) : Continuous (fun f : Trace B Y (n+1) → ℝ =>
        (r i).mean (fun j => price r (cell f i j))) :=
      continuous_finsetSum _ (fun j _ => continuous_const.mul
        ((continuous_price r n).comp (c i j)))
    unfold Priced
    apply closed_forall
    intro i
    exact (isClosed_eq (d i) (continuous_price r _)).inter
      (closed_forall fun j => ih.preimage (c i j))

end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {Y Z : Type} [Fintype Y] [Fintype Z] {n m : ℕ} {γ : ℝ}

def Realizes (m : ℕ) (Q : Kernel Y n) (f : Path Y n → ℝ) (γ : ℝ)
    (s : Book (Bag Y m) Y n) :=
  s.Fair select ∧ s.Limited ∧ s.Balanced select ∧
  s.start = affine γ (Q.law.mean f) ∧
  ∀ w, given m Q w s.out = affine γ (f w)

theorem Realizes.mean {Q : Kernel Y n} {f : Path Y n → ℝ}
    {s : Book (Bag Y m) Y n} (h : Realizes m Q f γ s) (P : Kernel Y n) :
    (observe m P Q).mean s.out = affine γ (P.law.mean f) := by
  rw [observed_given,← affine_mean]
  exact P.law.congr h.2.2.2.2

theorem Realizes.gain {Q : Kernel Y n} {f : Path Y n → ℝ}
    {s : Book (Bag Y m) Y n} (h : Realizes m Q f γ s) (P : Kernel Y n) :
    s.gain (observe m P Q) = γ*(P.law.mean f-Q.law.mean f) := by
  rw [Book.gain,h.mean,h.2.2.2.1,affine,affine]
  ring

namespace Profile
variable (H : Profile γ)

theorem recover_aux (k : H.Criterion Y m) (Q : Kernel Y n) (hq : Q.Full)
    {f : Path Y n → ℝ} (hf : ∀ w, UnitI (f w)) {ρ : Prob Z} {a : Z → ℝ}
    (ha : H.Admissible (Q.law.mean f) ρ a) :
    ∃ s : Z → Book (Bag Y m) Y n,
      (∀ z, (s z).Fair select ∧ (s z).Limited ∧ (s z).Balanced select ∧ (s z).start = a z) ∧
      ∀ w, ρ.mean (fun z => given m Q w (s z).out) = affine γ (f w) := by
  induction n generalizing Z with
  | zero =>
    refine ⟨fun z => a z,fun z => ⟨(ha.1 z).1,(ha.1 z).2,trivial,rfl⟩,?_⟩
    intro w
    cases w
    have y : Q.law.mean f = f () := by
      rw [Prob.mean,cost,sum_path_end]
      exact one_mul _
    exact ha.2.1.trans (congrArg (affine γ) y)
  | succ n ih =>
    let F : Y → Path Y n → ℝ := fun j w => f (j,w)
    let x : Y → ℝ := fun j => (Q.next j).law.mean (F j)
    have hx (j : Y) : UnitI (x j) := (Q.next j).law.mean_bound fun w => hf (j,w)
    have h : H.Admissible (Q.row.mean x) ρ a := by
      rw [Kernel.mean_step] at ha
      exact ha
    obtain ⟨g,b,e⟩ := H.step k Q.row hq.1 hx h
    have go (j : Y) := ih (Q.next j) (hq.2 j) (f := F j) (fun w => hf (j,w)) (b j)
    choose t valid pay using go
    let s : Z → Book (Bag Y m) Y (n+1) := fun z => (a z,fun i j => t j (i,z))
    have price (i : Bag Y m) (z : Z) :
        (select i).mean (fun j => (t j (i,z)).start) = a z := by
      simp only [fun j d => (valid j d).2.2.2]
      exact e i z
    refine ⟨s,fun z => ⟨⟨(ha.1 z).1,fun i => ⟨(price i z).le,fun j =>
      (valid j (i,z)).1⟩⟩,⟨(ha.1 z).2,fun i j => (valid j (i,z)).2.1⟩,
      fun i => ⟨price i z,fun j => (valid j (i,z)).2.2.1⟩,rfl⟩,?_⟩
    intro w
    obtain ⟨j,u⟩ := (show Y × Path Y n from w)
    have y := pay j u
    rw [augmented,Prob.mean_pair] at y
    apply Eq.trans _ y
    simp only [given_step]
    exact commute ρ (insertLaw m Q.row j)
      (fun z i => given m (Q.next j) u (t j (i,z)).out)

theorem single {x : ℝ} (hx : UnitI x) :
    H.Admissible x (Prob.point ()) (fun _ => affine γ x) := by
  refine ⟨fun _ => H.affine_unit hx,Prob.const _ _,?_⟩
  intro s
  by_cases e : () ∈ s
  · have w : s = univ := by ext j; cases j; simp [e]
    rw [w,Prob.weight_full,H.endpt hx]
    exact (Prob.const (Prob.point ()) _).le
  · have w : s = ∅ := by ext j; cases j; simp [e]
    rw [w,Prob.weight,sum_empty,sum_empty,H.zero hx]

theorem positive_recovery (k : H.Criterion Y m) (Q : Kernel Y n) (hq : Q.Full)
    {f : Path Y n → ℝ} (hf : ∀ w, UnitI (f w)) :
    ∃ s, Realizes m Q f γ s := by
  obtain ⟨s,h,t⟩ := H.recover_aux k Q hq hf (H.single (Q.law.mean_bound hf))
  exact ⟨s (),(h ()).1,(h ()).2.1,(h ()).2.2.1,(h ()).2.2.2,
    fun w => (Prob.mean_point () (fun z => given m Q w (s z).out)).symm.trans (t w)⟩

end Profile
end
end Credit

namespace Credit
noncomputable section
open Finset Real

variable {Y : Type} [Fintype Y] [Nonempty Y] {n m : ℕ}

namespace Prob

def α (t : ℝ) := min 1 (max t 0)

theorem α_cont : Continuous α := continuous_const.min (continuous_id.max continuous_const)
theorem α_le (t : ℝ) : α t ≤ 1 := min_le_left _ _
theorem α_nn (t : ℝ) : 0 ≤ α t := le_min zero_le_one (le_max_right _ _)

def pad (q : Prob Y) (t : ℝ) : Prob Y where
  p y := (1-α t)*q.p y + α t*(uniform Y).p y
  nn y := add_nonneg (mul_nonneg (sub_nonneg.mpr (α_le t)) (q.nn _))
    (mul_nonneg (α_nn t) (Prob.nn _ _))
  sum := by rw [sum_add_distrib,← mul_sum,← mul_sum,q.sum,Prob.sum]; ring

theorem pad_pos (q : Prob Y) {t : ℝ} (ht : 0 < t) (y : Y) : 0 < (q.pad t).p y := by
  have h : 0 < α t := lt_min zero_lt_one (lt_max_of_lt_left ht)
  have p : 0 < (Prob.uniform Y).p y := by unfold Prob.uniform; positivity
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (α_le t)) (q.nn _)) (mul_pos h p)

theorem pad_zero (q : Prob Y) : q.pad 0 = q := by
  ext i
  simp [pad,α]

theorem pad_cont (q : Prob Y) (y : Y) : Continuous (fun t => (q.pad t).p y) :=
  ((continuous_const.sub α_cont).mul continuous_const).add (α_cont.mul continuous_const)

end Prob

namespace Kernel

def pad : {n : ℕ} → Kernel Y n → ℝ → Kernel Y n
  | 0,Q,_ => Q
  | _+1,Q,t => (Q.row.pad t,fun j => (Q.next j).pad t)

theorem pad_row (Q : Kernel Y (n+1)) (t : ℝ) : (Q.pad t).row = Q.row.pad t := rfl
theorem pad_next (Q : Kernel Y (n+1)) (t : ℝ) (j : Y) :
    (Q.pad t).next j = (Q.next j).pad t := rfl

theorem pad_pos (Q : Kernel Y n) {t : ℝ} (h : 0 < t) : (Q.pad t).Full := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨Q.row.pad_pos h,fun j => ih _⟩

theorem pad_zero (Q : Kernel Y n) : Q.pad 0 = Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pad,Prob.pad_zero]
    simp only [ih]
    rfl

theorem pad_mean (Q : Kernel Y n) (f : Path Y n → ℝ) :
    Continuous (fun t => (Q.pad t).law.mean f) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [mean_step,pad_row,pad_next]
    exact continuous_finsetSum _ (fun j _ =>
      (Q.row.pad_cont j).mul (ih (Q.next j) (fun w => f (j,w))))

theorem pad_given {X : Type} [TopologicalSpace X] {t : X → ℝ} (ht : Continuous t)
    (Q : Kernel Y n) (w : Path Y n) {F : X → Logs Y m n → ℝ}
    (h : ∀ z, Continuous fun x => F x z) :
    Continuous (fun x => given m (Q.pad (t x)) w (F x)) := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    obtain ⟨j,u⟩ := (show Y × Path Y n from w)
    simp only [given_step,pad_row,pad_next]
    apply continuous_finsetSum
    intro i _
    exact ((continuous_insert Q.row.pad_cont j i).comp ht).mul
      (ih (Q.next j) u (F := fun x => cell (F x) i j) (fun z => h (i,j,z)))

end Kernel
end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] [Nonempty Y] {n m : ℕ} {γ : ℝ}

private def witnesses (Q : Kernel Y n) (f : Path Y n → ℝ) (m : ℕ) (γ : ℝ) :=
  (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0 : Logs Y m n → ℝ) 1) ∩
  {z | Priced select z.2 ∧ price select z.2 = affine γ ((Q.pad z.1).law.mean f) ∧
    ∀ w, given m (Q.pad z.1) w z.2 = affine γ (f w)}

private theorem compact_witnesses (Q : Kernel Y n) (f : Path Y n → ℝ) (m : ℕ) (γ : ℝ) :
    IsCompact (witnesses Q f m γ) := by
  have a : Continuous (fun z : ℝ × (Logs Y m n → ℝ) =>
      affine γ ((Q.pad z.1).law.mean f)) :=
    continuous_const.add (continuous_const.mul ((Q.pad_mean f).comp continuous_fst))
  have b (w : Path Y n) : Continuous (fun z : ℝ × (Logs Y m n → ℝ) =>
      given m (Q.pad z.1) w z.2) :=
    Kernel.pad_given continuous_fst Q w (fun x => (continuous_apply x).comp continuous_snd)
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  exact ((priced_closed select n).preimage continuous_snd).inter
    ((isClosed_eq ((continuous_price select n).comp continuous_snd) a).inter
      (closed_forall fun w => isClosed_eq (b w) continuous_const))

theorem recover_closed (m : ℕ) (Q : Kernel Y n) (f : Path Y n → ℝ) (γ : ℝ)
    (h : ∀ A : Kernel Y n, A.Full → ∃ s, Realizes m A f γ s) :
    ∃ s, Realizes m Q f γ s := by
  have p : Set.Ioc (0:ℝ) 1 ⊆ Prod.fst '' witnesses Q f m γ := by
    intro t e
    obtain ⟨s,v,l,b,a,k⟩ := h (Q.pad t) (Q.pad_pos e.1)
    exact ⟨(t,s.out),⟨⟨⟨e.1.le,e.2⟩,Book.out_unit v l⟩,b.priced.2,
      b.priced.1.trans a,k⟩,rfl⟩
  have closed := ((compact_witnesses Q f m γ).image continuous_fst).isClosed
  have k : (0:ℝ) ∈ closure (Set.Ioc (0:ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact unit_zero
  obtain ⟨⟨t,F⟩,⟨⟨_,l⟩,b,a,u⟩,e⟩ := closure_minimal p closed k
  change t = 0 at e
  subst t
  simp only [Kernel.pad_zero] at a u
  obtain ⟨v,g⟩ := replicate_valid select l
  refine ⟨_,v,g,b.balanced,?_,?_⟩
  · rw [replicate_start]
    exact a
  · rw [replicate_out]
    exact u

namespace Profile
variable (H : Profile γ)

theorem recovery (k : H.Criterion Y m) (Q : Kernel Y n) {f : Path Y n → ℝ}
    (hf : ∀ w, UnitI (f w)) : ∃ s, Realizes m Q f γ s :=
  recover_closed m Q f γ fun A g => H.positive_recovery k A g hf

theorem advantage (k : H.Criterion Y m) (P Q : Kernel Y n) :
    ∃ s : Book (Bag Y m) Y n, s.Fair select ∧ s.Limited ∧ s.Balanced select ∧
      s.gain (observe m P Q) = γ*P.law.tv Q.law := by
  obtain ⟨f,b,e,_⟩ := P.law.best_test Q.law
  obtain ⟨s,h⟩ := H.recovery k Q (f := f) (fun w => ⟨b.1 w,b.2 w⟩)
  exact ⟨_,h.1,h.2.1,h.2.2.1,by rw [h.gain,e]⟩

theorem relative (k : H.Criterion Y m) (P Q : Kernel Y n) {c : ℝ}
    (h : Certified select (observe m P Q) c) : γ*P.law.tv Q.law ≤ c := by
  obtain ⟨s,a,b,_,e⟩ := H.advantage k P Q
  exact e.symm.trans_le (h.lower a b)

theorem power (k : H.Criterion Y m) (P Q : Kernel Y n) {f : Path Y n → ℝ}
    (hf : ∀ w, UnitI (f w)) :
    affine γ (P.law.mean f) ≤ continuation m P Q (affine γ (Q.law.mean f)) := by
  obtain ⟨s,h⟩ := H.recovery k Q hf
  have v := book_value (observe m P Q) h.1 h.2.1
  rw [h.mean,h.2.2.2.1] at v
  exact v

theorem third (k : H.Criterion Y m) (P T Q : Kernel Y n) :
    ∃ s : Book (Bag Y m) Y n, s.Fair select ∧ s.Limited ∧ s.Balanced select ∧
      (observe m P Q).mean s.out - (observe m T Q).mean s.out = γ*P.law.tv T.law := by
  obtain ⟨f,b,e,_⟩ := P.law.best_test T.law
  obtain ⟨s,h⟩ := H.recovery k Q (f := f) (fun w => ⟨b.1 w,b.2 w⟩)
  refine ⟨_,h.1,h.2.1,h.2.2.1,?_⟩
  rw [h.mean,h.mean,← e,affine,affine]
  ring

end Profile
end
end Credit

namespace Credit.One
noncomputable section
open Real

def L (x p : ℝ) :=
  p-p^2/2+(3*p^2-2*p^3)*(x-1/2)/36+p^2*(1-p)^2*(x-1/2)^2/12

def slope (x p : ℝ) :=
  1-p+p*(1-p)/6*((x-1/2)+(1-2*p)*(x-1/2)^2)

def coeff (u p r : ℝ) :=
  1/2-u*(3-4*p-2*r)/36-u^2*(1-4*p-2*r+3*p^2+2*p*r+r^2)/12

def drift (v p : ℝ) :=
  (3*p^2-2*p^3)/36+p^2*(1-p)^2*(v-1/2)/6

theorem taylor (x p r : ℝ) :
    L x p+slope x p*(r-p)-L x r = (r-p)^2*coeff (x-1/2) p r := by
  unfold L slope coeff
  ring

private theorem unit_sq {x : ℝ} (hx : UnitI x) : x^2 ≤ x := by
  nlinarith only [hx.1,hx.2]

private theorem centered {x : ℝ} (hx : UnitI x) : (x-1/2)^2 ≤ 1/4 := by
  linarith only [unit_sq hx]

private theorem coeff_lower {u p r : ℝ} (hu : u^2 ≤ 1/4) (hp : UnitI p) (hr : UnitI r) :
    7/16 ≤ coeff u p r := by
  have a : u*(3-4*p-2*r) ≤ 3/2 := by
    have h : (3-4*p-2*r)^2 ≤ 9 := by nlinarith only [hp.1,hp.2,hr.1,hr.2]
    linarith only [h,hu,sq_nonneg (6*u-(3-4*p-2*r))]
  have b : 1-4*p-2*r+3*p^2+2*p*r+r^2 ≤ 1 := by
    linarith only [unit_sq hp,unit_sq hr,sq_nonneg (p-r)]
  unfold coeff
  linarith only [hu,a,mul_le_mul_of_nonneg_left b (sq_nonneg u)]

private theorem coeff_upper {u : ℝ} (p r : ℝ) (hu : u^2 ≤ 1/4) :
    coeff u p r ≤ 21/40 := by
  unfold coeff
  linarith only [hu,sq_nonneg (u*(3-4*p-2*r)+1),sq_nonneg (u*(p-r))]

theorem concave {x p r : ℝ} (hx : UnitI x) (hp : UnitI p) (hr : UnitI r) :
    L x r ≤ L x p+slope x p*(r-p)-7/16*(r-p)^2 := by
  linarith only [taylor x p r,
    mul_le_mul_of_nonneg_left (coeff_lower (centered hx) hp hr) (sq_nonneg (r-p))]

theorem slope_unit {x p : ℝ} (hx : UnitI x) (hp : UnitI p) : UnitI (slope x p) := by
  let u := x-1/2
  have a : u^2 ≤ 1/4 := centered hx
  have u1 : -1/2 ≤ u ∧ u ≤ 1/2 := by unfold u; constructor <;> linarith only [hx.1,hx.2]
  have h : -1 ≤ u+(1-2*p)*u^2 ∧ u+(1-2*p)*u^2 ≤ 1 := by
    constructor <;> linarith only [a,u1.1,u1.2,
      mul_le_mul_of_nonneg_right hp.2 (sq_nonneg u),mul_nonneg hp.1 (sq_nonneg u)]
  have b := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  change 0 ≤ 1-p+p*(1-p)/6*(u+(1-2*p)*u^2) ∧ 1-p+p*(1-p)/6*(u+(1-2*p)*u^2) ≤ 1
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h.1 b,mul_le_mul_of_nonneg_left h.2 b,
    hp.1,hp.2,sq_nonneg p,sq_nonneg (1-p)]

def shape : Profile (1/36) where
  L := L
  slope := slope
  zero := by intro x _; unfold L; ring
  endpt := by intro x _; unfold L affine; ring
  bounds := slope_unit
  support := by
    intro x p r hx hp hr
    linarith only [concave hx hp hr,sq_nonneg (r-p)]

private theorem cross {x v p : ℝ} (d : ℝ) (hx : UnitI x) (hv : UnitI v) (hp : UnitI p) :
    0 ≤ (p*(1-p)*(x-v))^2/12 + (slope x p-slope v p)*d + d^2/3 := by
  let c := 1+(x+v-1)*(1-2*p)
  have a : (x+v-1)^2 ≤ 1 := by nlinarith only [hx.1,hx.2,hv.1,hv.2]
  have b : (1-2*p)^2 ≤ 1 := by nlinarith only [hp.1,hp.2]
  have h : c^2 ≤ 4 := by
    unfold c
    nlinarith only [a,b,sq_nonneg (x+v-1-(1-2*p)),sq_nonneg (x+v-1+(1-2*p))]
  have e : slope x p-slope v p = p*(1-p)*(x-v)*c/6 := by unfold slope c; ring
  rw [e]
  linarith only [sq_nonneg (p*(1-p)*(x-v)+c*d),mul_le_mul_of_nonneg_right h (sq_nonneg d)]

theorem supporting_lower {x v p : ℝ} (r : ℝ) (hx : UnitI x) (hv : UnitI v) (hp : UnitI p) :
    L v p + drift v p*(x-v)+slope v p*(r-p)-7/8*(r-p)^2 ≤ L x r := by
  have e : L x p = L v p+drift v p*(x-v)+(p*(1-p)*(x-v))^2/12 := by unfold L drift; ring
  linarith only [taylor x p r,e,cross (r-p) hx hv hp,sq_nonneg (r-p),
    mul_le_mul_of_nonneg_left (coeff_upper p r (centered hx)) (sq_nonneg (r-p))]

end
end Credit.One

namespace Credit
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {m n : ℕ}

def projected (q : Prob Y) (R : Bag Y m → ℝ) (j : Y) := (insertLaw m q j).mean R

theorem project_mean (q : Prob Y) (R : Bag Y m → ℝ) :
    q.mean (projected q R) = (bagLaw m q).mean R := by
  have h := exchange q (fun i _ => R i)
  simp only [Prob.const] at h
  exact h

theorem project_variance (q : Prob Y) (R : Bag Y m → ℝ) :
    size m * q.variance (projected q R) ≤ (bagLaw m q).variance R := by
  let p := (bagLaw m q).mean R
  let g := fun j => projected q R j - p
  have a : q.mean g = 0 := by
    unfold g
    rw [Prob.mean_sub,Prob.const,project_mean]
    exact sub_self _
  have e : q.mean (fun j => (g j)^2) =
      (bagLaw m q).mean (fun i => (R i-p) * bar g i) := by
    have h := exchange q (fun i j => (R i-p)*g j)
    simp only [Prob.mul_mean,Prob.mean_sub,Prob.const,Prob.mean_mul] at h
    apply Eq.trans _ h
    exact q.congr (fun j => sq (g j))
  have b := (bagLaw m q).mean_nn fun i => sq_nonneg (R i-p-size m*bar g i)
  rw [Prob.mean_diff_sq _ (fun i => R i-p) (fun i => size m*bar g i)] at b
  simp only [mul_pow,mul_left_comm (R _-p) (size m),Prob.mean_mul,bag_sq m q a,← e] at b
  have k : (size m)^2*(q.mean (fun j => (g j)^2)/size m) =
      size m*q.mean (fun j => (g j)^2) := by
    have l := size_pos m
    field_simp
  rw [k] at b
  rw [Prob.variance,project_mean]
  change size m*q.mean (fun j => (g j)^2) ≤ (bagLaw m q).mean (fun i => (R i-p)^2)
  linarith only [b]

namespace One

theorem criterion (Y : Type) [Fintype Y] (hm : 1 ≤ m) : shape.Criterion Y m := by
  intro q x hx R hR
  let p := (bagLaw m q).mean R
  let v := q.mean x
  have hp : UnitI p := (bagLaw m q).mean_bound hR
  have hv : UnitI v := q.mean_bound hx
  have u := (bagLaw m q).mono (fun i => concave hv hp (hR i))
  have l := q.mono fun j => supporting_lower (projected q R j) (hx j) hv hp
  have r0 : (bagLaw m q).mean (fun i => R i - p) = 0 := by
    rw [Prob.mean_sub,Prob.const]; exact sub_self _
  have x0 : q.mean (fun j => x j - v) = 0 := by
    rw [Prob.mean_sub,Prob.const]; exact sub_self _
  have t0 : q.mean (fun j => projected q R j-p) = 0 := by
    rw [Prob.mean_sub,Prob.const,project_mean]; exact sub_self _
  rw [Prob.mean_sub,Prob.mean_add,Prob.const,Prob.mean_mul,Prob.mean_mul,r0] at u
  rw [Prob.mean_sub,Prob.mean_add,Prob.mean_add,Prob.const,Prob.mean_mul,Prob.mean_mul,
    Prob.mean_mul,x0,t0] at l
  have big : 2 ≤ size m := by
    have e : (1:ℝ) ≤ m := by exact_mod_cast hm
    unfold size
    linarith
  have b := (mul_le_mul_of_nonneg_right big (q.var_nn (projected q R))).trans
    (project_variance q R)
  rw [Prob.variance,Prob.variance,project_mean] at b
  change 2*q.mean (fun j => (projected q R j-p)^2) ≤
      (bagLaw m q).mean (fun i => (R i-p)^2) at b
  apply u.trans
  apply le_trans _ l
  linarith only [b]

theorem recovery [Nonempty Y] (hm : 1 ≤ m) (Q : Kernel Y n) {f : Path Y n → ℝ}
    (hf : ∀ w, UnitI (f w)) : ∃ s, Realizes m Q f (1/36) s :=
  shape.recovery (criterion Y hm) Q hf

theorem power [Nonempty Y] (hm : 1 ≤ m) (P Q : Kernel Y n) {f : Path Y n → ℝ}
    (hf : ∀ w, UnitI (f w)) :
    affine (1/36) (P.law.mean f) ≤ continuation m P Q (affine (1/36) (Q.law.mean f)) :=
  shape.power (criterion Y hm) P Q hf

theorem third [Nonempty Y] (hm : 1 ≤ m) (P T Q : Kernel Y n) :
    ∃ s : Book (Bag Y m) Y n, s.Fair select ∧ s.Limited ∧ s.Balanced select ∧
      (observe m P Q).mean s.out - (observe m T Q).mean s.out = (1/36)*P.law.tv T.law :=
  shape.third (criterion Y hm) P T Q

theorem one_reply [Nonempty Y] (hm : 1 ≤ m) (P Q : Kernel Y n) {c : ℝ}
    (h : Certified select (observe m P Q) c) : P.law.tv Q.law/36 ≤ c := by
  linarith only [shape.relative (criterion Y hm) P Q h]

theorem joint [Nonempty Y] (hm : 1 ≤ m) (P Q : Kernel Y n) :
    ∃ c, Certified select (observe m P Q) c ∧ c ≤ P.law.tv Q.law ∧
      max (P.law.tv Q.law/36) (P.law.tv Q.law-48/√(size m)) ≤ c := by
  obtain ⟨c,k,_,b,l,_⟩ := certificate m P Q
  exact ⟨_,k,b,max_le (one_reply hm P Q k) (by linarith only [l])⟩

end One
end
end Credit

namespace Credit.Hinge
noncomputable section
open Real

def clip (d t : ℝ) := min d (max 0 t)
def hub (d t : ℝ) := ((max 0 t)^2 - (max 0 (t-d))^2)/2

theorem clip_low {d t : ℝ} (hd : 0 ≤ d) (h : t ≤ 0) : clip d t = 0 := by
  rw [clip,max_eq_left h,min_eq_right hd]

theorem clip_high {d t : ℝ} (hd : 0 ≤ d) (h : d ≤ t) : clip d t = d := by
  rw [clip,max_eq_right (hd.trans h),min_eq_left h]

theorem clip_range {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    0 ≤ clip d t ∧ clip d t ≤ d :=
  ⟨le_min hd (le_max_left _ _),min_le_left _ _⟩

theorem hub_eq {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    hub d t = t*clip d t - (clip d t)^2/2 := by
  rcases le_or_gt t 0 with e|e
  · rw [hub,clip_low hd e,max_eq_left e,max_eq_left (sub_nonpos.mpr (e.trans hd))]
    ring
  rcases le_total t d with g|g
  · rw [hub,clip,max_eq_right e.le,max_eq_left (sub_nonpos.mpr g),min_eq_right g]
    ring
  · rw [hub,clip_high hd g,max_eq_right e.le,max_eq_right (sub_nonneg.mpr g)]
    ring

theorem normal {d t r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r ∧ r ≤ d) :
    (t-clip d t)*(r-clip d t) ≤ 0 := by
  rcases le_or_gt t 0 with e|e
  · rw [clip_low hd e,sub_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg e hr.1
  rcases le_total t d with g|g
  · rw [clip,max_eq_right e.le,min_eq_right g,sub_self,zero_mul]
  · rw [clip_high hd g]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr g) (sub_nonpos.mpr hr.2)

theorem hub_bounds {d : ℝ} (hd : 0 ≤ d) (t r : ℝ) :
    0 ≤ hub d r - hub d t - clip d t*(r-t) ∧
    hub d r - hub d t - clip d t*(r-t) ≤ (r-t)^2/2 := by
  rw [hub_eq hd,hub_eq hd]
  constructor
  · linarith only [normal (t := r) hd (clip_range hd t),sq_nonneg (clip d r-clip d t)]
  · linarith only [normal (t := t) hd (clip_range hd r),
      sq_nonneg (r-t-(clip d r-clip d t))]

def c (a : ℝ) := 1/(a+1)
def d (a : ℝ) := a/(a+1)
def γ (a : ℝ) := (a-1)/(a+1)
def factor (a : ℝ) := a-1/a
def arg (a x s : ℝ) := s-c a*(1-x)
def L (a x s : ℝ) := s-a*s^2/2+factor a*hub (d a) (arg a x s)
def slope (a x s : ℝ) := 1-a*s+factor a*clip (d a) (arg a x s)
def drift (a x s : ℝ) := factor a*clip (d a) (arg a x s)*c a

variable {a x : ℝ}
theorem pos (ha : 1 ≤ a) : 0 < a := zero_lt_one.trans_le ha
theorem c_pos (ha : 1 ≤ a) : 0 < c a := div_pos zero_lt_one (by linarith)
theorem d_pos (ha : 1 ≤ a) : 0 < d a := div_pos (pos ha) (by linarith)
theorem d_eq (ha : 1 ≤ a) : d a = 1-c a := by
  have e := pos ha
  rw [d,c]
  field_simp
  ring
theorem factor_nn (ha : 1 ≤ a) : 0 ≤ factor a :=
  sub_nonneg.mpr ((div_le_one (pos ha)).mpr ha |>.trans ha)
theorem factor_d (ha : 1 ≤ a) : factor a*d a = a-1 := by
  have e := pos ha
  rw [factor,d]
  field_simp
  ring

theorem low (ha : 1 ≤ a) (hx : UnitI x) : clip (d a) (arg a x 0) = 0 :=
  clip_low (d_pos ha).le
    (sub_nonpos.mpr (mul_nonneg (c_pos ha).le (sub_nonneg.mpr hx.2)))

theorem high (ha : 1 ≤ a) (hx : UnitI x) : clip (d a) (arg a x 1) = d a := by
  apply clip_high (d_pos ha).le
  rw [arg,d_eq ha]
  linarith only [mul_nonneg (c_pos ha).le hx.1]

theorem start (ha : 1 ≤ a) (hx : UnitI x) : L a x 0 = 0 ∧ slope a x 0 = 1 := by
  rw [L,slope,hub_eq (d_pos ha).le,low ha hx]
  constructor <;> ring

theorem finish (ha : 1 ≤ a) (hx : UnitI x) :
    L a x 1 = affine (γ a) x ∧ slope a x 1 = 0 := by
  rw [L,slope,hub_eq (d_pos ha).le,high ha hx]
  constructor
  · have e := pos ha
    unfold affine γ arg c d factor
    field_simp
    ring
  · rw [factor_d ha]
    ring

theorem upper (ha : 1 ≤ a) (x p r : ℝ) :
    L a x r ≤ L a x p+slope a x p*(r-p)-(r-p)^2/(2*a) := by
  have h := mul_le_mul_of_nonneg_left
    (hub_bounds (d_pos ha).le (arg a x p) (arg a x r)).2 (factor_nn ha)
  rw [show arg a x r-arg a x p = r-p by unfold arg; ring] at h
  have e : 1/a*(r-p)^2/2 = (r-p)^2/(2*a) := by ring
  unfold L slope
  unfold factor at *
  linarith only [h,e]

theorem lower (ha : 1 ≤ a) (x v p r : ℝ) :
    L a v p + drift a v p*(x-v) + slope a v p*(r-p) - a*(r-p)^2/2 ≤ L a x r := by
  have h := mul_nonneg (factor_nn ha)
    (hub_bounds (d_pos ha).le (arg a v p) (arg a x r)).1
  rw [show arg a x r-arg a v p = (r-p)+c a*(x-v) by unfold arg; ring] at h
  unfold L drift slope
  linarith only [h]

theorem support (ha : 1 ≤ a) (x p r : ℝ) :
    L a x r - L a x p ≤ slope a x p*(r-p) := by
  have h := pos ha
  linarith only [upper ha x p r,div_nonneg (sq_nonneg (r-p)) (show 0 ≤ 2*a by positivity)]

theorem slope_anti (ha : 1 ≤ a) (x : ℝ) {p r : ℝ} (h : p ≤ r) :
    slope a x r ≤ slope a x p := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr e)
  linarith only [support ha x p r,support ha x r p]

def shape (ha : 1 ≤ a) : Profile (γ a) where
  L := L a
  slope := slope a
  zero h := (start ha h).1
  endpt h := (finish ha h).1
  bounds hx hp := ⟨(finish ha hx).2.symm.trans_le (slope_anti ha _ hp.2),
    (slope_anti ha _ hp.1).trans_eq (start ha hx).2⟩
  support := fun _ _ _ => support ha _ _ _

end
end Credit.Hinge

namespace Credit
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {m n : ℕ}

namespace Hinge

theorem criterion (Y : Type) [Fintype Y] {a : ℝ} (ha : 1 ≤ a) (k : a^2 ≤ size m) :
    (shape ha).Criterion Y m := by
  intro q x _ R _
  let p := (bagLaw m q).mean R
  let v := q.mean x
  have u := (bagLaw m q).mono (fun i => upper ha v p (R i))
  have l := q.mono fun j => lower ha (x j) v p (projected q R j)
  have r0 : (bagLaw m q).mean (fun i => R i-p) = 0 := by
    rw [Prob.mean_sub,Prob.const]
    exact sub_self _
  have x0 : q.mean (fun j => x j-v) = 0 := by
    rw [Prob.mean_sub,Prob.const]
    exact sub_self _
  have t0 : q.mean (fun j => projected q R j-p) = 0 := by
    rw [Prob.mean_sub,Prob.const,project_mean]
    exact sub_self _
  rw [Prob.mean_sub,Prob.mean_add,Prob.const,Prob.mean_mul,Prob.div_mean,r0] at u
  rw [Prob.mean_sub,Prob.mean_add,Prob.mean_add,Prob.const,Prob.mean_mul,Prob.mean_mul,
    Prob.div_mean,Prob.mean_mul,x0,t0] at l
  have b := (mul_le_mul_of_nonneg_right k (q.var_nn (projected q R))).trans
    (project_variance q R)
  rw [Prob.variance,Prob.variance,project_mean] at b
  change a^2*q.mean (fun j => (projected q R j-p)^2) ≤
      (bagLaw m q).mean (fun i => (R i-p)^2) at b
  apply u.trans
  apply le_trans _ l
  simp only [mul_zero,add_zero]
  apply sub_le_sub le_rfl
  rw [le_div_iff₀ (show 0 < 2*a by have := pos ha; positivity)]
  linarith only [b]

theorem sqrt_large (m : ℕ) : 1 ≤ √(size m) := by
  have e : 1 ≤ size m := by unfold size; simp
  simpa only [sqrt_one] using sqrt_le_sqrt e

theorem sharp_shape (Y : Type) [Fintype Y] (m : ℕ) :
    (shape (sqrt_large m)).Criterion Y m :=
  criterion Y _ (sq_sqrt (size_pos m).le).le

end Hinge

def fraction (m : ℕ) := (√(size m)-1)/(√(size m)+1)

theorem fraction_nonneg (m : ℕ) : 0 ≤ fraction m :=
  div_nonneg (sub_nonneg.mpr (Hinge.sqrt_large m)) (by positivity)

theorem fraction_id (m : ℕ) : fraction m = 1-2/(√(size m)+1) := by
  have h : 0 < √(size m)+1 := by positivity
  unfold fraction
  field_simp
  ring

theorem fraction_half (m : ℕ) : (1-fraction m)/2 = 1/(√(size m)+1) := by
  rw [fraction_id]
  ring

variable [Nonempty Y]

theorem recover (m : ℕ) (Q : Kernel Y n) {f : Path Y n → ℝ} (hf : ∀ w, UnitI (f w)) :
    ∃ s, Realizes m Q f (fraction m) s :=
  Profile.recovery _ (Hinge.sharp_shape Y m) Q hf

theorem relative_power (m : ℕ) (P Q : Kernel Y n) {f : Path Y n → ℝ} (hf : ∀ w, UnitI (f w)) :
    affine (fraction m) (P.law.mean f) ≤ continuation m P Q
      (affine (fraction m) (Q.law.mean f)) :=
  Profile.power _ (Hinge.sharp_shape Y m) P Q hf

theorem fixed_third (m : ℕ) (P T Q : Kernel Y n) :
    ∃ s : Book (Bag Y m) Y n, s.Fair select ∧ s.Limited ∧ s.Balanced select ∧
      (observe m P Q).mean s.out - (observe m T Q).mean s.out = fraction m*P.law.tv T.law :=
  Profile.third _ (Hinge.sharp_shape Y m) P T Q

theorem relative (P Q : Kernel Y n) {c : ℝ} (h : Certified select (observe m P Q) c) :
    (√(size m)-1)/(√(size m)+1) * P.law.tv Q.law ≤ c :=
  Profile.relative _ (Hinge.sharp_shape Y m) P Q h

theorem relative_gap (P Q : Kernel Y n) {c : ℝ} (h : Certified select (observe m P Q) c) :
    P.law.tv Q.law - c ≤ 2*P.law.tv Q.law/(√(size m)+1) := by
  have t : fraction m * P.law.tv Q.law ≤ c := relative P Q h
  rw [fraction_id] at t
  rw [show 2*P.law.tv Q.law/(√(size m)+1) = 2/(√(size m)+1)*P.law.tv Q.law by ring]
  linarith only [t]

theorem multiplicative (m : ℕ) (P Q : Kernel Y n) :
    ∃ c, Certified select (observe m P Q) c ∧
      ((√(size m)-1)/(√(size m)+1))*P.law.tv Q.law ≤ c ∧ c ≤ P.law.tv Q.law ∧
      P.law.tv Q.law-c ≤ 2*P.law.tv Q.law/(√(size m)+1) := by
  obtain ⟨c,k,_,e,_⟩ := certificate m P Q
  exact ⟨c,k,relative P Q k,e,relative_gap P Q k⟩

theorem relative_grid {G : ℕ} (hG : 0 < G) (m : ℕ) (P Q : Kernel Y n) :
    ∃ s : Grid.Plan Y m G n, ∃ h : s.Legal, Node G s.start ∧
      (∀ z u, Node G (s.cash z u)) ∧
      (∀ A D : Kernel Y n, Grid.score A D s h ≤ A.law.tv D.law) ∧
      (∀ (t : Grid.Plan Y m G n) (l : t.Legal), Node G t.start →
        Grid.score P Q t l ≤ Grid.score P Q s h) ∧
      P.law.tv Q.law - Grid.score P Q s h ≤
        2*P.law.tv Q.law/(√(size m)+1)+(n:ℝ)/G := by
  obtain ⟨s,h,a,b,v,g,c,k,_,e,_⟩ := Grid.execution hG m P Q
  exact ⟨s,h,a,b,v,g,by linarith only [relative_gap P Q k,e]⟩

end
end Credit

namespace Credit.Multi
noncomputable section
open Finset Real Filter Topology

variable {Y : Type} [Fintype Y] {n : ℕ}

def Sym (f : (Fin n → Y) → ℝ) :=
  ∀ x y, (∀ g : Y → ℝ, (∑ i, g (x i)) = ∑ i, g (y i)) → f x = f y

def bind (f : (Fin (n+1) → Y) → ℝ) (j : Y) :=
  fun x : Fin n → Y => f (Fin.cons j x)

omit [Fintype Y] in
theorem Sym.bind_sym {f : (Fin (n+1) → Y) → ℝ} (h : Sym f) (j : Y) : Sym (bind f j) := by
  intro x y e
  apply h
  intro g
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (n := n)]
  simp only [Fin.cons_zero,Fin.cons_succ,e g]

omit [Fintype Y] in
theorem Sym.swap {f : (Fin (n+1+1) → Y) → ℝ} (h : Sym f) (i j : Y) :
    bind (bind f i) j = bind (bind f j) i := by
  funext z
  apply h
  intro g
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

def raw (p : Y → ℝ) (f : (Fin n → Y) → ℝ) := ∑ x, (∏ i, p (x i)) * f x

theorem raw_step (p : Y → ℝ) (f : (Fin (n+1) → Y) → ℝ) :
    raw p f = ∑ i, p i * raw p (bind f i) := by
  rw [raw,← (Fin.consEquiv (fun _ : Fin (n+1) => Y)).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,raw,mul_sum,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    mul_assoc,bind]

theorem raw_end (p : Y → ℝ) (f : (Fin 0 → Y) → ℝ) : raw p f = f default := by
  simp [raw]

theorem raw_zero {f : (Fin n → Y) → ℝ}
    (h : ∀ q : Prob Y, (∀ i, 0 < q.p i) → (q.iid n).mean f = 0)
    (p : Y → ℝ) (hp : ∀ i, 0 < p i) (j : Y) : raw p f = 0 := by
  let a := ∑ i, p i
  have e : 0 < a := sum_pos' (fun i _ => (hp i).le) ⟨j,mem_univ _,hp j⟩
  let q : Prob Y := {
    p := fun i => p i/a
    nn := fun i => (div_pos (hp i) e).le
    sum := by simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ e.ne' }
  have k := h q (fun i => div_pos (hp i) e)
  have b : raw p f = a^n*(q.iid n).mean f := by
    rw [Prob.mean,cost,mul_sum]
    apply sum_congr rfl
    intro x _
    dsimp only [Prob.iid,q]
    rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero n e.ne')]
  rw [b,k,mul_zero]

variable [DecidableEq Y]

def bump (p : Y → ℝ) (j : Y) (t : ℝ) (i : Y) := p i + t*(if i=j then 1 else 0)

omit [Fintype Y] in
theorem bump_zero (p : Y → ℝ) (j : Y) : bump p j 0 = p := by
  funext i
  simp [bump]

omit [Fintype Y] in
theorem bump_deriv (p : Y → ℝ) (j i : Y) :
    HasDerivAt (fun t => bump p j t i) (if i=j then 1 else 0) 0 := by
  have a := ((hasDerivAt_id (0:ℝ)).mul_const (if i=j then (1:ℝ) else 0)).const_add (p i)
  simpa only [one_mul,id_eq,bump] using a

theorem derivative (p : Y → ℝ) (j : Y) {f : (Fin (n+1) → Y) → ℝ} (h : Sym f) :
    HasDerivAt (fun t => raw (bump p j t) f)
      (((n:ℝ)+1)*raw p (bind f j)) 0 := by
  induction n with
  | zero =>
    have g (i : Y) (_ : i ∈ univ) := (bump_deriv p j i).mul_const (bind f i default)
    have e := HasDerivAt.fun_sum g
    simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at e
    simp only [raw_step,raw_end,Nat.cast_zero,zero_add,one_mul]
    exact e
  | succ n ih =>
    have g (i : Y) (_ : i ∈ univ) := (bump_deriv p j i).mul (ih (h.bind_sym i))
    have e := HasDerivAt.fun_sum g
    simp only [Pi.mul_apply,bump_zero,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq',
      mem_univ,ite_true,fun i => h.swap i j] at e
    have eq : (∑ i, p i * (((n:ℝ)+1)*raw p (bind (bind f j) i))) =
        ((n:ℝ)+1)*raw p (bind f j) := by
      rw [raw_step p (bind f j),mul_sum]
      exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    rw [eq] at e
    simp only [raw_step (bump p j _) f,Nat.cast_succ]
    rw [add_mul _ 1,one_mul,add_comm _ (raw p (bind f j))]
    exact e

theorem complete [Nonempty Y] {f : (Fin n → Y) → ℝ} (h : Sym f)
    (z : ∀ q : Prob Y, (∀ i, 0 < q.p i) → (q.iid n).mean f = 0)
    (x : Fin n → Y) : f x = 0 := by
  induction n with
  | zero =>
    have k := raw_zero z (fun _ => 1) (fun _ => zero_lt_one) (Classical.arbitrary Y)
    rw [raw_end] at k
    exact (congrArg f (Subsingleton.elim x default)).trans k
  | succ n ih =>
    have w (j : Y) (q : Prob Y) (hq : ∀ i, 0 < q.p i) :
        (q.iid n).mean (bind f j) = 0 := by
      have g : (fun t => raw (bump q.p j t) f) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
        filter_upwards [lt_mem_nhds (neg_neg_of_pos (hq j))] with t ht
        apply raw_zero z _ _ j
        intro i
        by_cases e : i=j
        · subst i
          simp only [bump,ite_true,mul_one]
          linarith
        · simpa only [bump,e,ite_false,mul_zero,add_zero] using hq i
      have k := (derivative q.p j h).unique
        ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq g)
      exact (mul_eq_zero.mp k).resolve_left (by positivity)
    have e := ih (h.bind_sym (x 0)) (w (x 0)) (Fin.tail x)
    rw [bind,Fin.cons_self_tail] at e
    exact e

end
end Credit.Multi

namespace Credit
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {m n : ℕ}

theorem name_sym (f : Bag Y m → ℝ) :
    Multi.Sym (fun x => f (name x)) := by
  intro x y h
  have k : name x = name y := by
    apply Subtype.ext
    apply Prob.mean_ext
    intro g
    change (select (name x)).mean g = (select (name y)).mean g
    rw [select_name,select_name,h g]
  exact congrArg f k

theorem present_name (i : Bag Y m) {j : Y} (h : 0 < (select i).p j) :
    ∃ w : Fin m → Y, i = name (Fin.cons j w) := by
  classical
  obtain ⟨x,rfl⟩ := (show Function.Surjective (name (Y := Y) (m := m)) from
    Set.rangeFactorization_surjective) i
  have e : ∃ k, x k = j := by
    by_contra! a
    change 0 < ((Prob.uniform _).push x).p j at h
    simp only [Prob.push,a,ite_false,sum_const_zero,lt_self_iff_false] at h
  obtain ⟨k,b⟩ := e
  let z := fun u => x (Equiv.swap 0 k u)
  have v : z 0 = j := by simp [z,b]
  refine ⟨Fin.tail z,?_⟩
  rw [← v,Fin.cons_self_tail]
  exact (name_perm _ _).symm

theorem bag_complete [Nonempty Y] {f : Bag Y m → ℝ} {a : ℝ}
    (h : ∀ q : Prob Y, (∀ j, 0 < q.p j) → (bagLaw m q).mean f = a) (i : Bag Y m) :
    f i = a := by
  classical
  obtain ⟨x,rfl⟩ := (show Function.Surjective (name (Y := Y) (m := m)) from
    Set.rangeFactorization_surjective) i
  apply sub_eq_zero.mp
  apply Multi.complete (name_sym (fun i => f i-a)) _ x
  intro q k
  rw [← Prob.push_mean _ name (fun i => f i-a),Prob.mean_sub,Prob.const]
  exact sub_eq_zero.mpr (h q k)

theorem insert_complete [Nonempty Y] {j : Y} {f : Bag Y m → ℝ}
    (h : ∀ q : Prob Y, (∀ k, 0 < q.p k) → (insertLaw m q j).mean f = 0)
    (i : Bag Y m) (hi : 0 < (select i).p j) : f i = 0 := by
  classical
  obtain ⟨x,rfl⟩ := present_name i hi
  apply Multi.complete ((name_sym f).bind_sym j) _ x
  intro q k
  have y := h q k
  rw [insertLaw,Prob.push_mean] at y
  exact y

namespace Kernel
variable [Nonempty Y]

def constant (q : Prob Y) : (n : ℕ) → Kernel Y n
  | 0 => ()
  | t+1 => (q,fun _ => constant q t)

omit [Nonempty Y] in
theorem constant_full {q : Prob Y} (h : ∀ j, 0 < q.p j) (n : ℕ) :
    (constant q n).Full := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h,fun _ => ih⟩

def uniform (Y : Type) [Fintype Y] [Nonempty Y] (n : ℕ) := constant (Prob.uniform Y) n

theorem uniform_full (Y : Type) [Fintype Y] [Nonempty Y] (n : ℕ) :
    (uniform Y n).Full := constant_full (fun _ => by unfold Prob.uniform; positivity) n

end Kernel

namespace Book
variable {B : Type}

def flat (B Y : Type) (a : ℝ) : (n : ℕ) → Book B Y n
  | 0 => a
  | t+1 => (a,fun _ _ => flat B Y a t)

omit [Fintype Y] in
theorem flat_start (a : ℝ) (n : ℕ) : (flat B Y a n).start = a := by cases n <;> rfl

theorem flat_ok (r : B → Prob Y) {a : ℝ} (h : UnitI a) (n : ℕ) :
    (flat B Y a n).Fair r ∧ (flat B Y a n).Limited ∧ (flat B Y a n).Balanced r := by
  induction n with
  | zero => exact ⟨h.1,h.2,trivial⟩
  | succ n ih =>
    have e (i : B) : (r i).mean (fun _ => (flat B Y a n).start) = a := by
      rw [Prob.const,flat_start]
    exact ⟨⟨h.1,fun i => ⟨(e i).le,fun _ => ih.1⟩⟩,
      ⟨h.2,fun _ _ => ih.2.1⟩,fun i => ⟨e i,fun _ => ih.2.2⟩⟩

end Book
end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {n m : ℕ} {a : ℝ}

def Calibrated (f : Logs Y m n → ℝ) (a : ℝ) :=
  ∀ Q : Kernel Y n, Q.Full → (observe m Q Q).mean f = a

theorem null_step (q : Prob Y) (B : Y → Kernel Y n) (f : Logs Y m (n+1) → ℝ) :
    (observe (Y := Y) (n := n+1) m (q,B) (q,B)).mean f =
      q.mean (fun j => (insertLaw m q j).mean
        (fun i => (observe m (B j) (B j)).mean (cell f i j))) := by
  exact step_mean q q (fun j => observe m (B j) (B j)) f

theorem Prob.single_coord {q : Prob Y} {j : Y} {g h : Y → ℝ} (p : 0 < q.p j)
    (e : q.mean g = q.mean h) (k : ∀ u, u ≠ j → g u = h u) : g j = h j := by
  classical
  have d : (∑ u ∈ univ.erase j, q.p u*g u) = ∑ u ∈ univ.erase j, q.p u*h u := by
    apply sum_congr rfl
    intro i hi
    rw [k i (mem_erase.mp hi).1]
  unfold Prob.mean cost at e
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add univ (fun u => q.p u*h u)
    (mem_univ j),d] at e
  exact mul_left_cancel₀ p.ne' (add_left_cancel e)

namespace Calibrated
variable [Nonempty Y] {f : Logs Y m (n+1) → ℝ}

def residual (f : Logs Y m (n+1) → ℝ) (i : Bag Y m) (j : Y) : ℝ :=
  (observe m (Kernel.uniform Y n) (Kernel.uniform Y n)).mean (cell f i j)

theorem average (h : Calibrated f a) (i : Bag Y m) :
    (select i).mean (residual f i) = a := by
  apply bag_complete (f := fun i => (select i).mean (residual f i)) _ i
  intro q hq
  have e := h (q,fun _ => Kernel.uniform Y n) ⟨hq,fun _ => Kernel.uniform_full Y n⟩
  rw [null_step] at e
  exact (exchange q (residual f)).symm.trans e

theorem child (h : Calibrated f a) (i : Bag Y m) (j : Y) (p : 0 < (select i).p j) :
    Calibrated (cell f i j) (residual f i j) := by
  classical
  intro A hA
  let g := fun b => (observe m A A).mean (cell f b j) - residual f b j
  apply sub_eq_zero.mp
  apply insert_complete (f := g) _ i p
  intro q hq
  let B := fun y : Y => if y=j then A else Kernel.uniform Y n
  have hb (y : Y) : (B y).Full := by
    unfold B
    split
    · exact hA
    · exact Kernel.uniform_full _ _
  have e := (h (q,B) ⟨hq,hb⟩).trans
    (h (q,fun _ => Kernel.uniform Y n) ⟨hq,fun _ => Kernel.uniform_full _ _⟩).symm
  rw [null_step,null_step] at e
  have t := Prob.single_coord (hq j) e (fun y k => by simp only [B,k,ite_false])
  simp only [B,ite_true] at t
  unfold g residual
  rw [Prob.mean_sub,t,sub_self]

end Calibrated

def Represents (f : Logs Y m n → ℝ) (a : ℝ) (s : Book (Bag Y m) Y n) :=
  s.Fair select ∧ s.Limited ∧ s.Balanced select ∧ s.start = a ∧
    ∀ z, Supported select z → s.out z = f z

theorem forced [Nonempty Y] {f : Logs Y m n → ℝ} (u : f ∈ Set.Icc 0 1)
    (h : Calibrated f a) : ∃ s, Represents f a s := by
  induction n generalizing a with
  | zero =>
    have e := h (Kernel.uniform Y 0) (Kernel.uniform_full _ _)
    rw [Prob.mean,cost,sum_end] at e
    change 1*f () = a at e
    rw [one_mul] at e
    exact ⟨f (),u.1 (),u.2 (),trivial,e,by intro z _; cases z; rfl⟩
  | succ n ih =>
    have b (i : Bag Y m) (j : Y) : UnitI (Calibrated.residual f i j) :=
      Prob.mean_bound _ (fun z => ⟨u.1 (i,j,z),u.2 (i,j,z)⟩)
    have w : UnitI a := by
      rw [← h (Kernel.uniform Y (n+1)) (Kernel.uniform_full _ _)]
      exact Prob.mean_bound _ (fun z => ⟨u.1 z,u.2 z⟩)
    have c (i : Bag Y m) (j : Y) : ∃ t : Book (Bag Y m) Y n,
        t.Fair select ∧ t.Limited ∧ t.Balanced select ∧ t.start = Calibrated.residual f i j ∧
        ∀ z, Supported select (n := n+1) (i,j,z) → t.out z = cell f i j z := by
      by_cases q : 0 < (select i).p j
      · obtain ⟨t,v,l,p,e,g⟩ := ih (cell_unit u i j) (h.child i j q)
        exact ⟨t,v,l,p,e,fun z h => g z h.2⟩
      · obtain ⟨v,l,p⟩ := Book.flat_ok (select (Y := Y) (m := m)) (b i j) n
        exact ⟨_,v,l,p,Book.flat_start _ _,fun _ g => (q g.1).elim⟩
    choose t good lim bal start pay using c
    have d (i : Bag Y m) : (select i).mean (fun j => (t i j).start) = a := by
      simp only [start]
      exact h.average i
    refine ⟨(a,t),⟨w.1,fun i => ⟨(d i).le,good i⟩⟩,⟨w.2,lim⟩,
      fun i => ⟨d i,bal i⟩,rfl,?_⟩
    intro z
    obtain ⟨i,j,u⟩ := (show Bag Y m × Y × Logs Y m n from z)
    exact pay i j u

end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {Y B Ω : Type} [Fintype Y] [Fintype B] [Fintype Ω] {n m : ℕ}

theorem Prob.support_eq (p : Prob Ω) {f g : Ω → ℝ}
    (h : ∀ z, 0 < p.p z → f z = g z) : p.mean f = p.mean g :=
  (p.support_mono fun z hz => (h z hz).le).antisymm
    (p.support_mono fun z hz => (h z hz).ge)

theorem Prob.tv_self (P : Prob Ω) : P.tv P = 0 := by
  simp only [tv,min_self,P.sum,sub_self]

theorem Prob.tv_flip (P Q : Prob Ω) : Q.tv P = P.tv Q := by
  simp only [tv,min_comm (Q.p _) (P.p _)]

theorem Prob.abs_test (P Q : Prob Ω) {f : Ω → ℝ} (h : f ∈ Set.Icc 0 1) :
    |P.mean f-Q.mean f| ≤ P.tv Q := by
  apply abs_le.mpr
  have k := Q.test_le P h
  rw [P.tv_flip Q] at k
  exact ⟨by linarith,P.test_le Q h⟩

theorem Generated.support {r : B → Prob Y} {V : Prob (Trace B Y n)} (h : Generated r V)
    (z : Trace B Y n) : 0 < V.p z → Supported r z := by
  induction n with
  | zero => intro; trivial
  | succ n ih =>
    obtain ⟨p,W,g,e⟩ := h
    obtain ⟨i,j,t⟩ := (show B × Y × Trace B Y n from z)
    rw [e]
    intro k
    change 0 < p.p i * ((r i).p j * (W i j).p t) at k
    have b := pos_of_mul_pos_right k (p.nn i)
    exact ⟨pos_of_mul_pos_left b ((W i j).nn t),ih (g i j) t
      (pos_of_mul_pos_right b ((r i).nn j))⟩

theorem Book.Balanced.mean {r : B → Prob Y} {s : Book B Y n} (b : s.Balanced r)
    {V : Prob (Trace B Y n)} (h : Generated r V) : V.mean s.out = s.start := by
  induction n with
  | zero =>
    have e := V.sum
    rw [sum_end] at e
    rw [Prob.mean,cost,sum_end,e,one_mul]
    rfl
  | succ n ih =>
    obtain ⟨p,W,g,e⟩ := h
    rw [Prob.ext e,mean_splice]
    apply Eq.trans _ (p.const s.start)
    apply p.congr
    intro i
    apply Eq.trans _ (b i).1
    exact (r i).congr (fun j => ih ((b i).2 j) (g i j))

variable {f : Logs Y m n → ℝ} {a : ℝ} {s : Book (Bag Y m) Y n}

theorem Represents.actual (h : Represents f a s) (P Q : Kernel Y n) :
    (observe m P Q).mean s.out = (observe m P Q).mean f :=
  (observe m P Q).support_eq (fun z p => h.2.2.2.2 z (observed_support P Q z p))

theorem Represents.bag_law (h : Represents f a s) {V : Prob (Logs Y m n)}
    (g : Generated select V) : V.mean f = a := by
  have e : V.mean s.out = V.mean f :=
    V.support_eq fun z p => h.2.2.2.2 z (g.support z p)
  exact e.symm.trans ((h.2.2.1.mean g).trans h.2.2.2.1)

variable [Nonempty Y]

theorem Represents.calibrated (h : Represents f a s) : Calibrated f a :=
  fun Q _ => h.bag_law ((generated _ _).mpr (actual_null m Q))

theorem complete (u : f ∈ Set.Icc 0 1) : Calibrated f a ↔ ∃ s, Represents f a s :=
  ⟨forced u,fun ⟨_,h⟩ => h.calibrated⟩

theorem rectangular (u : f ∈ Set.Icc 0 1) :
    Calibrated f a ↔ ∀ V : Prob (Logs Y m n), Generated select V → V.mean f = a := by
  constructor
  · intro h V v
    obtain ⟨_,b⟩ := forced u h
    exact b.bag_law v
  · exact fun h Q _ => h _ ((generated _ _).mpr (actual_null m Q))

theorem two_sided (u : f ∈ Set.Icc 0 1) : Calibrated f a ↔
    ∀ P Q : Kernel Y n, |(observe m P Q).mean f - a| ≤ P.law.tv Q.law := by
  constructor
  · intro h P Q
    have k := (rectangular u).mp h _ ((generated _ _).mpr (actual_null m Q))
    rw [← k,← observe_tv m P Q Q]
    exact Prob.abs_test _ _ u
  · intro h Q _
    have e := h Q Q
    rw [Prob.tv_self,abs_nonpos_iff,sub_eq_zero] at e
    exact e

theorem calibrated_cap (P Q : Kernel Y n) (u : f ∈ Set.Icc 0 1) (h : Calibrated f a)
    {c : ℝ} (k : Certified select (observe m P Q) c) :
    (observe m P Q).mean f - a ≤ c := by
  obtain ⟨_,t⟩ := forced u h
  have e := k.lower t.1 t.2.1
  rw [Book.gain,t.actual,t.2.2.2.1] at e
  exact e

end
end Credit

namespace Credit
noncomputable section
open Finset Real
open scoped Classical

variable {Ω Γ D : Type} [Fintype Ω] [Fintype Γ] [Fintype D]

def fibre (g : Ω → Γ) (i : Γ) := univ.filter (fun x => g x = i)

def average (g : Ω → Γ) (f : Ω → ℝ) (i : Γ) :=
  (∑ x ∈ fibre g i, f x)/((fibre g i).card:ℝ)

omit [Fintype Γ] [Fintype D] in
theorem mem_fibre {g : Ω → Γ} {x : Ω} {i : Γ} : x ∈ fibre g i ↔ g x = i := by
  simp [fibre]

omit [Fintype Γ] [Fintype D] in
theorem average_unit {g : Ω → Γ} {f : Ω → ℝ} (h : ∀ x, UnitI (f x)) (i : Γ) :
    UnitI (average g f i) := by
  refine ⟨div_nonneg (sum_nonneg fun x _ => (h x).1) (by positivity),?_⟩
  apply div_le_one_of_le₀ _ (by positivity)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := fibre g i) (fun x _ => (h x).2)

omit [Fintype Γ] in
theorem average_inside (p : Prob D) (g : Ω → Γ) (f : Ω → D → ℝ) (i : Γ) :
    p.mean (fun z => average g (fun x => f x z) i) = average g (fun x => p.mean (f x)) i := by
  unfold average
  rw [Prob.div_mean,Prob.mean_fin]

omit [Fintype D] in
theorem average_law (p : Prob Ω) (g : Ω → Γ) (f : Ω → ℝ)
    (h : ∀ x y, g x = g y → p.p x = p.p y) :
    (p.push g).mean (average g f) = p.mean f := by
  have k (i : Γ) : (p.push g).p i = ∑ x ∈ fibre g i, p.p x := by
    simp only [Prob.push,fibre,sum_filter]
  have e (i : Γ) : (p.push g).p i * average g f i = ∑ x ∈ fibre g i, p.p x*f x := by
    rw [k,average]
    rcases (fibre g i).eq_empty_or_nonempty with a|a
    · simp [a]
    obtain ⟨y,hy⟩ := a
    have b (x : Ω) (hx : x ∈ fibre g i) : p.p x = p.p y :=
      h x y ((mem_fibre.mp hx).trans (mem_fibre.mp hy).symm)
    rw [sum_congr rfl b,sum_const,nsmul_eq_mul,
      sum_congr rfl (fun x hx => congrArg (fun u => u*f x) (b x hx)),← mul_sum]
    have c : 0 < ((fibre g i).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨y,hy⟩
    field_simp
  rw [Prob.mean,cost,sum_congr rfl (fun i _ => e i)]
  simp only [fibre,sum_filter]
  rw [sum_comm]
  simp [Prob.mean,cost]

variable {Y : Type} [Fintype Y] {m : ℕ}

def packBag (m : ℕ) (j : Y) (x : Fin m → Y) : Bag Y m := name (Fin.cons j x)

private theorem counts (j : Y) (x z : Fin m → Y) (e : packBag m j x = packBag m j z)
    (y : Y) :
    (univ.filter (fun i => x i = y)).card = (univ.filter (fun i => z i = y)).card := by
  let f := fun u => if u=y then (1:ℝ) else 0
  have a := congrArg (fun b => (select b).mean f) e
  unfold packBag at a
  rw [select_name,select_name,div_left_inj₀ (by positivity : (↑m:ℝ)+1 ≠ 0)] at a
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_right_inj] at a
  simp only [f,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one] at a
  exact_mod_cast a

private theorem histogram (x : Fin m → Y) (p : Y → ℝ) :
    ∏ i, p (x i) = ∏ y, p y ^ (univ.filter (fun i => x i = y)).card := by
  have e (y : Y) : p y ^ (univ.filter (fun i => x i = y)).card =
      ∏ i, if x i=y then p y else 1 := by rw [← prod_filter,prod_const]
  rw [prod_congr rfl (fun y _ => e y),prod_comm]
  simp

theorem insert_equal (q : Prob Y) (j : Y) (x z : Fin m → Y) (h : packBag m j x = packBag m j z) :
    (q.iid m).p x = (q.iid m).p z := by
  simp only [Prob.iid,histogram x,histogram z,counts j x z h]

end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {Y : Type} [Fintype Y] {m n : ℕ}

abbrev Raw (Y : Type) (m n : ℕ) := Trace (Fin m → Y) Y n

def ordered (m : ℕ) : {n : ℕ} → Kernel Y n → Kernel Y n → Prob (Raw Y m n)
  | 0,_,_ => Prob.point ()
  | n+1,P,Q => ((Q.row.iid m).pair (fun _ =>
      P.row.pair (fun j => ordered m (P.next j) (Q.next j))) :
      Prob ((Fin m → Y) × Y × Raw Y m n))

theorem ordered_step (P Q : Kernel Y (n+1)) (f : Raw Y m (n+1) → ℝ) :
    (ordered m P Q).mean f = P.row.mean (fun j => (Q.row.iid m).mean (fun x =>
      (ordered m (P.next j) (Q.next j)).mean (cell f x j))) := by
  have e := (Q.row.iid m).mean_pair (fun _ => P.row.pair
    (fun j => ordered m (P.next j) (Q.next j))) f
  simp only [Prob.mean_pair] at e
  exact e.trans (commute (Q.row.iid m) P.row (fun x j =>
    (ordered m (P.next j) (Q.next j)).mean (cell f x j)))

def symmetrize : {n : ℕ} → (Raw Y m n → ℝ) → Logs Y m n → ℝ
  | 0,f,_ => f ()
  | _+1,f,z => average (packBag m (Prod.fst (Prod.snd z)))
      (fun x => symmetrize (cell f x (Prod.fst (Prod.snd z))) (Prod.snd (Prod.snd z))) (Prod.fst z)

theorem sym_cell (f : Raw Y m (n+1) → ℝ) (i : Bag Y m) (j : Y) :
    cell (symmetrize f) i j = fun t => average (packBag m j)
      (fun x => symmetrize (cell f x j) t) i := rfl

theorem sym_unit {f : Raw Y m n → ℝ} (h : f ∈ Set.Icc 0 1) :
    symmetrize f ∈ Set.Icc 0 1 := by
  have u (z : Logs Y m n) : UnitI (symmetrize f z) := by
    induction n with
    | zero => exact ⟨h.1 (),h.2 ()⟩
    | succ n ih =>
      obtain ⟨i,j,t⟩ := (show Bag Y m × Y × Logs Y m n from z)
      exact average_unit (g := packBag m j) (fun x => ih (cell_unit h x j) t) i
  exact ⟨fun z => (u z).1,fun z => (u z).2⟩

theorem sym_power (P Q : Kernel Y n) (f : Raw Y m n → ℝ) :
    (observe m P Q).mean (symmetrize f) = (ordered m P Q).mean f := by
  induction n with
  | zero =>
    have e := (ordered m P Q).sum
    rw [sum_end] at e
    simp only [Prob.mean,cost,sum_end,e]
    rfl
  | succ n ih =>
    rw [observe_step,step_mean,ordered_step]
    apply P.row.congr
    intro j
    have k := average_law (Q.row.iid m) (packBag m j)
      (fun x => (ordered m (P.next j) (Q.next j)).mean (cell f x j)) (insert_equal Q.row j)
    apply Eq.trans _ k
    apply (insertLaw m Q.row j).congr
    intro i
    rw [sym_cell,average_inside]
    simp only [ih]

def forget : {n : ℕ} → Raw Y m n → Logs Y m n
  | 0,_ => ()
  | _+1,z => (packBag m (Prod.fst (Prod.snd z)) (Prod.fst z),Prod.fst (Prod.snd z),
      forget (Prod.snd (Prod.snd z)))

theorem forget_power (P Q : Kernel Y n) (f : Logs Y m n → ℝ) :
    (ordered m P Q).mean (fun z => f (forget z)) = (observe m P Q).mean f := by
  induction n with
  | zero =>
    have e := (ordered m P Q).sum
    rw [sum_end] at e
    simp only [Prob.mean,cost,sum_end,e]
    rfl
  | succ n ih =>
    rw [observe_step,step_mean,ordered_step]
    apply P.row.congr
    intro j
    rw [insertLaw,Prob.push_mean]
    apply (Q.row.iid m).congr
    intro x
    exact ih (P.next j) (Q.next j) (cell f (packBag m j x) j)

end
end Credit

namespace Credit
noncomputable section
open Finset Real
variable {B Y : Type} [Fintype Y] {m n : ℕ} {a : ℝ}

theorem Book.Product.balanced {r : B → Prob Y} {s : Book B Y n} (h : s.Product r) :
    s.Balanced r := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro i
    obtain ⟨c,e,k⟩ := h.2 i
    refine ⟨?_,fun j => ih (k j).2.2⟩
    simp only [fun j => (k j).2.1,Prob.mean_mul,e,mul_one]

def Universal (f : Raw Y m n → ℝ) (a : ℝ) :=
  ∀ Q : Kernel Y n, Q.Full → (ordered m Q Q).mean f = a

theorem sym_calibration {f : Raw Y m n → ℝ} :
    Universal f a ↔ Calibrated (symmetrize f) a := by
  unfold Universal Calibrated
  simp only [sym_power]

variable [Nonempty Y]

theorem completeness {f : Raw Y m n → ℝ} (u : f ∈ Set.Icc 0 1) :
    Universal f a ↔ ∃ s, Represents (symmetrize f) a s :=
  sym_calibration.trans (complete (sym_unit u))

theorem ordered_rectangular {f : Raw Y m n → ℝ} (u : f ∈ Set.Icc 0 1) :
    Universal f a ↔ ∀ V : Prob (Logs Y m n), Generated select V → V.mean (symmetrize f) = a :=
  sym_calibration.trans (rectangular (sym_unit u))

theorem ordered_tv {f : Raw Y m n → ℝ} (u : f ∈ Set.Icc 0 1) :
    Universal f a ↔ ∀ P Q : Kernel Y n, |(ordered m P Q).mean f - a| ≤ P.law.tv Q.law := by
  rw [sym_calibration,two_sided (sym_unit u)]
  simp only [sym_power]

omit [Nonempty Y] in
theorem forget_unit {f : Logs Y m n → ℝ} (u : f ∈ Set.Icc 0 1) :
    (fun z => f (forget z)) ∈ Set.Icc (0 : Raw Y m n → ℝ) 1 :=
  ⟨fun z => u.1 (forget z),fun z => u.2 (forget z)⟩

theorem forget_calibration {s : Book (Bag Y m) Y n} (h : s.Balanced select) :
    Universal (fun z => s.out (forget z)) s.start := by
  intro Q _
  rw [forget_power]
  exact h.mean ((generated _ _).mpr (actual_null m Q))

theorem calibrated_power (m : ℕ) (P Q : Kernel Y n) (ha : UnitI a) :
    IsGreatest {u | ∃ f : Raw Y m n → ℝ, f ∈ Set.Icc 0 1 ∧ Universal f a ∧
      u = (ordered m P Q).mean f} (continuation m P Q a) := by
  have bound {f : Raw Y m n → ℝ} (u : f ∈ Set.Icc 0 1) (h : Universal f a) :
      (ordered m P Q).mean f ≤ continuation m P Q a := by
    obtain ⟨s,b⟩ := (completeness u).mp h
    have e := book_value (observe m P Q) b.1 b.2.1
    rw [b.actual,sym_power,b.2.2.2.1] at e
    exact e
  refine ⟨?_,by rintro _ ⟨_,u,h,rfl⟩; exact bound u h⟩
  obtain ⟨s,v,l,k,e⟩ := value_book select (observe m P Q) ha.1
  obtain ⟨t,z,p,w,b⟩ := Book.fund v l ha
  have u := forget_unit (Book.out_unit p.fair w)
  have h := forget_calibration p.balanced
  rw [z] at h
  refine ⟨_,u,h,le_antisymm ?_ (bound u h)⟩
  rw [continuation,← e,forget_power]
  exact (observe m P Q).support_mono (fun u q => b k u (observed_support P Q u q))

theorem calibrated_optimum (P Q : Kernel Y n) {c : ℝ}
    (h : Certified select (observe m P Q) c) :
    IsGreatest {u | ∃ f : Raw Y m n → ℝ, ∃ a, f ∈ Set.Icc 0 1 ∧ Universal f a ∧
      u = (ordered m P Q).mean f - a} c := by
  obtain ⟨t,p,l,e⟩ := h.product
  refine ⟨⟨_,t.start,forget_unit (Book.out_unit p.fair l),
    forget_calibration p.balanced,?_⟩,?_⟩
  · rw [forget_power]
    exact e.symm
  · rintro _ ⟨f,a,u,k,rfl⟩
    have v := calibrated_cap P Q (sym_unit u) (sym_calibration.mp k) h
    rwa [sym_power] at v

end
end Credit

namespace Credit
noncomputable section
open Real

theorem fraction_mono : Monotone fraction := by
  intro m k e
  rw [fraction_id,fraction_id]
  have h : size m ≤ size k := add_le_add_left (Nat.cast_le.mpr e) _
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add_left (sqrt_le_sqrt h) _)) _

theorem fraction_one : fraction 1 = 3-2*√2 := by
  have s : size 1 = 2 := by norm_num [size]
  rw [fraction,s,div_eq_iff (by positivity : √2+1 ≠ 0)]
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

variable {Y : Type} [Fintype Y] [Nonempty Y] {m n : ℕ}

theorem one_reply (hm : 1 ≤ m) (P Q : Kernel Y n) {c : ℝ}
    (h : Certified select (observe m P Q) c) : (3-2*√2)*P.law.tv Q.law ≤ c := by
  rw [← fraction_one]
  exact (mul_le_mul_of_nonneg_right (fraction_mono hm) (P.law.tv_nn Q.law)).trans (relative P Q h)

theorem centered_cube (m : ℕ) (Q : Kernel Y n) {g : Path Y n → ℝ}
    (h : ∀ w, 1/(√(size m)+1) ≤ g w ∧ g w ≤ 1-1/(√(size m)+1)) :
    ∃ s : Book (Bag Y m) Y n, s.Fair select ∧ s.Limited ∧ s.Balanced select ∧
      s.start = Q.law.mean g ∧ ∀ w, given m Q w s.out = g w := by
  let γ := fraction m
  let f := fun w => (g w-(1-γ)/2)/γ
  have hn : 0 ≤ γ := fraction_nonneg m
  have bounds (w) : UnitI (f w) ∧ affine γ (f w) = g w := by
    obtain ⟨l,u⟩ := h w
    rw [← fraction_half] at l u
    change (1-γ)/2 ≤ g w at l
    change g w ≤ 1-(1-γ)/2 at u
    unfold affine f
    rcases hn.eq_or_lt with e|p
    · rw [← e,div_zero]
      exact ⟨unit_zero,by linarith only [l,u,e]⟩
    · rw [mul_div_cancel₀ _ p.ne']
      exact ⟨⟨div_nonneg (sub_nonneg.mpr l) p.le,(div_le_iff₀ p).mpr (by linarith only [u])⟩,
        by ring⟩
  obtain ⟨s,r,l,b,i,v⟩ := recover m Q (fun w => (bounds w).1)
  exact ⟨s,r,l,b,i.trans ((affine_mean Q.law γ f).symm.trans (Q.law.congr (fun w =>
    (bounds w).2))),fun w => (v w).trans (bounds w).2⟩

theorem calibrated_recovery (m : ℕ) (Q : Kernel Y n) {f : Path Y n → ℝ}
    (u : ∀ w, UnitI (f w)) :
    ∃ t : Raw Y m n → ℝ, t ∈ Set.Icc 0 1 ∧
      Universal t (affine (fraction m) (Q.law.mean f)) ∧
      ∀ P : Kernel Y n, (ordered m P Q).mean t = affine (fraction m) (P.law.mean f) := by
  obtain ⟨s,h⟩ := recover m Q u
  refine ⟨_,forget_unit (Book.out_unit h.1 h.2.1),?_,fun P => ?_⟩
  · rw [← h.2.2.2.1]
    exact forget_calibration h.2.2.1
  · rw [forget_power,h.mean]

theorem factor_limit (m : ℕ) {g : ℝ} (h : ∀ P Q : Kernel Bool 1, ∀ c : ℝ,
    Certified select (observe m P Q) c → g*P.law.tv Q.law ≤ c) :
    1/√(3*size m) ≤ 1-g := by
  obtain ⟨c,k,t,_,l,_⟩ := Binary.binary m
  have u := h _ _ c k
  rw [t] at u l
  rw [show 1/√(3*size m) = 2*(1/(2*√(3*size m))) by ring]
  linarith only [l,u]
end
end Credit

#print axioms Credit.Rank.greedy
#print axioms Credit.Rank.decompose
#print axioms Credit.Profile.step
#print axioms Credit.Profile.recover_aux
#print axioms Credit.Profile.positive_recovery
#print axioms Credit.recover_closed
#print axioms Credit.Profile.recovery
#print axioms Credit.Profile.relative
#print axioms Credit.project_variance
#print axioms Credit.One.criterion
#print axioms Credit.One.one_reply
#print axioms Credit.Hinge.hub_bounds
#print axioms Credit.Hinge.upper
#print axioms Credit.Hinge.lower
#print axioms Credit.Hinge.sharp_shape
#print axioms Credit.recover
#print axioms Credit.relative_power
#print axioms Credit.fixed_third
#print axioms Credit.relative
#print axioms Credit.relative_gap
#print axioms Credit.multiplicative
#print axioms Credit.relative_grid
#print axioms Credit.Multi.complete
#print axioms Credit.bag_complete
#print axioms Credit.insert_complete
#print axioms Credit.forced
#print axioms Credit.complete
#print axioms Credit.rectangular
#print axioms Credit.two_sided
#print axioms Credit.insert_equal
#print axioms Credit.sym_power
#print axioms Credit.completeness
#print axioms Credit.ordered_rectangular
#print axioms Credit.ordered_tv
#print axioms Credit.calibrated_power
#print axioms Credit.calibrated_optimum
#print axioms Credit.fraction_mono
#print axioms Credit.fraction_one
#print axioms Credit.one_reply
#print axioms Credit.centered_cube
#print axioms Credit.calibrated_recovery
#print axioms Credit.factor_limit
