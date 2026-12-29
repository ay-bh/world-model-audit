import Full.Basic
import Full.Strat

/-! Express the recorded-start limit as a minimum over allocations to pure strategies. -/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

abbrev ind (T : Tree) (t : Strat T) (w : Path T) : ℝ := fac true T (pure T t) w

theorem ind_nonneg (t : Strat T) (w : Path T) : 0 ≤ ind T t w := fac_nonneg _ _ _ (pure_rows T t) w
theorem ind_le_one (t : Strat T) (w : Path T) : ind T t w ≤ 1 := fac_le_one _ _ _ (pure_rows T t) w

-- Split each path’s mass among pure strategies consistent with its recorded actions.
def Alloc (T : Tree) : Set (Path T → Strat T → ℝ) :=
  {θ | ∀ w, (∀ t, 0 ≤ θ w t) ∧ ∑ t, θ w t = 1 ∧ ∀ t, ind T t w = 0 → θ w t = 0}

def bal (z : Path T → ℝ) (θ : Path T → Strat T → ℝ) (t : Strat T) : ℝ := ∑ w, z w * θ w t

def allocCost (z a : Path T → ℝ) (θ : Path T → Strat T → ℝ) : ℝ :=
  ∑ t, ∑ w, max (z w * θ w t - bal z θ t * (a w * ind T t w)) 0

theorem alloc_nonempty (T : Tree) : (Alloc T).Nonempty := by
  classical
  choose t ht using exists_consistent T
  refine ⟨fun w => Pi.single (t w) 1, fun w => ⟨(single_simplex (t w)).1, (single_simplex (t w)).2,
    fun s hs => ?_⟩⟩
  by_cases h : s = t w
  · subst h; exact absurd ((ht w).symm.trans hs) one_ne_zero
  · simp [h]

theorem alloc_compact (T : Tree) : IsCompact (Alloc T) := by
  have hK : IsCompact (Set.univ.pi fun _ : Path T => Set.univ.pi fun _ : Strat T => Set.Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have e : Alloc T = ⋂ w, ({θ | ∀ t, 0 ≤ θ w t} ∩ ({θ | ∑ t, θ w t = 1} ∩
        {θ | ∀ t, ind T t w = 0 → θ w t = 0})) := by
      ext θ; simp [Alloc]
    rw [e]
    refine isClosed_iInter fun w => IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  · intro θ h w _ t _
    refine ⟨(h w).1 t, ?_⟩
    rw [← (h w).2.1]
    exact Finset.single_le_sum (fun s _ => (h w).1 s) (Finset.mem_univ t)

theorem allocCost_cont : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ)) × (Path T → Strat T → ℝ) =>
    allocCost y.1.1 y.1.2 y.2 := by
  unfold allocCost bal; fun_prop

theorem allocCost_nonneg (z a : Path T → ℝ) (θ : Path T → Strat T → ℝ) : 0 ≤ allocCost z a θ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem splits_nonneg {q : Tab T} {z : Path T → ℝ} {c : ℝ} (h : c ∈ Splits q z) : 0 ≤ c := by
  obtain ⟨m, l, p, π, hl, _, _, _, rfl⟩ := h
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hl.1 j) (ftv_nonneg _ _)

theorem splits_self (q : Tab T) {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π) :
    ftv (mass p π) (mass q π) ∈ Splits q (mass p π) :=
  ⟨1, fun _ => 1, fun _ => p, fun _ => π, ⟨by simp, by simp⟩, fun _ => hp, fun _ => hπ,
    fun w => by simp, by simp⟩

theorem mul_max_zero {a b : ℝ} (ha : 0 ≤ a) : a * max b 0 = max (a * b) 0 := by
  rw [mul_max_of_nonneg _ _ ha, mul_zero]

theorem alloc_split (q : Tab T) {z : Path T → ℝ} (hz : ∀ w, 0 ≤ z w) (h1 : ∑ w, z w = 1)
    {θ : Path T → Strat T → ℝ} (hθ : θ ∈ Alloc T) :
    allocCost z (fac false T q) θ ∈ Splits q z := by
  classical
  let e := Fintype.equivFin (Strat T)
  let u : Strat T → Path T → ℝ := fun t w => z w * θ w t
  have u0 : ∀ t w, 0 ≤ u t w := fun t w => mul_nonneg (hz w) ((hθ w).1 t)
  have key : ∀ t w, bal z θ t * mass (dis T t (u t)) (pure T t) w = u t w := fun t w =>
    dis_mass T t (u t) (u0 t) (fun w h => by simp only [u, (hθ w).2.2 t h, mul_zero]) w
  have b0 : ∀ t, 0 ≤ bal z θ t := fun t => Finset.sum_nonneg fun w _ => u0 t w
  refine ⟨Fintype.card (Strat T), fun j => bal z θ (e.symm j), fun j => dis T (e.symm j) (u (e.symm j)),
    fun j => pure T (e.symm j), ⟨fun j => b0 _, ?_⟩, fun j => dis_rows _ _ _ (u0 _),
    fun j => pure_rows _ _, fun w => ?_, ?_⟩
  · rw [e.symm.sum_comp fun t => bal z θ t]
    unfold bal
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hθ _).2.1, mul_one, h1]
  · rw [e.symm.sum_comp fun t => bal z θ t * mass (dis T t (u t)) (pure T t) w]
    simp_rw [key]; simp only [u]
    rw [← Finset.mul_sum, (hθ w).2.1, mul_one]
  · rw [e.symm.sum_comp fun t => bal z θ t * ftv (mass (dis T t (u t)) (pure T t)) (mass q (pure T t))]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold ftv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_max_zero (b0 t), mul_sub, key]; rfl

theorem split_alloc {q : Tab T} {z : Path T → ℝ} {c : ℝ} (hc : c ∈ Splits q z) :
    ∃ θ ∈ Alloc T, allocCost z (fac false T q) θ ≤ c := by
  classical
  obtain ⟨m, l, p, π, hl, hp, hπ, hz, rfl⟩ := hc
  obtain ⟨θ₀, h₀⟩ := alloc_nonempty T
  let a : Strat T → Path T → ℝ := fun t w =>
    ∑ j, l j * (wt T (π j) t * (fac false T (p j) w * ind T t w))
  have a0 : ∀ t w, 0 ≤ a t w := fun t w => Finset.sum_nonneg fun j _ => mul_nonneg (hl.1 j)
    (mul_nonneg (wt_nonneg _ _ (hπ j) t) (mul_nonneg (fac_nonneg _ _ _ (hp j) w) (ind_nonneg t w)))
  have asum : ∀ w, ∑ t, a t w = z w := by
    intro w
    simp only [a]
    rw [Finset.sum_comm, ← hz w]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; congr 1
    unfold mass
    rw [← wt_fac T (π j) (hπ j) w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have bsum : ∀ t, ∑ w, a t w = ∑ j, l j * wt T (π j) t := by
    intro t
    simp only [a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have := mass_sum T (p j) (pure T t) (hp j) (pure_rows T t)
    unfold mass at this
    rw [this, mul_one]
  let θ : Path T → Strat T → ℝ := fun w t => if z w = 0 then θ₀ w t else a t w / z w
  have hθ : θ ∈ Alloc T := by
    intro w
    by_cases h : z w = 0
    · simp only [θ, h, ite_true]; exact h₀ w
    · have zp : 0 < z w := lt_of_le_of_ne (by rw [← asum w]; exact Finset.sum_nonneg fun t _ => a0 t w)
        (Ne.symm h)
      simp only [θ, h, ite_false]
      refine ⟨fun t => div_nonneg (a0 t w) zp.le, ?_, fun t ht => ?_⟩
      · rw [← Finset.sum_div, asum, div_self h]
      · have : a t w = 0 := Finset.sum_eq_zero fun j _ => by rw [ht]; ring
        rw [this, zero_div]
  have az : ∀ t w, z w * θ w t = a t w := by
    intro t w
    by_cases h : z w = 0
    · have : a t w = 0 := by
        have h2 := asum w; rw [h] at h2
        exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ => a0 t w).1 h2 t (Finset.mem_univ t)
      rw [h, zero_mul, this]
    · simp only [θ, h, ite_false]; field_simp
  refine ⟨θ, hθ, ?_⟩
  unfold allocCost
  have bb : ∀ t, bal z θ t = ∑ j, l j * wt T (π j) t := fun t => by
    unfold bal; simp_rw [az]; exact bsum t
  simp_rw [az, bb]
  calc _ ≤ ∑ t, ∑ w, ∑ j, l j * (wt T (π j) t * (ind T t w * max (fac false T (p j) w - fac false T q w) 0)) := by
        refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun w _ => ?_
        have n0 : ∀ j, 0 ≤ l j * (wt T (π j) t * (ind T t w * max (fac false T (p j) w - fac false T q w) 0)) :=
          fun j => mul_nonneg (hl.1 j) (mul_nonneg (wt_nonneg _ _ (hπ j) t)
            (mul_nonneg (ind_nonneg t w) (le_max_right _ _)))
        refine max_le ?_ (Finset.sum_nonneg fun j _ => n0 j)
        simp only [a]
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_max_left (fac false T (p j) w - fac false T q w) 0) (ind_nonneg t w))
          (wt_nonneg _ _ (hπ j) t)) (hl.1 j)
        refine le_trans (le_of_eq (by ring)) this
    _ = ∑ j, l j * ∑ w, fac true T (π j) w * max (fac false T (p j) w - fac false T q w) 0 := by
        have : ∀ j w, fac true T (π j) w * max (fac false T (p j) w - fac false T q w) 0
            = ∑ t, wt T (π j) t * (ind T t w * max (fac false T (p j) w - fac false T q w) 0) := by
          intro j w
          rw [← wt_fac T (π j) (hπ j) w, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
        simp_rw [this, Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
    _ ≤ _ := by
        refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
        congr 1
        unfold ftv
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [mul_max_zero (fac_nonneg _ _ _ (hπ j) w)]
        congr 1; unfold mass; ring

theorem envelope_eq {q : Tab T} {z : Path T → ℝ} (hz : ∀ w, 0 ≤ z w)
    (h1 : ∑ w, z w = 1) :
    envelope q z = sInf ((fun θ => allocCost z (fac false T q) θ) '' Alloc T) := by
  obtain ⟨θ₀, h₀⟩ := alloc_nonempty T
  apply le_antisymm
  · refine le_csInf ⟨_, θ₀, h₀, rfl⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact csInf_le ⟨0, fun c hc => splits_nonneg hc⟩ (alloc_split q hz h1 hθ)
  · refine le_csInf ⟨_, alloc_split q hz h1 h₀⟩ fun c hc => ?_
    obtain ⟨θ, hθ, h⟩ := split_alloc hc
    have bd : BddBelow ((fun θ => allocCost z (fac false T q) θ) '' Alloc T) :=
      ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact allocCost_nonneg _ _ _⟩
    exact (csInf_le bd ⟨θ, hθ, rfl⟩).trans h

theorem exists_meas_select {Y E : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TopologicalSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    {K : Set E} (hK : IsCompact K) (ne : K.Nonempty) {F : Y → E → ℝ}
    (hF : Continuous fun y : Y × E => F y.1 y.2) {y : 𝒳 → Y} (hy : Measurable y) {ε : ℝ} (hε : 0 < ε) :
    ∃ Θ : 𝒳 → E, Measurable Θ ∧ ∀ x, Θ x ∈ K ∧ F (y x) (Θ x) < sInf (F (y x) '' K) + ε := by
  classical
  have : Nonempty K := ne.to_subtype
  let d := TopologicalSpace.denseSeq K
  have ci : Continuous fun y => sInf (F y '' K) := hK.continuous_sInf hF
  have ex : ∀ x, ∃ j, F (y x) (d j) < sInf (F (y x) '' K) + ε := by
    intro x
    obtain ⟨_, ⟨e, he, rfl⟩, h⟩ := exists_lt_of_csInf_lt (ne.image (F (y x)))
      (lt_add_of_pos_right (sInf (F (y x) '' K)) hε)
    have o : IsOpen {e : K | F (y x) e < sInf (F (y x) '' K) + ε} :=
      isOpen_lt (hF.comp (continuous_const.prodMk continuous_subtypeVal)) continuous_const
    obtain ⟨_, h2, j, rfl⟩ := (TopologicalSpace.denseRange_denseSeq K).inter_open_nonempty _ o ⟨⟨e, he⟩, h⟩
    exact ⟨j, h2⟩
  have m1 : ∀ j, MeasurableSet {x | F (y x) (d j) < sInf (F (y x) '' K) + ε} := by
    intro j
    have o : IsOpen {y : Y | F y (d j) < sInf (F y '' K) + ε} :=
      isOpen_lt (hF.comp (continuous_id.prodMk continuous_const)) (ci.add continuous_const)
    exact hy o.measurableSet
  refine ⟨fun x => d (Nat.find (ex x)), ?_, fun x => ⟨(d _).2, Nat.find_spec (ex x)⟩⟩
  exact (measurable_of_countable fun j => (d j : E)).comp (measurable_find ex m1)

def envData (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) (x : 𝒳) : (Path T → ℝ) × (Path T → ℝ) :=
  (mass (p.tab x) (π.tab x), fac false T (q.tab x))

theorem envData_meas (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) : Measurable (envData q p π) :=
  (Measurable.of_eval fun w => p.mass_meas π w).prodMk
    (Measurable.of_eval fun w => (fac_meas _ _ w).comp q.meas)

theorem envelope_form (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) (x : 𝒳) :
    envelope (q.tab x) (mass (p.tab x) (π.tab x)) =
      sInf ((fun θ => allocCost (envData q p π x).1 (envData q p π x).2 θ) '' Alloc T) :=
  envelope_eq (mass_nonneg (p.rows x) (π.rows x)) (mass_sum _ _ _ (p.rows x) (π.rows x))

theorem envelope_meas (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    Measurable fun x => envelope (q.tab x) (mass (p.tab x) (π.tab x)) := by
  simp_rw [envelope_form]
  have := (alloc_compact T).continuous_sInf
    (f := fun (y : (Path T → ℝ) × (Path T → ℝ)) θ => allocCost y.1 y.2 θ) allocCost_cont
  exact this.measurable.comp (envData_meas q p π)

theorem envelope_nonneg (q : Tab T) (z : Path T → ℝ) : 0 ≤ envelope q z :=
  Real.sInf_nonneg fun _ hc => splits_nonneg hc

theorem envelope_le_ftv (q : Tab T) {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π) :
    envelope q (mass p π) ≤ ftv (mass p π) (mass q π) :=
  csInf_le ⟨0, fun _ hc => splits_nonneg hc⟩ (splits_self q hp hπ)

theorem ftv_le_sum {Ω : Type*} [Fintype Ω] {z w : Ω → ℝ} (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i) :
    ftv z w ≤ ∑ i, z i :=
  Finset.sum_le_sum fun i _ => max_le (sub_le_self _ (hw i)) (hz i)

theorem ftv_le_one (q : Tab T) {p π : Tab T} (hq : Rows false T q) (hp : Rows false T p)
    (hπ : Rows true T π) : ftv (mass p π) (mass q π) ≤ 1 := by
  rw [← mass_sum _ _ _ hp hπ]; exact ftv_le_sum (mass_nonneg hp hπ) (mass_nonneg hq hπ)

theorem exists_alloc (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ Θ : 𝒳 → Path T → Strat T → ℝ, Measurable Θ ∧ ∀ x, Θ x ∈ Alloc T ∧
      allocCost (mass (p.tab x) (π.tab x)) (fac false T (q.tab x)) (Θ x)
        < envelope (q.tab x) (mass (p.tab x) (π.tab x)) + ε := by
  obtain ⟨Θ, m, h⟩ := exists_meas_select (alloc_compact T) (alloc_nonempty T)
    (F := fun (y : (Path T → ℝ) × (Path T → ℝ)) θ => allocCost y.1 y.2 θ) allocCost_cont
    (envData_meas q p π) hε
  exact ⟨Θ, m, fun x => ⟨(h x).1, by rw [envelope_form]; exact (h x).2⟩⟩

end Full
