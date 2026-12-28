import Full.Power

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

instance instTopTab : (T : Tree) → TopologicalSpace (Tab T)
  | .leaf => inferInstanceAs (TopologicalSpace Unit)
  | .node _ k f =>
    letI := fun i => instTopTab (f i)
    inferInstanceAs (TopologicalSpace ((Fin (k+1) → ℝ) × ((i : Fin (k+1)) → Tab (f i))))

instance instSctTab : (T : Tree) → SecondCountableTopology (Tab T)
  | .leaf => inferInstanceAs (SecondCountableTopology Unit)
  | .node _ k f =>
    letI := fun i => instSctTab (f i)
    inferInstanceAs (SecondCountableTopology ((Fin (k+1) → ℝ) × ((i : Fin (k+1)) → Tab (f i))))

theorem cont_row {c : Bool} {k : ℕ} (f : Fin (k+1) → Tree) :
    Continuous (fun t : Tab (.node c k f) => t.1) := continuous_fst
theorem cont_child {c : Bool} {k : ℕ} (f : Fin (k+1) → Tree) (i : Fin (k+1)) :
    Continuous (fun t : Tab (.node c k f) => t.2 i) := (continuous_apply i).comp continuous_snd

theorem fac_cont (b : Bool) : ∀ (T : Tree) (w : Path T), Continuous fun t : Tab T => fac b T t w
  | .leaf, _ => continuous_const
  | .node c k f, ⟨i, w⟩ => by
    refine Continuous.mul (f := fun t : Tab (.node c k f) => if c = b then t.1 i else 1) ?_
      ((fac_cont b (f i) w).comp (cont_child f i))
    by_cases hc : c = b
    · simp only [hc, ite_true]; exact (continuous_apply i).comp (cont_row f)
    · simp only [hc, ite_false]; exact continuous_const

theorem simplex_compact (J : Type*) [Fintype J] : IsCompact (Simplex J) := by
  have hK : IsCompact (Set.univ.pi fun _ : J => Set.Icc (0:ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have e : Simplex J = {r | ∀ i, 0 ≤ r i} ∩ {r | ∑ i, r i = 1} := rfl
    rw [e, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro r h i _
    exact ⟨h.1 i, by rw [← h.2]; exact Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)⟩

theorem rows_compact (b : Bool) : ∀ T : Tree, IsCompact {t : Tab T | Rows b T t}
  | .leaf => by
    have : {t : Tab .leaf | Rows b .leaf t} = Set.univ := Set.eq_univ_of_forall fun _ => trivial
    rw [this]; exact (Set.finite_univ (α := Unit)).isCompact
  | .node c k f => by
    have ih := fun i => rows_compact b (f i)
    have hA : IsCompact {r : Fin (k+1) → ℝ | if c = b then r ∈ Simplex _ else r = 0} := by
      by_cases hc : c = b
      · simp only [hc, ite_true]; exact simplex_compact _
      · simp only [hc, ite_false]; exact isCompact_singleton
    have := hA.prod (isCompact_univ_pi ih)
    refine (congrArg IsCompact ?_).mp this
    ext t
    exact ⟨fun h => ⟨h.1, fun i => h.2 i trivial⟩, fun h => ⟨h.1, fun i _ => h.2 i⟩⟩

def projv (z a : Path T → ℝ) : ℝ :=
  sInf ((fun t => ftv z fun w => a w * fac true T t w) '' {t : Tab T | Rows true T t})

theorem rows_true_nonempty (T : Tree) : {t : Tab T | Rows true T t}.Nonempty :=
  ⟨pure T (instNonemptyStrat T).some, pure_rows T _⟩

theorem projv_cont_aux : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ)) × Tab T =>
    ftv y.1.1 fun w => y.1.2 w * fac true T y.2 w := by
  unfold ftv
  refine continuous_finsetSum _ fun w _ => ?_
  have := (fac_cont true T w).comp (continuous_snd (X := (Path T → ℝ) × (Path T → ℝ)) (Y := Tab T))
  have h1 : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ)) × Tab T => y.1.1 w := by fun_prop
  have h2 : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ)) × Tab T => y.1.2 w := by fun_prop
  exact (h1.sub (h2.mul this)).max continuous_const

theorem projv_meas : Measurable fun y : (Path T → ℝ) × (Path T → ℝ) => projv y.1 y.2 :=
  ((rows_compact true T).continuous_sInf
    (f := fun (y : (Path T → ℝ) × (Path T → ℝ)) t => ftv y.1 fun w => y.2 w * fac true T t w)
    projv_cont_aux).measurable

theorem projv_bdd (z a : Path T → ℝ) :
    BddBelow ((fun t => ftv z fun w => a w * fac true T t w) '' {t : Tab T | Rows true T t}) :=
  ⟨0, by rintro _ ⟨t, _, rfl⟩; exact ftv_nonneg _ _⟩

theorem projv_le (z a : Path T → ℝ) {t : Tab T} (h : Rows true T t) :
    projv z a ≤ ftv z fun w => a w * fac true T t w := csInf_le (projv_bdd z a) ⟨t, h, rfl⟩

theorem projv_nonneg (z a : Path T → ℝ) : 0 ≤ projv z a :=
  Real.sInf_nonneg (by rintro _ ⟨t, _, rfl⟩; exact ftv_nonneg _ _)

theorem le_projv (z a : Path T → ℝ) {c : ℝ} (h : ∀ t, Rows true T t → c ≤ ftv z fun w => a w * fac true T t w) :
    c ≤ projv z a :=
  le_csInf ((rows_true_nonempty T).image _) (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

theorem exists_ctrl {z a : 𝒳 → Path T → ℝ} (mz : ∀ w, Measurable fun x => z x w)
    (ma : ∀ w, Measurable fun x => a x w) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Pol 𝒳 T, ∀ x, ftv (z x) (fun w => a x w * fac true T (ρ.tab x) w) < projv (z x) (a x) + ε := by
  obtain ⟨Θ, m, h⟩ := exists_meas_select (rows_compact true T) (rows_true_nonempty T)
    (F := fun (y : (Path T → ℝ) × (Path T → ℝ)) t => ftv y.1 fun w => y.2 w * fac true T t w)
    projv_cont_aux (y := fun x => (z x, a x))
    ((Measurable.of_eval mz).prodMk (Measurable.of_eval ma)) hε
  exact ⟨⟨Θ, m, fun x => (h x).1⟩, fun x => (h x).2⟩

theorem iInf_tv (κ : Measure 𝒳) [IsFiniteMeasure κ] {s r : 𝒳 → ℝ} (ms : Measurable s) (mr : Measurable r)
    (s0 : ∀ x, 0 ≤ s x) (r0 : ∀ x, 0 ≤ r x) (is : Integrable s κ) (ir : Integrable r κ)
    (h : ∫ x, s x ∂κ = ∫ x, r x ∂κ) (p q : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    ⨅ ρ : Pol 𝒳 T, tv (law (κ.withDensity fun x => ENNReal.ofReal (s x)) p π)
        (law (κ.withDensity fun x => ENNReal.ofReal (r x)) q ρ)
      = ∫ x, projv (fun w => s x * mass (p.tab x) (π.tab x) w)
          (fun w => r x * fac false T (q.tab x) w) ∂κ := by
  have : Nonempty (Pol 𝒳 T) := ⟨π⟩
  have mz : ∀ w, Measurable fun x => s x * mass (p.tab x) (π.tab x) w := fun w => ms.mul (p.mass_meas π w)
  have ma : ∀ w, Measurable fun x => r x * fac false T (q.tab x) w := fun w =>
    mr.mul ((fac_meas _ T w).comp q.meas)
  have e : ∀ ρ : Pol 𝒳 T, tv (law (κ.withDensity fun x => ENNReal.ofReal (s x)) p π)
        (law (κ.withDensity fun x => ENNReal.ofReal (r x)) q ρ) =
      ∫ x, ftv (fun w => s x * mass (p.tab x) (π.tab x) w)
        (fun w => r x * fac false T (q.tab x) w * fac true T (ρ.tab x) w) ∂κ := by
    intro ρ
    rw [tv_local κ ms mr s0 r0 is ir h]
    simp only [mass, mul_assoc]
  have up : ∀ (ρ : Pol 𝒳 T) x, ftv (fun w => s x * mass (p.tab x) (π.tab x) w)
        (fun w => r x * fac false T (q.tab x) w * fac true T (ρ.tab x) w) ≤ s x := by
    intro ρ x
    refine (ftv_le_sum (fun w => mul_nonneg (s0 x) (mass_nonneg (p.rows x) (π.rows x) w))
      (fun w => mul_nonneg (mul_nonneg (r0 x) (fac_nonneg _ _ _ (q.rows x) w))
        (fac_nonneg _ _ _ (ρ.rows x) w))).trans ?_
    rw [← Finset.mul_sum, mass_sum _ _ _ (p.rows x) (π.rows x), mul_one]
  have i1 : ∀ ρ : Pol 𝒳 T, Integrable (fun x => ftv (fun w => s x * mass (p.tab x) (π.tab x) w)
        (fun w => r x * fac false T (q.tab x) w * fac true T (ρ.tab x) w)) κ := fun ρ =>
    is.mono' (ftv_meas mz fun w => (ma w).mul ((fac_meas _ T w).comp ρ.meas)).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (ftv_nonneg _ _)]; exact up ρ x)
  have i2 : Integrable (fun x => projv (fun w => s x * mass (p.tab x) (π.tab x) w)
          (fun w => r x * fac false T (q.tab x) w)) κ :=
    is.mono' (projv_meas.comp ((Measurable.of_eval mz).prodMk (Measurable.of_eval ma))).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (projv_nonneg _ _)]; exact (projv_le _ _ (π.rows x)).trans (up π x))
  simp_rw [e]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set K := κ.real Set.univ with hK
    have K0 : 0 ≤ K := measureReal_nonneg
    obtain ⟨ρ, hρ⟩ := exists_ctrl mz ma (ε := ε / (K + 1)) (by positivity)
    refine (ciInf_le ⟨0, ?_⟩ ρ).trans ?_
    · rintro _ ⟨ρ, rfl⟩; exact integral_nonneg fun x => ftv_nonneg _ _
    · have h1 : ∫ x, ftv (fun w => s x * mass (p.tab x) (π.tab x) w)
          (fun w => r x * fac false T (q.tab x) w * fac true T (ρ.tab x) w) ∂κ
          ≤ ∫ x, (projv (fun w => s x * mass (p.tab x) (π.tab x) w)
            (fun w => r x * fac false T (q.tab x) w) + ε / (K+1)) ∂κ :=
        integral_mono (i1 ρ) (i2.add (integrable_const (ε / (K+1)))) fun x => (hρ x).le
      refine h1.trans ?_
      rw [integral_add i2 (integrable_const _), integral_const, smul_eq_mul]
      have : K * (ε / (K+1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
  · exact le_ciInf fun ρ => integral_mono i2 (i1 ρ) fun x => projv_le _ _ (ρ.rows x)

theorem R_recorded (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    R .recorded q μ p π = ∫ x, projv (mass (p.tab x) (π.tab x)) (fac false T (q.tab x)) ∂μ := by
  have e : μ = μ.withDensity fun x => ENNReal.ofReal ((fun _ => (1:ℝ)) x) := by simp
  have := iInf_tv μ (s := fun _ => 1) (r := fun _ => 1) measurable_const measurable_const
    (fun _ => zero_le_one) (fun _ => zero_le_one) (integrable_const _) (integrable_const _) rfl p q π
  rw [← e] at this
  simp only [one_mul] at this
  exact this

theorem facs_exists {d : Path T → ℝ} (h : d ∈ Facs T) : ∃ π, Rows true T π ∧ d = fac true T π := h

theorem projv_le_split {q : Tab T} {z : Path T → ℝ} {c : ℝ} (hc : c ∈ Splits q z) :
    projv z (fac false T q) ≤ c := by
  obtain ⟨m, l, p, π, hl, hp, hπ, hz, rfl⟩ := hc
  obtain ⟨ρ, hρ, e⟩ := (facs_convex T).sum_mem (t := Finset.univ) (w := l)
    (z := fun j => fac true T (π j)) (fun j _ => hl.1 j) hl.2 (fun j _ => ⟨π j, hπ j, rfl⟩)
  refine (projv_le _ _ hρ).trans ?_
  have e' : ∀ w, fac true T ρ w = ∑ j, l j * fac true T (π j) w := fun w => by
    rw [← e]; simp [Finset.sum_apply]
  unfold ftv
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  have n0 : ∀ j, 0 ≤ l j * max (mass (p j) (π j) w - mass q (π j) w) 0 := fun j =>
    mul_nonneg (hl.1 j) (le_max_right _ _)
  refine max_le ?_ (Finset.sum_nonneg fun j _ => n0 j)
  rw [← hz w, e', Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := mul_le_mul_of_nonneg_left (le_max_left (mass (p j) (π j) w - mass q (π j) w) 0) (hl.1 j)
  refine le_trans (le_of_eq ?_) this
  unfold mass; ring

theorem projv_le_envelope (q : Tab T) {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π) :
    projv (mass p π) (fac false T q) ≤ envelope q (mass p π) :=
  le_csInf ⟨_, splits_self q hp hπ⟩ fun _ hc => projv_le_split hc

theorem max_sub_eq (a b : ℝ) : max (a - b) 0 = a - min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), sub_self]
  · rw [min_eq_right h, max_eq_left (by linarith)]

theorem envelope_quad_full {q : Tab T} (hq : Rows false T q) {z : Path T → ℝ} (hz : ∀ w, 0 ≤ z w)
    (h1 : ∑ w, z w = 1) {ρ : Tab T} (hρ : Rows true T ρ) (pos : ∀ w, 0 < fac true T ρ w) :
    envelope q z ≤ 2 * ftv z (fun w => fac false T q w * fac true T ρ w)
      - ftv z (fun w => fac false T q w * fac true T ρ w) ^ 2 := by
  set a := fac false T q with ha
  have a0 : ∀ w, 0 ≤ a w := fac_nonneg _ _ _ hq
  let y : Path T → ℝ := fun w => z w / fac true T ρ w
  have y0 : ∀ w, 0 ≤ y w := fun w => div_nonneg (hz w) (pos w).le
  let θ : Path T → Strat T → ℝ := fun w t => wt T ρ t * ind T t w / fac true T ρ w
  have W0 : ∀ t, 0 ≤ wt T ρ t := wt_nonneg T ρ hρ
  have hθ : θ ∈ Alloc T := by
    intro w
    refine ⟨fun t => div_nonneg (mul_nonneg (W0 t) (ind_nonneg t w)) (pos w).le, ?_, fun t h => ?_⟩
    · simp only [θ]
      rw [← Finset.sum_div, wt_fac T ρ hρ w, div_self (pos w).ne']
    · simp only [θ]; rw [h, mul_zero, zero_div]

  let S : Strat T → ℝ := fun t => ∑ w, ind T t w * y w
  let o : Strat T → ℝ := fun t => ∑ w, ind T t w * min (y w) (a w)
  have eb : ∀ t, bal z θ t = wt T ρ t * S t := by
    intro t
    unfold bal; simp only [S, θ, y]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  have S0 : ∀ t, 0 ≤ S t := fun t => Finset.sum_nonneg fun w _ => mul_nonneg (ind_nonneg t w) (y0 w)
  have o0 : ∀ t, 0 ≤ o t := fun t => Finset.sum_nonneg fun w _ =>
    mul_nonneg (ind_nonneg t w) (le_min (y0 w) (a0 w))
  have oS : ∀ t, o t ≤ S t := fun t => Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (ind_nonneg t w)
  have o1 : ∀ t, o t ≤ 1 := by
    intro t
    have := mass_sum T q (pure T t) hq (pure_rows T t)
    rw [← this]
    refine Finset.sum_le_sum fun w _ => ?_
    unfold mass; rw [mul_comm (fac false T q w)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (ind_nonneg t w)
  have ES : ∑ t, wt T ρ t * S t = 1 := by
    rw [← h1]
    simp only [S, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have : ∀ t, wt T ρ t * (ind T t w * y w) = (wt T ρ t * ind T t w) * y w := fun t => by ring
    simp_rw [this]
    rw [← Finset.sum_mul, wt_fac T ρ hρ w]
    have := (pos w).ne'
    simp only [y]; field_simp
  set r := ftv z (fun w => a w * fac true T ρ w) with hr
  have Eo : ∑ t, wt T ρ t * o t = 1 - r := by
    have e1 : r = 1 - ∑ w, min (z w) (a w * fac true T ρ w) := by
      rw [hr, ← h1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => max_sub_eq _ _
    rw [e1, sub_sub_cancel]
    simp only [o, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have : ∀ t, wt T ρ t * (ind T t w * min (y w) (a w)) = (wt T ρ t * ind T t w) * min (y w) (a w) :=
      fun t => by ring
    simp_rw [this]
    rw [← Finset.sum_mul, wt_fac T ρ hρ w, mul_min_of_nonneg _ _ (pos w).le]
    congr 1
    · have := (pos w).ne'; simp only [y]; field_simp
    · ring
  have cost : ∀ t, ∑ w, max (z w * θ w t - bal z θ t * (a w * ind T t w)) 0
      ≤ wt T ρ t * (S t - o t * o t) := by
    intro t
    have e1 : ∀ w, max (z w * θ w t - bal z θ t * (a w * ind T t w)) 0
        = wt T ρ t * (ind T t w * (y w - min (y w) (S t * a w))) := by
      intro w
      rw [eb, ← max_sub_eq, mul_max_zero (ind_nonneg t w), mul_max_zero (W0 t)]
      congr 1; simp only [θ, y]; ring
    simp_rw [e1]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (W0 t)
    have e2 : ∑ w, ind T t w * (y w - min (y w) (S t * a w)) = S t - ∑ w, ind T t w * min (y w) (S t * a w) := by
      simp only [S]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [e2]
    refine sub_le_sub_left ?_ _
    have : o t * o t = ∑ w, ind T t w * (o t * min (y w) (a w)) := by
      conv_lhs => rw [show o t * o t = o t * ∑ w, ind T t w * min (y w) (a w) from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [this]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (le_min ?_ ?_) (ind_nonneg t w)
    · exact (mul_le_of_le_one_left (le_min (y0 w) (a0 w)) (o1 t)).trans (min_le_left _ _)
    · exact mul_le_mul (oS t) (min_le_right _ _) (le_min (y0 w) (a0 w)) (S0 t)
  have sq : (1 - r) ^ 2 ≤ ∑ t, wt T ρ t * (o t * o t) := by
    have hW := wt_sum T ρ hρ
    have h3 : 0 ≤ ∑ t, wt T ρ t * (o t - (1 - r)) ^ 2 :=
      Finset.sum_nonneg fun t _ => mul_nonneg (W0 t) (sq_nonneg _)
    have h4 : ∑ t, wt T ρ t * (o t - (1 - r)) ^ 2 = ∑ t, wt T ρ t * (o t * o t)
        - 2 * (1 - r) * ∑ t, wt T ρ t * o t + (1 - r) ^ 2 * ∑ t, wt T ρ t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h4, Eo, hW] at h3
    nlinarith
  have mem := alloc_split q hz h1 hθ
  refine (csInf_le ⟨0, fun c hc => splits_nonneg hc⟩ mem).trans ?_
  have : allocCost z a θ ≤ ∑ t, wt T ρ t * (S t - o t * o t) := Finset.sum_le_sum fun t _ => cost t
  have e5 : ∑ t, wt T ρ t * (S t - o t * o t) = 1 - ∑ t, wt T ρ t * (o t * o t) := by
    rw [← ES, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e5] at this
  nlinarith

theorem ftv_soft {q : Tab T} (hq : Rows false T q) (z : Path T → ℝ) {ρ ρ' : Tab T} (hρ : Rows true T ρ)
    {δ : ℝ} (hδ : 0 ≤ δ) (close : ∀ w, (1 - δ) * fac true T ρ w ≤ fac true T ρ' w) :
    ftv z (fun w => fac false T q w * fac true T ρ' w) ≤
      ftv z (fun w => fac false T q w * fac true T ρ w) + δ := by
  have e1 : δ = ∑ w, δ * mass q ρ w := by rw [← Finset.mul_sum, mass_sum _ _ _ hq hρ, mul_one]
  conv_rhs => rw [e1]
  unfold ftv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have n1 := fac_nonneg _ _ _ hq w
  have n2 : 0 ≤ δ * mass q ρ w := mul_nonneg hδ (mass_nonneg hq hρ w)
  refine max_le ?_ (add_nonneg (le_max_right _ _) n2)
  have k1 := mul_le_mul_of_nonneg_left (close w) n1
  have k2 := le_max_left (z w - fac false T q w * fac true T ρ w) 0
  unfold mass at *
  nlinarith

theorem envelope_quad (q : Tab T) (hq : Rows false T q) {p π : Tab T} (hp : Rows false T p)
    (hπ : Rows true T π) :
    envelope q (mass p π) ≤ 2 * projv (mass p π) (fac false T q) - projv (mass p π) (fac false T q) ^ 2 := by
  set e := projv (mass p π) (fac false T q)
  have key : ∀ ε : ℝ, 0 < ε → envelope q (mass p π) ≤ 2 * (e + 2 * ε) - e ^ 2 := by
    intro ε hε
    obtain ⟨_, ⟨ρ, hρ, rfl⟩, h⟩ := exists_lt_of_csInf_lt ((rows_true_nonempty T).image
      (fun t => ftv (mass p π) fun w => fac false T q w * fac true T t w)) (lt_add_of_pos_right e hε)
    obtain ⟨ρ', c, c0, hc, close⟩ := exists_soft (𝒳 := Unit) ⟨fun _ => ρ, measurable_const, fun _ => hρ⟩ hε
    have := envelope_quad_full hq (mass_nonneg hp hπ) (mass_sum _ _ _ hp hπ) (ρ'.rows ())
      fun w => c0.trans_le (hc () w)
    have s1 := ftv_soft hq (mass p π) hρ hε.le (close ())
    have s2 : e ≤ ftv (mass p π) fun w => fac false T q w * fac true T (ρ'.tab ()) w :=
      projv_le _ _ (ρ'.rows ())
    have e0 : 0 ≤ e := projv_nonneg _ _
    have : ftv (mass p π) (fun w => fac false T q w * fac true T (ρ'.tab ()) w) ≤ e + 2 * ε := by
      change ftv (mass p π) (fun w => fac false T q w * fac true T ρ w) < e + ε at h
      linarith
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := key (ε / 4) (by linarith)
  linarith

theorem data_meas (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    Measurable fun x => projv (mass (p.tab x) (π.tab x)) (fac false T (q.tab x)) := by
  have h := (projv_meas (T := T)).comp (envData_meas q p π)
  exact h

theorem projv_le_one (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) (x : 𝒳) :
    projv (mass (p.tab x) (π.tab x)) (fac false T (q.tab x)) ≤ 1 :=
  (projv_le_envelope _ (p.rows x) (π.rows x)).trans ((envelope_le_ftv _ (p.rows x) (π.rows x)).trans
    (ftv_le_one _ (q.rows x) (p.rows x) (π.rows x)))

theorem int_unit {μ : Measure 𝒳} [IsProbabilityMeasure μ] {f : 𝒳 → ℝ} (mf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f μ :=
  Integrable.of_bound mf.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)

theorem limitOrder : LimitOrder := by
  intro 𝒳 _ _ T q μ _ p π
  have mf : Measurable fun x => ftv (mass (p.tab x) (π.tab x)) (mass (q.tab x) (π.tab x)) :=
    ftv_meas (p.mass_meas π) (q.mass_meas π)
  have i1 := int_unit (μ := μ) (data_meas q p π) (fun x => projv_nonneg _ _) (projv_le_one q p π)
  have i2 := int_unit (μ := μ) (envelope_meas q p π) (fun x => envelope_nonneg _ _) fun x =>
    (envelope_le_ftv _ (p.rows x) (π.rows x)).trans (ftv_le_one _ (q.rows x) (p.rows x) (π.rows x))
  have i3 := int_unit (μ := μ) mf (fun x => ftv_nonneg _ _)
    fun x => ftv_le_one _ (q.rows x) (p.rows x) (π.rows x)
  have eV : V .recorded q μ p π = ∫ x, ftv (mass (p.tab x) (π.tab x)) (mass (q.tab x) (π.tab x)) ∂μ :=
    tv_shared μ p q π π
  rw [R_recorded, eV]
  refine ⟨integral_mono i1 i2 fun x => projv_le_envelope _ (p.rows x) (π.rows x),
    integral_mono i2 i3 fun x => envelope_le_ftv _ (p.rows x) (π.rows x), ?_⟩
  set e : 𝒳 → ℝ := fun x => projv (mass (p.tab x) (π.tab x)) (fac false T (q.tab x)) with he
  set m := ∫ x, e x ∂μ with hm
  have i4 : Integrable (fun x => (2 - 2 * m) * e x + m ^ 2) μ := (i1.const_mul _).add (integrable_const _)
  have : C q μ p π ≤ ∫ x, ((2 - 2 * m) * e x + m ^ 2) ∂μ := by
    refine integral_mono i2 i4 fun x => ?_
    have h1 := envelope_quad (q.tab x) (q.rows x) (p.rows x) (π.rows x)
    have h2 := sq_nonneg (e x - m)
    change envelope _ _ ≤ (2 - 2 * m) * e x + m ^ 2
    change envelope _ _ ≤ 2 * e x - e x ^ 2 at h1
    nlinarith
  rw [integral_add (i1.const_mul _) (integrable_const _), integral_const_mul] at this
  simp only [integral_const, probReal_univ, one_smul] at this
  change C q μ p π ≤ (2 - 2 * m) * m + m ^ 2 at this
  linarith

end Full
