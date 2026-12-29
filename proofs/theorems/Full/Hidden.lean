import Full.Strat

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem meas_eval {Y A : Type*} [MeasurableSpace Y] [MeasurableSpace A] {n : ℕ}
    {f : Y → Fin n → A} (hf : Measurable f) {i : Y → Fin n} (hi : Measurable i) :
    Measurable fun y => f y (i y) := by
  have : Measurable fun q : (Fin n → A) × Fin n => q.1 q.2 :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact this.comp (hf.prodMk hi)

namespace Audit
variable {R A : Type} [MeasurableSpace R] [MeasurableSpace A] {n k : ℕ} (𝒜 : Audit R A n k)

theorem replies_meas : ∀ (j : ℕ) (h : j ≤ k),
    Measurable fun y : 𝒜.Seed × (Fin n → R) × (Fin n → A) => 𝒜.replies y.1 y.2.1 y.2.2 j h
  | 0, _ => measurable_const
  | j+1, h => by
    have ih := replies_meas j (Nat.le_of_succ_le h)
    refine Measurable.of_eval fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [replies, Fin.snoc_last]
      exact meas_eval (measurable_snd.comp measurable_snd) ((𝒜.ask_meas j h).comp
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ih)))
    · simp only [replies, Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp ih

theorem run_meas :
    Measurable fun y : 𝒜.Seed × (Fin n → R) × (Fin n → A) => 𝒜.run y.1 y.2.1 y.2.2 :=
  𝒜.out_meas.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (𝒜.replies_meas k le_rfl)))

def asked (s : 𝒜.Seed) (w : Fin n → R) (a : Fin n → A) (j : Fin k) : Fin n :=
  𝒜.ask j j.2 (s, w, 𝒜.replies s w a j j.2.le)

-- Agreement on the records queried under b suffices, even when later queries are adaptive.
theorem replies_congr (s : 𝒜.Seed) (w : Fin n → R) {a b : Fin n → A}
    (h : ∀ j, a (𝒜.asked s w b j) = b (𝒜.asked s w b j)) :
    ∀ (j : ℕ) (hj : j ≤ k), 𝒜.replies s w a j hj = 𝒜.replies s w b j hj
  | 0, _ => rfl
  | j+1, hj => by
    have ih := replies_congr s w h j (Nat.le_of_succ_le hj)
    simp only [replies]
    rw [ih]
    exact congrArg _ (h ⟨j, hj⟩)

theorem run_congr (s : 𝒜.Seed) (w : Fin n → R) {a b : Fin n → A}
    (h : ∀ j, a (𝒜.asked s w b j) = b (𝒜.asked s w b j)) : 𝒜.run s w a = 𝒜.run s w b := by
  unfold run; rw [𝒜.replies_congr s w h]

end Audit

theorem lintegral_pi_prod {E : Type*} [MeasurableSpace E] (m : Measure E) [SigmaFinite m] :
    ∀ {n : ℕ} {f : Fin n → E → ℝ≥0∞} (_ : ∀ i, Measurable (f i)),
      ∫⁻ w, ∏ i, f i (w i) ∂(Measure.pi fun _ : Fin n => m) = ∏ i, ∫⁻ x, f i x ∂m
  | 0, _, _ => by simp
  | n+1, f, hf => by
    have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) 0).symm
    have hmm : Measurable fun w : Fin (n+1) → E => ∏ i, f i (w i) :=
      Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [← e.lintegral_comp hmm]
    have : ∀ y : E × (Fin n → E),
        ∏ i, f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) 0).symm y i)
        = f 0 y.1 * ∏ i : Fin n, f i.succ (y.2 i) := by
      intro y
      rw [Fin.prod_univ_succ]; rfl
    refine (lintegral_congr this).trans ?_
    have hm : Measurable fun v : Fin n → E => ∏ i : Fin n, f i.succ (v i) :=
      Finset.measurable_fun_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)
    rw [Fin.prod_univ_succ, ← lintegral_pi_prod m (f := fun i => f i.succ) fun i => hf _]
    exact lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable

theorem pi_withDensity {n : ℕ} {E : Type*} [MeasurableSpace E] (m : Measure E) [SigmaFinite m]
    {f : E → ℝ≥0∞} (hf : Measurable f) [SigmaFinite (m.withDensity f)] :
    Measure.pi (fun _ : Fin n => m.withDensity f)
      = (Measure.pi fun _ : Fin n => m).withDensity fun w => ∏ i, f (w i) := by
  refine (Measure.pi_eq fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have : ∀ w : Fin n → E, (Set.univ.pi s).indicator (fun w => ∏ i, f (w i)) w
      = ∏ i, (s i).indicator f (w i) := by
    intro w
    by_cases h : w ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (h i trivial) _).symm
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_univ_pi, not_forall] at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [this]
  rw [lintegral_pi_prod m fun i => hf.indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

section mixture
variable {𝒳 Ω A U : Type} [MeasurableSpace 𝒳] [Fintype Ω] [MeasurableSpace Ω]
  [DiscreteMeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace U] {n k N : ℕ}

instance dens_sigma (κ : Measure 𝒳) [SigmaFinite κ] (z : 𝒳 → Ω → ℝ) :
    SigmaFinite (dens κ fun x w => ENNReal.ofReal (z x w)) := by
  unfold dens; exact SigmaFinite.withDensity_ofReal _

theorem pr_dens (𝒜 : Audit (𝒳 × Ω) A n k) (κ : Measure 𝒳) [SigmaFinite κ] {z : 𝒳 → Ω → ℝ}
    (hz : ∀ w, Measurable fun x => z x w) {φ : 𝒳 → A} (hφ : Measurable φ) {E : Set ℝ}
    (hE : MeasurableSet E) (Good : Set (Fin n → 𝒳 × Ω)) (hG : MeasurableSet Good) :
    (𝒜.ζ.prod (Measure.pi fun _ : Fin n => dens κ fun x w => ENNReal.ofReal (z x w)))
      {y | 𝒜.run y.1 y.2 (fun i => φ (y.2 i).1) ∈ E ∧ y.2 ∈ Good}
    = ∫⁻ y, (∏ i, ENNReal.ofReal (z (y.2 i).1 (y.2 i).2)) *
        {y : 𝒜.Seed × (Fin n → 𝒳 × Ω) | 𝒜.run y.1 y.2 (fun i => φ (y.2 i).1) ∈ E ∧
          y.2 ∈ Good}.indicator 1 y
        ∂(𝒜.ζ.prod (Measure.pi fun _ : Fin n => κ.prod Measure.count)) := by
  have mz : Measurable fun y : 𝒳 × Ω => ENNReal.ofReal (z y.1 y.2) :=
    (meas_uncurry hz).ennreal_ofReal
  have mS : MeasurableSet {y : 𝒜.Seed × (Fin n → 𝒳 × Ω) |
      𝒜.run y.1 y.2 (fun i => φ (y.2 i).1) ∈ E ∧ y.2 ∈ Good} := by
    refine MeasurableSet.inter (s₁ := {y : 𝒜.Seed × (Fin n → 𝒳 × Ω) |
      𝒜.run y.1 y.2 (fun i => φ (y.2 i).1) ∈ E}) ?_ (measurable_snd hG)
    refine (𝒜.run_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk ?_))) hE
    exact Measurable.of_eval fun i => hφ.comp (measurable_fst.comp
      ((measurable_pi_apply i).comp measurable_snd))
  have mI : Measurable ({y : 𝒜.Seed × (Fin n → 𝒳 × Ω) |
      𝒜.run y.1 y.2 (fun i => φ (y.2 i).1) ∈ E ∧ y.2 ∈ Good}.indicator
        (1 : 𝒜.Seed × (Fin n → 𝒳 × Ω) → ℝ≥0∞)) := measurable_one.indicator mS
  have mp : Measurable fun w : Fin n → 𝒳 × Ω => ∏ i, ENNReal.ofReal (z (w i).1 (w i).2) :=
    Finset.measurable_fun_prod _ fun i _ => mz.comp (measurable_pi_apply i)
  have : SigmaFinite ((κ.prod Measure.count).withDensity
      fun y : 𝒳 × Ω => ENNReal.ofReal (z y.1 y.2)) := dens_sigma κ z
  unfold dens
  rw [pi_withDensity _ mz, ← lintegral_indicator_one mS]
  have : SFinite ((Measure.pi fun _ : Fin n => κ.prod Measure.count).withDensity
      fun w : Fin n → 𝒳 × Ω => ∏ i, ENNReal.ofReal (z (w i).1 (w i).2)) := inferInstance
  rw [lintegral_prod _ mI.aemeasurable]
  refine Eq.trans ?_ (lintegral_prod _ (((mp.comp measurable_snd).mul mI).aemeasurable)).symm
  refine lintegral_congr fun s => ?_
  exact lintegral_withDensity_eq_lintegral_mul _ mp (mI.comp measurable_prodMk_left)

def Good (F : Set 𝒳) (cell : 𝒳 → Fin N) : Set (Fin n → 𝒳 × Ω) :=
  {w | ∀ i j, i ≠ j → (w i).1 ∉ F → (w j).1 ∉ F → cell (w i).1 ≠ cell (w j).1}

omit [Fintype Ω] [DiscreteMeasurableSpace Ω] in
theorem good_meas {F : Set 𝒳} (hF : MeasurableSet F) {cell : 𝒳 → Fin N} (hc : Measurable cell) :
    MeasurableSet (Good F cell : Set (Fin n → 𝒳 × Ω)) := by
  have e : (Good F cell : Set (Fin n → 𝒳 × Ω)) = ⋂ i, ⋂ j, {w | i ≠ j → (w i).1 ∉ F →
      (w j).1 ∉ F → cell (w i).1 ≠ cell (w j).1} := by
    ext w; simp [Good]
  rw [e]
  refine .iInter fun i => .iInter fun j => ?_
  have m : ∀ i : Fin n, Measurable fun w : Fin n → 𝒳 × Ω => (w i).1 := fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  refine MeasurableSet.imp (.const _) (MeasurableSet.imp (m i hF.compl) (MeasurableSet.imp
    (m j hF.compl) ?_))
  exact (measurableSet_eq_fun (hc.comp (m i)) (hc.comp (m j))).compl

theorem hidden_mixture (𝒜 : Audit (𝒳 × Ω) A n k) (κ : Measure 𝒳) [SigmaFinite κ]
    (τ : Measure U) [IsProbabilityMeasure τ] {cell : 𝒳 → Fin N} (hcell : Measurable cell)
    {F : Set 𝒳} (hF : MeasurableSet F) {ζ : 𝒳 → U → Ω → ℝ}
    (hζ : ∀ w, Measurable fun y : 𝒳 × U => ζ y.1 y.2 w) {ϖ : 𝒳 → U → A}
    (hϖ : Measurable fun y : 𝒳 × U => ϖ y.1 y.2) {z : 𝒳 → Ω → ℝ}
    (hz : ∀ w, Measurable fun x => z x w) {ϖ₀ : 𝒳 → A} (hϖ₀ : Measurable ϖ₀)
    {G : Set U} (hG : MeasurableSet G)
    (avg : ∀ x w, ∫⁻ u, ENNReal.ofReal (ζ x u w) ∂τ = ENNReal.ofReal (z x w))
    (keep : ∀ x, ∀ u ∈ G, (∀ w, ζ x u w = z x w) ∧ ϖ x u = ϖ₀ x)
    (frozen : ∀ x ∈ F, ∀ u, (∀ w, ζ x u w = z x w) ∧ ϖ x u = ϖ₀ x)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (τ G) ^ k * (𝒜.ζ.prod (Measure.pi fun _ : Fin n => dens κ fun x w => ENNReal.ofReal (z x w)))
      {y | 𝒜.run y.1 y.2 (fun i => ϖ₀ (y.2 i).1) ∈ E ∧ y.2 ∈ Good F cell}
    ≤ ∫⁻ a : Fin N → U, 𝒜.pr (dens κ fun x w => ENNReal.ofReal (ζ x (a (cell x)) w))
        (fun y => ϖ y.1 (a (cell y.1))) E ∂(Measure.pi fun _ => τ) := by
  classical
  have mcell : ∀ a : Fin N → U, Measurable fun x => a (cell x) := fun a =>
    (measurable_of_countable a).comp hcell
  have mz : ∀ (a : Fin N → U) w, Measurable fun x => ζ x (a (cell x)) w := fun a w =>
    (hζ w).comp (measurable_id.prodMk (mcell a))
  have mϖ : ∀ a : Fin N → U, Measurable fun x => ϖ x (a (cell x)) := fun a =>
    hϖ.comp (measurable_id.prodMk (mcell a))
  have r1 : ∀ a : Fin N → U, 𝒜.pr (dens κ fun x w => ENNReal.ofReal (ζ x (a (cell x)) w))
        (fun y => ϖ y.1 (a (cell y.1))) E
      = ∫⁻ y, (∏ i, ENNReal.ofReal (ζ (y.2 i).1 (a (cell (y.2 i).1)) (y.2 i).2)) *
        {y : 𝒜.Seed × (Fin n → 𝒳 × Ω) |
          𝒜.run y.1 y.2 (fun i => ϖ (y.2 i).1 (a (cell (y.2 i).1))) ∈ E ∧
          y.2 ∈ (Set.univ : Set (Fin n → 𝒳 × Ω))}.indicator 1 y
        ∂(𝒜.ζ.prod (Measure.pi fun _ : Fin n => κ.prod Measure.count)) := by
    intro a
    rw [← pr_dens 𝒜 κ (mz a) (mϖ a) hE _ .univ]
    simp [Audit.pr]
  simp_rw [r1]
  rw [pr_dens 𝒜 κ hz hϖ₀ hE _ (good_meas hF hcell)]

  have mx : ∀ i : Fin n, Measurable fun q : (Fin N → U) × (𝒜.Seed × (Fin n → 𝒳 × Ω)) =>
      (q.2.2 i).1 := fun i => measurable_fst.comp ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_snd))
  have mw : ∀ i : Fin n, Measurable fun q : (Fin N → U) × (𝒜.Seed × (Fin n → 𝒳 × Ω)) =>
      (q.2.2 i).2 := fun i => measurable_snd.comp ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_snd))
  have mu : ∀ i : Fin n, Measurable fun q : (Fin N → U) × (𝒜.Seed × (Fin n → 𝒳 × Ω)) =>
      q.1 (cell (q.2.2 i).1) := fun i => meas_eval measurable_fst (hcell.comp (mx i))
  have mζ : Measurable fun y : (𝒳 × U) × Ω => ζ y.1.1 y.1.2 y.2 :=
    meas_uncurry (𝒳 := 𝒳 × U) (f := fun y w => ζ y.1 y.2 w) hζ
  have mJ : Measurable fun q : (Fin N → U) × (𝒜.Seed × (Fin n → 𝒳 × Ω)) =>
      (∏ i, ENNReal.ofReal (ζ (q.2.2 i).1 (q.1 (cell (q.2.2 i).1)) (q.2.2 i).2)) *
        {y : 𝒜.Seed × (Fin n → 𝒳 × Ω) |
          𝒜.run y.1 y.2 (fun i => ϖ (y.2 i).1 (q.1 (cell (y.2 i).1))) ∈ E ∧
          y.2 ∈ (Set.univ : Set (Fin n → 𝒳 × Ω))}.indicator
          (1 : 𝒜.Seed × (Fin n → 𝒳 × Ω) → ℝ≥0∞) q.2 := by
    refine (Finset.measurable_fun_prod _ fun i _ =>
      (mζ.comp (((mx i).prodMk (mu i)).prodMk (mw i))).ennreal_ofReal).mul ?_
    have hs : MeasurableSet {q : (Fin N → U) × (𝒜.Seed × (Fin n → 𝒳 × Ω)) |
        𝒜.run q.2.1 q.2.2 (fun i => ϖ (q.2.2 i).1 (q.1 (cell (q.2.2 i).1))) ∈ E} := by
      refine (𝒜.run_meas.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk ?_))) hE
      exact Measurable.of_eval fun i => hϖ.comp ((mx i).prodMk (mu i))
    have : Measurable ({q : (Fin N → U) × (𝒜.Seed × (Fin n → 𝒳 × Ω)) |
        𝒜.run q.2.1 q.2.2 (fun i => ϖ (q.2.2 i).1 (q.1 (cell (q.2.2 i).1))) ∈ E}.indicator
        (1 : (Fin N → U) × (𝒜.Seed × (Fin n → 𝒳 × Ω)) → ℝ≥0∞)) := measurable_one.indicator hs
    convert this using 1
    funext q; simp [Set.indicator]
  rw [lintegral_lintegral_swap mJ.aemeasurable, ← lintegral_const_mul' _ _ (by
    exact ENNReal.pow_ne_top (measure_ne_top _ _))]
  refine lintegral_mono fun y => ?_
  obtain ⟨s, w⟩ := y
  beta_reduce
  by_cases hy : (s, w) ∈ {y : 𝒜.Seed × (Fin n → 𝒳 × Ω) |
      𝒜.run y.1 y.2 (fun i => ϖ₀ (y.2 i).1) ∈ E ∧ y.2 ∈ Good F cell}
  swap
  · rw [Set.indicator_of_notMem hy]; simp
  rw [Set.indicator_of_mem hy]
  obtain ⟨hrun, hgood⟩ := hy
  simp only at hrun hgood

  set Q : Finset (Fin n) := Finset.univ.image (𝒜.asked s w fun i => ϖ₀ (w i).1) with hQ
  have cQ : Q.card ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
      (f := 𝒜.asked s w fun i => ϖ₀ (w i).1)
    simpa using this
  let I := {i : Fin n // (w i).1 ∉ F}
  let H : I → U → ℝ≥0∞ := fun i u => if i.1 ∈ Q then G.indicator (fun _ =>
    ENNReal.ofReal (z (w i).1 (w i).2)) u else ENNReal.ofReal (ζ (w i).1 u (w i).2)
  have mH : ∀ i, Measurable (H i) := by
    intro i
    by_cases h : i.1 ∈ Q
    · simp only [H, h, ite_true]; exact measurable_const.indicator hG
    · simp only [H, h, ite_false]
      exact ((hζ _).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have inj : Function.Injective fun i : I => cell (w i.1).1 := by
    intro i j hij
    by_contra hne
    exact hgood i.1 j.1 (fun h => hne (Subtype.ext h)) i.2 j.2 hij
  have ind : iIndepFun (fun (i : I) (a : Fin N → U) => H i (a (cell (w i.1).1)))
      (Measure.pi fun _ : Fin N => τ) := by
    have h0 : iIndepFun (fun (c : Fin N) (a : Fin N → U) => a c) (Measure.pi fun _ : Fin N => τ) :=
      iIndepFun_pi (X := fun _ u => u) fun _ => aemeasurable_id
    exact (h0.precomp inj).comp H mH
  have val : ∀ i : I, ∫⁻ a : Fin N → U, H i (a (cell (w i.1).1)) ∂(Measure.pi fun _ => τ)
      = (if i.1 ∈ Q then τ G else 1) * ENNReal.ofReal (z (w i).1 (w i).2) := by
    intro i
    rw [(measurePreserving_eval (fun _ : Fin N => τ) (cell (w i.1).1)).lintegral_comp (mH i)]
    by_cases h : i.1 ∈ Q
    · simp only [H, h, ite_true]
      rw [lintegral_indicator hG, setLIntegral_const, mul_comm]
    · simp only [H, h, ite_false, one_mul]; exact avg _ _
  have split : ∀ g : Fin n → ℝ≥0∞, ∏ i, g i
      = (∏ i : {i : Fin n // (w i).1 ∈ F}, g i) * ∏ i : I, g i := by
    intro g
    rw [← Finset.prod_mul_prod_compl (Finset.univ.filter fun i => (w i).1 ∈ F) g]
    congr 1
    · exact (Finset.prod_subtype _ (by simp) g)
    · exact (Finset.prod_subtype _ (by simp) g)
  calc (τ G) ^ k * ((∏ i, ENNReal.ofReal (z (w i).1 (w i).2)) * (1 : 𝒜.Seed × (Fin n → 𝒳 × Ω) → ℝ≥0∞) (s, w))
      ≤ (∏ i : {i : Fin n // (w i).1 ∈ F}, ENNReal.ofReal (z (w i.1).1 (w i.1).2)) *
        ∏ i : I, ((if i.1 ∈ Q then τ G else 1) * ENNReal.ofReal (z (w i).1 (w i).2)) := by
        rw [split fun i => ENNReal.ofReal (z (w i).1 (w i).2), Finset.prod_mul_distrib]
        have b1 : (τ G) ^ k ≤ ∏ i : I, (if i.1 ∈ Q then τ G else 1) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          refine pow_le_pow_right_of_le_one prob_le_one (le_trans ?_ cQ)
          refine Finset.card_le_card_of_injOn (fun i => i.1) (fun i hi => ?_)
            (fun i _ j _ h => Subtype.ext h)
          simpa using hi
        simp only [Pi.one_apply, mul_one]
        calc _ = (∏ i : {i : Fin n // (w i).1 ∈ F}, ENNReal.ofReal (z (w i.1).1 (w i.1).2)) *
              ((τ G) ^ k * ∏ i : I, ENNReal.ofReal (z (w i.1).1 (w i.1).2)) := by ring
          _ ≤ _ := by gcongr
    _ = (∏ i : {i : Fin n // (w i).1 ∈ F}, ENNReal.ofReal (z (w i.1).1 (w i.1).2)) *
        ∫⁻ a : Fin N → U, ∏ i : I, H i (a (cell (w i.1).1)) ∂(Measure.pi fun _ => τ) := by
        rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ ind fun i =>
          (mH i).comp (measurable_pi_apply _)]
        congr 1
        exact Finset.prod_congr rfl fun i _ => (val i).symm
    _ = ∫⁻ a : Fin N → U, (∏ i : {i : Fin n // (w i).1 ∈ F},
          ENNReal.ofReal (z (w i.1).1 (w i.1).2)) * ∏ i : I, H i (a (cell (w i.1).1))
          ∂(Measure.pi fun _ => τ) := by
        rw [lintegral_const_mul]
        exact Finset.measurable_fun_prod _ fun i _ => (mH i).comp (measurable_pi_apply _)
    _ ≤ _ := by
        refine lintegral_mono fun a => ?_
        beta_reduce
        by_cases hk : ∀ i : I, i.1 ∈ Q → a (cell (w i.1).1) ∈ G
        · have same : ∀ i ∈ Q, ϖ (w i).1 (a (cell (w i).1)) = ϖ₀ (w i).1 := by
            intro i hi
            by_cases hf : (w i).1 ∈ F
            · exact (frozen _ hf _).2
            · exact (keep _ _ (hk ⟨i, hf⟩ hi)).2
          have er : 𝒜.run s w (fun i => ϖ (w i).1 (a (cell (w i).1)))
              = 𝒜.run s w fun i => ϖ₀ (w i).1 :=
            𝒜.run_congr s w fun j => same _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          rw [Set.indicator_of_mem (by exact ⟨by simpa [er] using hrun, trivial⟩)]
          rw [split fun i => ENNReal.ofReal (ζ (w i).1 (a (cell (w i).1)) (w i).2)]
          simp only [Pi.one_apply, mul_one]
          refine mul_le_mul' (le_of_eq (Finset.prod_congr rfl fun i _ => by
            rw [(frozen _ i.2 _).1])) (Finset.prod_le_prod fun i _ => ?_)
          by_cases h : i.1 ∈ Q
          · simp only [H, h, ite_true]
            rw [Set.indicator_of_mem (hk i h), (keep _ _ (hk i h)).1]
          · simp only [H, h, ite_false]; exact le_rfl
        · push Not at hk
          obtain ⟨i, hi, hn⟩ := hk
          have : ∏ i : I, H i (a (cell (w i.1).1)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [H, hi, hn])
          rw [this, mul_zero]; exact zero_le

end mixture
end Full
