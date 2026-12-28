import Full.Cells

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 U : Type} [MeasurableSpace 𝒳] [MeasurableSpace U] {T : Tree} {n k : ℕ}

theorem pr_Ioi_le {R A : Type} [MeasurableSpace R] [MeasurableSpace A] (𝒜 : Audit R A n k)
    (P : Measure R) (φ : R → A) {v : ℝ} {c b : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ v' > v, c * 𝒜.pr P φ {l | v' < l} ≤ b) : c * 𝒜.pr P φ {l | v < l} ≤ b := by
  obtain ⟨u, ua, ul, ut⟩ := exists_seq_strictAnti_tendsto v
  have e : {y : 𝒜.Seed × (Fin n → R) | 𝒜.run y.1 y.2 (fun i => φ (y.2 i)) ∈ {l | v < l}}
      = ⋃ j, {y | 𝒜.run y.1 y.2 (fun i => φ (y.2 i)) ∈ {l | u j < l}} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hy => (ut.eventually (gt_mem_nhds hy)).exists, fun ⟨j, hj⟩ => (ul j).trans hj⟩
  have mono : Monotone fun j => {y : 𝒜.Seed × (Fin n → R) |
      𝒜.run y.1 y.2 (fun i => φ (y.2 i)) ∈ {l | u j < l}} := fun i j hij y hy =>
    (ua.antitone hij).trans_lt hy
  have t := tendsto_measure_iUnion_atTop (μ := 𝒜.ζ.prod (Measure.pi fun _ : Fin n => P)) mono
  rw [← e] at t
  exact le_of_tendsto (ENNReal.Tendsto.const_mul t (Or.inr hc)) (.of_forall fun j => h _ (ul j))

theorem audit_pr_le_one {R A : Type} [MeasurableSpace R] [MeasurableSpace A] (𝒜 : Audit R A n k)
    (P : Measure R) [IsProbabilityMeasure P] (φ : R → A) (E : Set ℝ) : 𝒜.pr P φ E ≤ 1 :=
  prob_le_one

theorem audit_pr_mono {R A : Type} [MeasurableSpace R] [MeasurableSpace A] (𝒜 : Audit R A n k)
    (P : Measure R) (φ : R → A) {E E' : Set ℝ} (h : E ⊆ E') : 𝒜.pr P φ E ≤ 𝒜.pr P φ E' :=
  measure_mono fun _ hy => h hy

theorem audit_pr_smul {R A : Type} [MeasurableSpace R] [MeasurableSpace A] (𝒜 : Audit R A n k)
    (P : Measure R) [IsProbabilityMeasure P] (φ : R → A) (E : Set ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    𝒜.pr (c • P) φ E = c ^ n * 𝒜.pr P φ E := by
  have hf : IsFiniteMeasure (c • P) := P.smul_finite hc
  have : (Measure.pi fun _ : Fin n => c • P) = c ^ n • Measure.pi fun _ : Fin n => P := by
    refine Measure.pi_eq fun s hs => ?_
    simp [Measure.pi_pi, Finset.prod_mul_distrib]
  unfold Audit.pr
  rw [this, Measure.prod_smul_right]; rfl

structure Local (𝒳 U : Type) [MeasurableSpace 𝒳] [MeasurableSpace U] (T : Tree) where

  s : 𝒳 → U → ℝ

  p : 𝒳 → U → Tab T

  π : 𝒳 → U → Tab T
  ms : Measurable fun y : 𝒳 × U => s y.1 y.2
  mp : Measurable fun y : 𝒳 × U => p y.1 y.2
  mπ : Measurable fun y : 𝒳 × U => π y.1 y.2
  s0 : ∀ x u, 0 ≤ s x u
  hp : ∀ x u, Rows false T (p x u)
  hπ : ∀ x u, Rows true T (π x u)

namespace Local
variable (L : Local 𝒳 U T)

def ζ (x : 𝒳) (u : U) (w : Path T) : ℝ := L.s x u * mass (L.p x u) (L.π x u) w

theorem ζ_meas (w : Path T) : Measurable fun y : 𝒳 × U => L.ζ y.1 y.2 w :=
  L.ms.mul ((mass_meas w).comp (L.mp.prodMk L.mπ))

def dyn (f : 𝒳 → U) (hf : Measurable f) : Dyn 𝒳 T :=
  ⟨fun x => L.p x (f x), L.mp.comp (measurable_id.prodMk hf), fun x => L.hp x _⟩

def pol (f : 𝒳 → U) (hf : Measurable f) : Pol 𝒳 T :=
  ⟨fun x => L.π x (f x), L.mπ.comp (measurable_id.prodMk hf), fun x => L.hπ x _⟩

def Z (κ : Measure 𝒳) (f : 𝒳 → U) : ℝ := ∫ x, L.s x (f x) ∂κ

def start (κ : Measure 𝒳) (f : 𝒳 → U) : Measure 𝒳 :=
  ENNReal.ofReal (L.Z κ f)⁻¹ • κ.withDensity fun x => ENNReal.ofReal (L.s x (f x))

theorem start_prob (κ : Measure 𝒳) (f : 𝒳 → U) (hi : Integrable (fun x => L.s x (f x)) κ)
    (hZ : 0 < L.Z κ f) : IsProbabilityMeasure (L.start κ f) := by
  constructor
  rw [start, smul_apply, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => L.s0 x _), smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hZ.le)]
  change ENNReal.ofReal ((L.Z κ f)⁻¹ * L.Z κ f) = 1
  rw [inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

theorem dens_eq (κ : Measure 𝒳) [SigmaFinite κ] {f : 𝒳 → U} (hf : Measurable f)
    (hZ : 0 < L.Z κ f) :
    (dens κ fun x w => ENNReal.ofReal (L.ζ x (f x) w))
      = ENNReal.ofReal (L.Z κ f) • law (L.start κ f) (L.dyn f hf) (L.pol f hf) := by
  have m1 : Measurable fun x => ENNReal.ofReal (L.s x (f x)) :=
    (L.ms.comp (measurable_id.prodMk hf)).ennreal_ofReal
  have m2 : Measurable fun y : 𝒳 × Path T => ENNReal.ofReal
      (mass ((L.dyn f hf).tab y.1) ((L.pol f hf).tab y.1) y.2) :=
    meas_uncurry (f := fun x w => ENNReal.ofReal
      (mass ((L.dyn f hf).tab x) ((L.pol f hf).tab x) w)) fun w =>
      (Rule.mass_meas _ _ w).ennreal_ofReal
  unfold law start dens
  rw [Measure.prod_smul_left, withDensity_smul_measure, smul_smul,
    ← ENNReal.ofReal_mul hZ.le, mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one, one_smul,
    prod_withDensity_left m1]
  refine Eq.trans ?_ (withDensity_mul (κ.prod Measure.count) (m1.comp measurable_fst) m2)
  congr 1
  funext y
  exact ENNReal.ofReal_mul (L.s0 _ _)

theorem dens_mass (κ : Measure 𝒳) [SigmaFinite κ] {f : 𝒳 → U} (hf : Measurable f)
    (hi : Integrable (fun x => L.s x (f x)) κ) :
    (dens κ fun x w => ENNReal.ofReal (L.ζ x (f x) w)) Set.univ = ENNReal.ofReal (L.Z κ f) := by
  have mz : ∀ w, Measurable fun x => ENNReal.ofReal (L.ζ x (f x) w) := fun w =>
    ((L.ζ_meas w).comp (measurable_id.prodMk hf)).ennreal_ofReal
  rw [dens_univ κ mz, Z, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => L.s0 x _)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun w => L.ζ x (f x) w) fun w _ =>
    mul_nonneg (L.s0 _ _) (mass_nonneg (L.hp _ _) (L.hπ _ _) w)]
  unfold ζ
  rw [← Finset.mul_sum, mass_sum _ _ _ (L.hp _ _) (L.hπ _ _), mul_one]

end Local

theorem audit_pr_le_mass {R A : Type} [MeasurableSpace R] [MeasurableSpace A] (𝒜 : Audit R A n k)
    (P : Measure R) [SigmaFinite P] (φ : R → A) (E : Set ℝ) : 𝒜.pr P φ E ≤ (P Set.univ) ^ n := by
  refine (measure_mono (Set.subset_univ _)).trans ?_
  rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.pi_univ]
  simp

theorem transfer [StandardBorelSpace 𝒳] (𝒜 : RunAudit 𝒳 T n k) (κ : Measure 𝒳)
    [SigmaFinite κ] (τ : Measure U) [IsProbabilityMeasure τ] {F : Set 𝒳} (hF : MeasurableSet F)
    (na : ∀ x, x ∉ F → κ {x} = 0) (L : Local 𝒳 U T) {h : 𝒳 → ℝ} (mh : Measurable h)
    (hh : Integrable h κ) (sh : ∀ x u, L.s x u ≤ h x)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {p : Dyn 𝒳 T} {π : Pol 𝒳 T} {s₀ : 𝒳 → ℝ}
    (ms₀ : Measurable s₀) (s₀0 : ∀ x, 0 ≤ s₀ x) (hμ : μ = κ.withDensity fun x => ENNReal.ofReal (s₀ x))
    {G : Set U} (hG : MeasurableSet G)
    (avg : ∀ x w, ∫ u, L.ζ x u w ∂τ = s₀ x * mass (p.tab x) (π.tab x) w)
    (keep : ∀ x, ∀ u ∈ G, L.s x u = s₀ x ∧ L.p x u = p.tab x ∧ L.π x u = π.tab x)
    (frozen : ∀ x ∈ F, ∀ u, L.s x u = s₀ x ∧ L.p x u = p.tab x ∧ L.π x u = π.tab x)
    {g : 𝒳 → U → ℝ} (mg : Measurable fun y : 𝒳 × U => g y.1 y.2) (gh : ∀ x u, |g x u| ≤ h x)
    (gF : ∀ x ∈ F, ∀ u u', g x u = g x u')
    {v α : ℝ} (hv : ∫ x, ∫ u, g x u ∂τ ∂κ < v)
    (honest : ∀ (f : 𝒳 → U) (hf : Measurable f), 0 < L.Z κ f → ∃ W,
      𝒜.pr (L.start κ f) (L.dyn f hf) (L.pol f hf) {l | W < l} ≤ ENNReal.ofReal α ∧
      W ≤ ∫ x, g x (f x) ∂κ + |L.Z κ f - 1|) :
    (τ G) ^ k * 𝒜.pr μ p π {l | v < l} ≤ ENNReal.ofReal α := by
  classical
  have hP : IsProbabilityMeasure (law μ p π) := inferInstance
  have hf0 : ∀ {N : ℕ} {cell : 𝒳 → Fin N}, Measurable cell → ∀ a : Fin N → U,
      Measurable fun x => a (cell x) := fun hc a => (measurable_of_countable a).comp hc

  have es : ∀ x, ∫ u, L.s x u ∂τ = s₀ x := by
    intro x
    have i1 : ∀ w, Integrable (fun u => L.ζ x u w) τ := fun w => by
      refine Integrable.of_bound ((L.ζ_meas w).comp measurable_prodMk_left).aestronglyMeasurable
        (h x) (.of_forall fun u => ?_)
      have m0 := mass_nonneg (L.hp x u) (L.hπ x u) w
      have m1 : mass (L.p x u) (L.π x u) w ≤ 1 :=
        mul_le_one' (fac_le_one _ _ _ (L.hp x u) w) (fac_nonneg _ _ _ (L.hπ x u) w)
          (fac_le_one _ _ _ (L.hπ x u) w)
      change ‖L.s x u * _‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (L.s0 x u) m0)]
      exact (mul_le_of_le_one_right (L.s0 x u) m1).trans (sh x u)
    calc ∫ u, L.s x u ∂τ = ∫ u, ∑ w, L.ζ x u w ∂τ := by
          refine integral_congr_ae (.of_forall fun u => ?_)
          simp only [Local.ζ]
          rw [← Finset.mul_sum, mass_sum _ _ _ (L.hp x u) (L.hπ x u), mul_one]
      _ = ∑ w, s₀ x * mass (p.tab x) (π.tab x) w := by
          rw [integral_finsetSum _ fun w _ => i1 w]
          exact Finset.sum_congr rfl fun w _ => avg x w
      _ = s₀ x := by rw [← Finset.mul_sum, mass_sum _ _ _ (p.rows x) (π.rows x), mul_one]
  have h0 : ∀ x, 0 ≤ h x := fun x => by
    obtain ⟨u⟩ : Nonempty U := by
      by_contra hn; rw [not_nonempty_iff] at hn
      have := measure_univ (μ := τ); simp [Set.univ_eq_empty_iff.2 hn] at this
    exact (L.s0 x u).trans (sh x u)
  have sabs : ∀ x u, |L.s x u| ≤ h x := fun x u => by rw [abs_of_nonneg (L.s0 x u)]; exact sh x u
  have s₀h : ∀ x, s₀ x ≤ h x := fun x => by
    rw [← es x]
    have : ∫ u, L.s x u ∂τ ≤ ∫ _, h x ∂τ :=
      integral_mono_of_nonneg (.of_forall fun u => L.s0 x u) (integrable_const _)
        (.of_forall fun u => sh x u)
    simpa using this
  have is₀ : Integrable s₀ κ := hh.mono' ms₀.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (s₀0 x)]; exact s₀h x)
  have one : ∫ x, ∫ u, L.s x u ∂τ ∂κ = 1 := by
    simp_rw [es]
    have : μ Set.univ = 1 := measure_univ
    rw [hμ, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal is₀ (.of_forall s₀0)] at this
    have h2 := congrArg ENNReal.toReal this
    rwa [ENNReal.toReal_ofReal (integral_nonneg s₀0), ENNReal.toReal_one] at h2

  have orig : law μ p π = dens κ fun x w =>
      ENNReal.ofReal (s₀ x * mass (p.tab x) (π.tab x) w) := by
    have m1 : Measurable fun x => ENNReal.ofReal (s₀ x) := ms₀.ennreal_ofReal
    have m2 : Measurable fun y : 𝒳 × Path T => ENNReal.ofReal (mass (p.tab y.1) (π.tab y.1) y.2) :=
      meas_uncurry (f := fun x w => ENNReal.ofReal (mass (p.tab x) (π.tab x) w)) fun w =>
        (Rule.mass_meas _ _ w).ennreal_ofReal
    unfold law dens
    rw [hμ, prod_withDensity_left m1]
    refine (withDensity_mul (κ.prod Measure.count) (m1.comp measurable_fst) m2).symm.trans ?_
    congr 1
    funext y
    exact (ENNReal.ofReal_mul (s₀0 _)).symm
  set M : ℝ := ∫ x, h x ∂κ with hM
  have M0 : 0 ≤ M := integral_nonneg h0
  set m : ℝ := ∫ x, ∫ u, g x u ∂τ ∂κ with hm

  have main : ∀ η : ℝ, 0 < η → η < 1 → m + 2 * η < v → ∀ δ : ℝ, 0 < δ →
      (τ G) ^ k * 𝒜.pr μ p π {l | v < l} ≤
        ENNReal.ofReal (1 + η) ^ n * ENNReal.ofReal α +
          ENNReal.ofReal M ^ n * (2 * ENNReal.ofReal (δ * M / η ^ 2)) +
          n * n * ENNReal.ofReal δ := by
    intro η hη hη1 hηv δ hδ
    let ms : Measure 𝒳 := (κ.restrict Fᶜ).withDensity fun x => ENNReal.ofReal (h x)
    have fin : IsFiniteMeasure ms := by
      constructor
      simp only [ms]
      rw [withDensity_apply _ .univ, Measure.restrict_univ]
      exact hh.integrableOn.lintegral_lt_top
    have nas : ∀ x, ms {x} = 0 := by
      intro x
      refine withDensity_absolutelyContinuous _ _ ?_
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      by_cases hx : x ∈ F
      · have : ({x} ∩ Fᶜ : Set 𝒳) = ∅ := by ext y; simp; rintro rfl; exact hx
        simp [this]
      · exact measure_mono_null Set.inter_subset_left (na x hx)
    obtain ⟨N, cell, hc, small⟩ := exists_cells ms nas (ENNReal.ofReal_pos.2 hδ)
    have mreg := reg_meas hF hc
    have small' : ∀ c, ∫⁻ x in reg F cell c, ENNReal.ofReal (h x) ∂κ ≤ ENNReal.ofReal δ := by
      intro c
      refine le_trans (le_of_eq ?_) (small c)
      simp only [ms]
      rw [withDensity_apply _ (hc (measurableSet_singleton c)),
        Measure.restrict_restrict (hc (measurableSet_singleton c))]
      congr 2
      ext x; simp only [reg, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_compl_iff]; tauto
    have smallR : ∀ c, ∫ x in reg F cell c, h x ∂κ ≤ δ := by
      intro c
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) mh.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hδ.le (small' c)
    have smallP : ∀ c, (law μ p π) (Prod.fst ⁻¹' reg F cell c) ≤ ENNReal.ofReal δ := by
      intro c
      have : (law μ p π) (Prod.fst ⁻¹' reg F cell c) = ∫⁻ x in reg F cell c, ENNReal.ofReal (s₀ x) ∂κ := by
        have mz : ∀ w, Measurable fun x => ENNReal.ofReal (s₀ x * mass (p.tab x) (π.tab x) w) :=
          fun w => (ms₀.mul (p.mass_meas π w)).ennreal_ofReal
        rw [orig, ← lintegral_indicator_one (measurable_fst (mreg c)),
          lintegral_dens κ mz
            (measurable_one.indicator (measurable_fst (mreg c))), ← lintegral_indicator (mreg c)]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ reg F cell c
        · rw [Set.indicator_of_mem hx]
          have : ∀ w : Path T, (Prod.fst ⁻¹' reg F cell c : Set (𝒳 × Path T)).indicator
              (1 : 𝒳 × Path T → ℝ≥0∞) (x, w) = 1 := fun w => Set.indicator_of_mem (by exact hx) _
          simp_rw [this, mul_one]
          rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (s₀0 x)
            (mass_nonneg (p.rows x) (π.rows x) w), ← Finset.mul_sum,
            mass_sum _ _ _ (p.rows x) (π.rows x), mul_one]
        · rw [Set.indicator_of_notMem hx]
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [Set.indicator_of_notMem (by exact hx), mul_zero]
      rw [this]
      exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (s₀h x)).trans (small' c)
    have rep := repeat_prob (n := n) (law μ p π) hF hc smallP

    have hE : MeasurableSet {l : ℝ | v < l} := measurableSet_Ioi
    have mix := hidden_mixture 𝒜 κ τ hc hF (ζ := L.ζ) L.ζ_meas (ϖ := L.π) L.mπ
      (z := fun x w => s₀ x * mass (p.tab x) (π.tab x) w)
      (fun w => ms₀.mul (p.mass_meas π w)) (ϖ₀ := π.tab) π.meas hG
      (fun x w => by
        rw [← avg x w]
        refine (ofReal_integral_eq_lintegral_ofReal (f := fun u => L.ζ x u w) ?_ (.of_forall fun u =>
          mul_nonneg (L.s0 x u) (mass_nonneg (L.hp x u) (L.hπ x u) w))).symm
        refine Integrable.of_bound ((L.ζ_meas w).comp measurable_prodMk_left).aestronglyMeasurable
          (h x) (.of_forall fun u => ?_)
        have m1 : mass (L.p x u) (L.π x u) w ≤ 1 :=
          mul_le_one' (fac_le_one _ _ _ (L.hp x u) w) (fac_nonneg _ _ _ (L.hπ x u) w)
            (fac_le_one _ _ _ (L.hπ x u) w)
        change ‖L.s x u * _‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (L.s0 x u) (mass_nonneg (L.hp x u) (L.hπ x u) w))]
        exact (mul_le_of_le_one_right (L.s0 x u) m1).trans (sh x u))
      (fun x u hu => ⟨fun w => by simp only [Local.ζ, keep x u hu], (keep x u hu).2.2⟩)
      (fun x hx u => ⟨fun w => by simp only [Local.ζ, frozen x hx u], (frozen x hx u).2.2⟩) hE
    rw [← orig] at mix
    have cZ := conc κ τ hc hF L.ms hh sabs
      (fun x hx u u' => (frozen x hx u).1.trans (frozen x hx u').1.symm) smallR
    have cg := conc κ τ hc hF mg hh gh gF smallR
    rw [one] at cZ
    let Bad : Set (Fin N → U) := {a | η ≤ |∫ x, L.s x (a (cell x)) ∂κ - 1|} ∪
      {a | η ≤ |∫ x, g x (a (cell x)) ∂κ - m|}
    have bad : (Measure.pi fun _ : Fin N => τ) Bad ≤ 2 * ENNReal.ofReal (δ * M / η ^ 2) := by
      refine (measure_union_le _ _).trans ?_
      rw [two_mul]
      refine add_le_add ?_ ?_
      · have := meas_ge_le_variance_div_sq cZ.1 hη
        rw [cZ.2.1] at this
        exact this.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact cZ.2.2))
      · have := meas_ge_le_variance_div_sq cg.1 hη
        rw [cg.2.1] at this
        exact this.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact cg.2.2))
    have point : ∀ a : Fin N → U, Audit.pr 𝒜 (dens κ fun x w => ENNReal.ofReal (L.ζ x (a (cell x)) w))
        (fun y => L.π y.1 (a (cell y.1))) {l | v < l} ≤
        ENNReal.ofReal (1 + η) ^ n * ENNReal.ofReal α +
          Bad.indicator (fun _ => ENNReal.ofReal M ^ n) a := by
      intro a
      have hfa := hf0 hc a
      have ia : Integrable (fun x => L.s x (a (cell x))) κ :=
        hh.mono' (L.ms.comp (measurable_id.prodMk hfa)).aestronglyMeasurable
          (.of_forall fun x => sabs x _)
      by_cases hb : a ∈ Bad
      · rw [Set.indicator_of_mem hb]
        refine le_add_of_nonneg_of_le zero_le ?_
        refine (audit_pr_le_mass 𝒜 _ _ _).trans ?_
        rw [L.dens_mass κ hfa ia]
        gcongr
        exact integral_mono ia hh fun x => sh x _
      · rw [Set.indicator_of_notMem hb, add_zero]
        simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hb
        have hZ : 0 < L.Z κ (fun x => a (cell x)) := by
          have := (abs_lt.1 hb.1).1
          change 0 < ∫ x, L.s x (a (cell x)) ∂κ; linarith
        obtain ⟨W, hW, hWv⟩ := honest _ hfa hZ
        have := L.start_prob κ _ ia hZ
        rw [L.dens_eq κ hfa hZ, audit_pr_smul 𝒜 _ _ _ ENNReal.ofReal_ne_top]
        have z1 : L.Z κ (fun x => a (cell x)) ≤ 1 + η := by
          have := (abs_lt.1 hb.1).2
          change ∫ x, L.s x (a (cell x)) ∂κ ≤ _; linarith
        have Wv : W < v := by
          have h1 : |L.Z κ (fun x => a (cell x)) - 1| < η := hb.1
          have h2 := (abs_lt.1 hb.2).2
          linarith
        refine mul_le_mul' (by gcongr) (le_trans ?_ hW)
        exact audit_pr_mono 𝒜 _ _ fun l hl => Wv.trans hl
    have mBad : NullMeasurableSet Bad (Measure.pi fun _ : Fin N => τ) := by
      refine NullMeasurableSet.union ?_ ?_
      · exact nullMeasurableSet_le aemeasurable_const
          ((cZ.1.aestronglyMeasurable.aemeasurable.sub_const _).abs)
      · exact nullMeasurableSet_le aemeasurable_const
          ((cg.1.aestronglyMeasurable.aemeasurable.sub_const _).abs)
    have up : ∫⁻ a : Fin N → U, Audit.pr 𝒜 (dens κ fun x w => ENNReal.ofReal (L.ζ x (a (cell x)) w))
        (fun y => L.π y.1 (a (cell y.1))) {l | v < l} ∂(Measure.pi fun _ => τ) ≤
        ENNReal.ofReal (1 + η) ^ n * ENNReal.ofReal α +
          ENNReal.ofReal M ^ n * (2 * ENNReal.ofReal (δ * M / η ^ 2)) := by
      refine (lintegral_mono point).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator₀ mBad, setLIntegral_const]
      gcongr
    have sp : 𝒜.pr μ p π {l | v < l} ≤
        (𝒜.ζ.prod (Measure.pi fun _ : Fin n => law μ p π))
          {y | 𝒜.run y.1 y.2 (fun i => π.tab (y.2 i).1) ∈ {l | v < l} ∧ y.2 ∈ Good F cell} +
        n * n * ENNReal.ofReal δ := by
      have e1 : (𝒜.ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) (Prod.snd ⁻¹' (Good F cell)ᶜ)
          ≤ n * n * ENNReal.ofReal δ := by
        rw [← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]; exact rep
      refine le_trans ?_ ((measure_union_le _ _).trans (add_le_add le_rfl e1))
      refine measure_mono fun y hy => ?_
      by_cases hg : y.2 ∈ Good F cell
      · exact Or.inl ⟨hy, hg⟩
      · exact Or.inr hg
    calc (τ G) ^ k * 𝒜.pr μ p π {l | v < l} ≤ _ := mul_le_mul_right sp _
      _ = _ := mul_add _ _ _
      _ ≤ _ := add_le_add (mix.trans up)
          (mul_le_of_le_one_left' (pow_le_one prob_le_one _))

  have step : ∀ η : ℝ, 0 < η → η < 1 → m + 2 * η < v →
      (τ G) ^ k * 𝒜.pr μ p π {l | v < l} ≤ ENNReal.ofReal (1 + η) ^ n * ENNReal.ofReal α := by
    intro η h1 h2 h3
    have t : Filter.Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + η) ^ n * ENNReal.ofReal α +
          ENNReal.ofReal M ^ n * (2 * ENNReal.ofReal (δ * M / η ^ 2)) +
          n * n * ENNReal.ofReal δ) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (ENNReal.ofReal (1 + η) ^ n * ENNReal.ofReal α +
          ENNReal.ofReal M ^ n * (2 * ENNReal.ofReal (0 * M / η ^ 2)) +
          n * n * ENNReal.ofReal 0)) := by
      have c1 : Filter.Tendsto (fun δ : ℝ => ENNReal.ofReal (δ * M / η ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (0 * M / η ^ 2))) :=
        ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun δ : ℝ =>
          δ * M / η ^ 2)).tendsto 0).mono_left nhdsWithin_le_nhds
      have c2 : Filter.Tendsto (fun δ : ℝ => ENNReal.ofReal δ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      refine Filter.Tendsto.add (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.const_mul c1 (Or.inr (by simp))) (Or.inr (by simp)))) ?_
      exact ENNReal.Tendsto.const_mul c2 (Or.inr (by simp [ENNReal.mul_eq_top]))
    have := ge_of_tendsto t (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ using main η h1 h2 h3 δ hδ)
    simpa using this
  have t : Filter.Tendsto (fun η : ℝ => ENNReal.ofReal (1 + η) ^ n * ENNReal.ofReal α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (1 + 0) ^ n * ENNReal.ofReal α)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.ofReal_ne_top)
    exact (((ENNReal.continuous_pow n).comp (ENNReal.continuous_ofReal.comp
      (by fun_prop : Continuous fun η : ℝ => 1 + η))).tendsto 0).mono_left nhdsWithin_le_nhds
  have fin : ∀ᶠ η in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < η ∧ η < 1 ∧ m + 2 * η < v := by
    have : ∀ᶠ η in nhds (0:ℝ), η < 1 ∧ m + 2 * η < v := by
      refine (gt_mem_nhds one_pos).and ?_
      have c : Continuous fun η : ℝ => m + 2 * η := by fun_prop
      exact (c.tendsto 0).eventually (gt_mem_nhds (by simpa using hv))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with η h1 h2 using ⟨h1, h2⟩
  have := ge_of_tendsto t (fin.mono fun η ⟨h1, h2, h3⟩ => step η h1 h2 h3)
  simpa using this

end Full
