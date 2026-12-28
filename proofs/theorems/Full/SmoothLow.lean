import Full.SmoothSys
import Full.BumpInt
import Full.Transfer

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

theorem law_fst {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree} (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T)
    {S : Set 𝒳} (hS : MeasurableSet S) : law μ p π (Prod.fst ⁻¹' S) = μ S := by
  have mz : ∀ w, Measurable fun x => ENNReal.ofReal (mass (p.tab x) (π.tab x) w) := fun w => (p.mass_meas π w).ennreal_ofReal
  rw [law_eq, ← lintegral_indicator_one (measurable_fst hS), lintegral_dens μ mz (measurable_one.indicator (measurable_fst hS)),
    ← lintegral_indicator_one hS]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    have : ∀ w : Path T, (Prod.fst ⁻¹' S : Set (𝒳 × Path T)).indicator (1 : 𝒳 × Path T → ℝ≥0∞) (x, w) = 1 := fun w => Set.indicator_of_mem (by exact hx) _
    simp_rw [this, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => mass_nonneg (p.rows x) (π.rows x) w, mass_sum _ _ _ (p.rows x) (π.rows x), ENNReal.ofReal_one]; rfl
  · rw [Set.indicator_of_notMem hx]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [Set.indicator_of_notMem (by exact hx), mul_zero]

variable {m : ℕ} {W : Target (Cub m) Single} {ω : ℝ → ℝ → ℝ → ℝ}

theorem am_meas (κ : Cst) : Measurable (κ.am : Cub m → ℝ) := amp_meas.const_mul _

theorem am_sq (κ : Cst) (hm : 1 ≤ m) : Integrable (fun x : Cub m => κ.am x ^ 2) ∧ κ.A ^ 2 / 2 ≤ ∫ x : Cub m, κ.am x ^ 2 := by
  have e : (fun x : Cub m => κ.am x ^ 2) = fun x => κ.A ^ 2 * amp x ^ 2 := by funext x; unfold Cst.am; ring
  rw [e]
  refine ⟨amp_sq_int.const_mul _, ?_⟩
  rw [integral_const_mul]
  nlinarith [amp_mass hm, sq_nonneg κ.A]

theorem val_int (h : IsVal m W ω) (κ : Cst) {s : (Fin m → Bool) → ℝ} (hs : ∀ c, Sgn (s c)) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1/10) :
    Integrable fun x : Cub m => ω (s (cellOf (pt x))) δ (κ.am x) := by
  have ms : Measurable fun x : Cub m => s (cellOf (pt x)) := (measurable_of_countable s).comp cell_meas
  have mm : Measurable fun x : Cub m => ω (s (cellOf (pt x))) δ (κ.am x) := h.meas.comp (ms.prodMk (measurable_const.prodMk (am_meas κ)))
  exact Integrable.of_bound mm.aestronglyMeasurable 1 (.of_forall fun x => h.bound _ (hs _) _ δ0 δ1 _ (κ.am_nonneg x) (κ.am_le' x))

theorem sample_smooth (h : IsVal m W ω) (κ : Cst) (hm : 1 ≤ m) {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    κ.A ^ 2 / 40 * (1 / Real.sqrt n) ≤ shortfall (SmoothClass m) W 0.05 0.05 n k volume (pT κ m) (πT κ m) := by
  have n0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have s1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 n0
  have s0 : 0 < Real.sqrt n := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / (20 * Real.sqrt n) := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have δ1 : δ ≤ 1/10 := by rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have small : (n:ℝ) * δ ^ 2 ≤ 1/10 := by
    have : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
    have e : (n:ℝ) * δ ^ 2 = 1/400 := by rw [hδ, div_pow, mul_pow, this]; field_simp; norm_num
    rw [e]; norm_num
  refine le_shortfall h.nonneg (by norm_num) hkn fun e _ 𝒜 hon hp => ?_
  have pos : Pos (pT κ m) (πT κ m) := fun x w => lt_of_lt_of_le (by norm_num) (world_pos (κ.am_nonneg x) (κ.am_le' x) w)
  have key : W volume (pT κ m) (πT κ m) - W volume (dynS κ (fun _ => 0) (fun _ => sgn0) δ δ0 δ1) (πT κ m) ≤ e :=
    sample_lower hon pos (inClass κ _ _ δ δ0 δ1) (fun x w => world_close δ0 (κ.am_nonneg x) (κ.am_le' x) w) small (by norm_num) (by norm_num) (by norm_num) hp
  refine le_trans ?_ key
  have v1 : W volume (pT κ m) (πT κ m) = ∫ x : Cub m, ω 0 0 (κ.am x) := h.valT κ
  have v2 : W volume (dynS κ (fun _ => 0) (fun _ => sgn0) δ δ0 δ1) (πT κ m) = ∫ x : Cub m, ω 0 δ (κ.am x) := h.val κ _ _ δ _ _
  have i1 : Integrable fun x : Cub m => ω 0 0 (κ.am x) := val_int h κ (s := fun _ => 0) (fun _ => sgn0) le_rfl (by norm_num)
  have i2 : Integrable fun x : Cub m => ω 0 δ (κ.am x) := val_int h κ (s := fun _ => 0) (fun _ => sgn0) δ0 δ1
  obtain ⟨i3, h3⟩ := am_sq κ hm
  rw [v1, v2, ← integral_sub i1 i2]
  have h4 : ∫ x : Cub m, δ * κ.am x ^ 2 ≤ ∫ x : Cub m, (ω 0 0 (κ.am x) - ω 0 δ (κ.am x)) :=
    integral_mono (i3.const_mul δ) (i1.sub i2) fun x => h.move δ δ0 _ (κ.am_nonneg x)
  rw [integral_const_mul] at h4
  refine le_trans ?_ h4
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 δ0)
  rw [hδ]; field_simp; ring

def sU : Fin 3 → ℝ := ![0, 1, -1]
theorem sU_sgn (u : Fin 3) : Sgn (sU u) := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def tauU (ρ : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (1 - ρ) • Measure.dirac 0 + (ENNReal.ofReal (ρ/2) • Measure.dirac 1 + ENNReal.ofReal (ρ/2) • Measure.dirac 2)

theorem tauU_lint (ρ : ℝ) (f : Fin 3 → ℝ≥0∞) :
    ∫⁻ u, f u ∂(tauU ρ) = ENNReal.ofReal (1 - ρ) * f 0 + (ENNReal.ofReal (ρ/2) * f 1 + ENNReal.ofReal (ρ/2) * f 2) := by
  unfold tauU
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, lintegral_dirac]; rfl

theorem tauU_prob {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) : IsProbabilityMeasure (tauU ρ) := ⟨by
  have := tauU_lint ρ fun _ => 1
  rw [lintegral_one] at this
  rw [this, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [← ENNReal.ofReal_one]; congr 1; ring⟩

theorem tauU_zero {ρ : ℝ} : ENNReal.ofReal (1 - ρ) ≤ tauU ρ {0} := by
  have := tauU_lint ρ (Set.indicator {0} 1)
  rw [lintegral_indicator_one (measurableSet_singleton 0)] at this
  rw [this, Set.indicator_of_mem (Set.mem_singleton _)]
  simp only [Pi.one_apply, mul_one]; exact le_self_add

theorem tauU_int {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) (f : Fin 3 → ℝ) : ∫ u, f u ∂(tauU ρ) = (1 - ρ) * f 0 + (ρ/2 * f 1 + ρ/2 * f 2) := by
  have hi : ∀ ν : Measure (Fin 3), IsFiniteMeasure ν → Integrable f ν := fun ν _ => .of_finite
  have f1 : ∀ (r : ℝ) (i : Fin 3), IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac i) := fun r i => Measure.smul_finite _ ENNReal.ofReal_ne_top
  have := f1 (1 - ρ) 0
  have := f1 (ρ/2) 1
  have := f1 (ρ/2) 2
  unfold tauU
  rw [integral_add_measure (hi _ inferInstance) (hi _ inferInstance), integral_add_measure (hi _ inferInstance) (hi _ inferInstance),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]

def zU (κ : Cst) (x : Cub m) (u : Fin 3) (w : Path Single) : ℝ :=
  mass (obsS (wP (sU u) (κ.am x)) (wV (sU u) 0 (κ.am x))) (actS (wE (sU u) (κ.am x))) w

theorem zU_avg (κ : Cst) {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) (x : Cub m) (w : Path Single) :
    ∫⁻ u, ENNReal.ofReal (zU κ x u w) ∂(tauU ρ) = ENNReal.ofReal (zU κ x 0 w) := by
  have z0 : ∀ u, 0 ≤ zU κ x u w := fun u =>
    mass_nonneg ((dynS κ (fun _ => sU u) (fun _ => sU_sgn u) 0 le_rfl (by norm_num)).rows x) ((polS κ (fun _ => sU u) fun _ => sU_sgn u).rows x) w
  have av : (zU κ x 1 w + zU κ x 2 w) / 2 = zU κ x 0 w := world_avg (κ.am x) w
  rw [tauU_lint, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (z0 1)) (mul_nonneg (by linarith) (z0 2)),
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (z0 0)) (add_nonneg (mul_nonneg (by linarith) (z0 1)) (mul_nonneg (by linarith) (z0 2)))]
  congr 1
  rw [← av]; ring

def cellN (x : Cub m) : Fin (Fintype.card (Fin m → Bool)) := Fintype.equivFin (Fin m → Bool) (cellOf (pt x))

theorem cellN_meas : Measurable (cellN : Cub m → _) := (measurable_of_countable _).comp cell_meas

theorem cellN_reg (c : Fin (Fintype.card (Fin m → Bool))) :
    (volume : Measure (Cub m)) (reg ∅ cellN c) = ENNReal.ofReal ((1/2) ^ m) := by
  rw [← cell_vol ((Fintype.equivFin (Fin m → Bool)).symm c)]
  congr 1; ext x
  simp only [reg, Set.mem_ofPred_eq, Set.mem_empty_iff_false, not_false_eq_true, true_and, cellN]
  exact (Equiv.eq_symm_apply _).symm

def sA (a : Fin (Fintype.card (Fin m → Bool)) → Fin 3) (c : Fin m → Bool) : ℝ := sU (a (Fintype.equivFin (Fin m → Bool) c))

def gU (κ : Cst) (ω : ℝ → ℝ → ℝ → ℝ) (x : Cub m) (u : Fin 3) : ℝ := ω 0 0 (κ.am x) - ω (sU u) 0 (κ.am x)

theorem gU_bd (h : IsVal m W ω) (κ : Cst) (x : Cub m) (u : Fin 3) : 0 ≤ gU κ ω x u ∧ gU κ ω x u ≤ κ.A ^ 2 / 4 ∧ (u ≠ 0 → κ.am x ^ 2 / 16 ≤ gU κ ω x u) := by
  have q : κ.am x ^ 2 ≤ κ.A ^ 2 := pow_le_pow_left₀ (κ.am_nonneg x) (κ.am_le x) 2
  have q0 := sq_nonneg (κ.am x)
  have q1 := sq_nonneg κ.A
  have d := h.drop _ (κ.am_nonneg x) (κ.am_le' x)
  unfold gU
  fin_cases u
  · change 0 ≤ ω 0 0 (κ.am x) - ω 0 0 (κ.am x) ∧ ω 0 0 (κ.am x) - ω 0 0 (κ.am x) ≤ _ ∧ _
    rw [sub_self]; exact ⟨le_rfl, by positivity, fun h => absurd rfl h⟩
  · obtain ⟨d1, d2⟩ := d 1 (Or.inl rfl)
    exact ⟨by change 0 ≤ ω 0 0 (κ.am x) - ω 1 0 (κ.am x); linarith, by change ω 0 0 (κ.am x) - ω 1 0 (κ.am x) ≤ _; linarith, fun _ => d1⟩
  · obtain ⟨d1, d2⟩ := d (-1) (Or.inr rfl)
    exact ⟨by change 0 ≤ ω 0 0 (κ.am x) - ω (-1) 0 (κ.am x); linarith, by change ω 0 0 (κ.am x) - ω (-1) 0 (κ.am x) ≤ _; linarith, fun _ => d1⟩

theorem gU_meas (h : IsVal m W ω) (κ : Cst) : Measurable fun y : Cub m × Fin 3 => gU κ ω y.1 y.2 := by
  have a1 : Measurable fun y : Cub m × Fin 3 => κ.am y.1 := (am_meas κ).comp measurable_fst
  have a2 : Measurable fun y : Cub m × Fin 3 => sU y.2 := (measurable_of_countable sU).comp measurable_snd
  have m1 : Measurable fun y : Cub m × Fin 3 => ω 0 0 (κ.am y.1) := h.meas.comp (measurable_const.prodMk (measurable_const.prodMk a1))
  have m2 : Measurable fun y : Cub m × Fin 3 => ω (sU y.2) 0 (κ.am y.1) := h.meas.comp (a2.prodMk (measurable_const.prodMk a1))
  exact m1.sub m2

theorem world_val (h : IsVal m W ω) (κ : Cst) (a : Fin (Fintype.card (Fin m → Bool)) → Fin 3) :
    W volume (dynS κ (sA a) (fun _ => sU_sgn _) 0 le_rfl (by norm_num)) (polS κ (sA a) fun _ => sU_sgn _)
      = W volume (pT κ m) (πT κ m) - ∫ x, gU κ ω x (a (cellN x)) := by
  have v1 : W volume (pT κ m) (πT κ m) = ∫ x : Cub m, ω 0 0 (κ.am x) := h.valT κ
  have i1 : Integrable fun x : Cub m => ω 0 0 (κ.am x) := val_int h κ (s := fun _ => 0) (fun _ => sgn0) le_rfl (by norm_num)
  have i2 := val_int h κ (s := sA a) (fun _ => sU_sgn _) le_rfl (by norm_num)
  have e : ∫ x : Cub m, gU κ ω x (a (cellN x)) = (∫ x : Cub m, ω 0 0 (κ.am x)) - ∫ x : Cub m, ω (sA a (cellOf (pt x))) 0 (κ.am x) := integral_sub i1 i2
  refine (h.val κ (sA a) (fun _ => sU_sgn _) 0 le_rfl (by norm_num)).trans ?_
  rw [v1, e]; ring

theorem few_bad (h : IsVal m W ω) (κ : Cst) (hm : 1 ≤ m) {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ ≤ 1) :
    haveI := tauU_prob r0.le r1
    (Measure.pi fun _ : Fin (Fintype.card (Fin m → Bool)) => tauU ρ) {a | ∫ x : Cub m, gU κ ω x (a (cellN x)) ≤ ρ * κ.A ^ 2 / 64}
      ≤ ENNReal.ofReal (256 * (1/2) ^ m / ρ ^ 2) := by
  have := tauU_prob r0.le r1
  have A0 := κ.A_pos
  have cc := conc (volume : Measure (Cub m)) (tauU ρ) cellN_meas (F := ∅) .empty (gU_meas h κ) (h := fun _ => κ.A ^ 2 / 4) (integrable_const _)
    (fun x u => by rw [abs_of_nonneg (gU_bd h κ x u).1]; exact (gU_bd h κ x u).2.1) (fun x hx => absurd hx (Set.notMem_empty x))
    (δ := (1/2) ^ m * (κ.A ^ 2 / 4)) (fun c => by
      rw [setIntegral_const, Measure.real, cellN_reg, ENNReal.toReal_ofReal (by positivity), smul_eq_mul])
  obtain ⟨c1, c2, c3⟩ := cc
  set H : (Fin (Fintype.card (Fin m → Bool)) → Fin 3) → ℝ := fun a => ∫ x : Cub m, gU κ ω x (a (cellN x))
  set M := ∫ a, H a ∂(Measure.pi fun _ => tauU ρ) with hM
  have mean : ρ * κ.A ^ 2 / 32 ≤ M := by
    rw [c2]
    obtain ⟨i3, h3⟩ := am_sq κ hm
    have p1 : ∀ x : Cub m, ρ / 16 * κ.am x ^ 2 ≤ ∫ u, gU κ ω x u ∂(tauU ρ) := fun x => by
      rw [tauU_int r0.le r1]
      have g0 := (gU_bd h κ x 0).1
      have g1 := (gU_bd h κ x 1).2.2 (by decide)
      have g2 := (gU_bd h κ x 2).2.2 (by decide)
      have t0 := mul_nonneg (by linarith : 0 ≤ 1 - ρ) g0
      have t1 := mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ ρ/2)
      have t2 := mul_le_mul_of_nonneg_left g2 (by linarith : 0 ≤ ρ/2)
      linarith
    have i4 : Integrable fun x : Cub m => ∫ u, gU κ ω x u ∂(tauU ρ) := by
      refine Integrable.of_bound (gU_meas h κ).stronglyMeasurable.integral_prod_right.aestronglyMeasurable (κ.A ^ 2 / 4) (.of_forall fun x => ?_)
      have := norm_integral_le_of_norm_le_const (μ := tauU ρ) (f := fun u => gU κ ω x u) (C := κ.A ^ 2 / 4) (.of_forall fun u => by
        rw [Real.norm_of_nonneg (gU_bd h κ x u).1]; exact (gU_bd h κ x u).2.1)
      simpa using this
    have := integral_mono (i3.const_mul (ρ/16)) i4 p1
    rw [integral_const_mul] at this
    refine le_trans ?_ this
    have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ ρ/16)
    linarith
  have η0 : 0 < ρ * κ.A ^ 2 / 64 := by positivity
  refine (measure_mono fun a ha => ?_).trans ((meas_ge_le_variance_div_sq c1 η0).trans (ENNReal.ofReal_le_ofReal ?_))
  · have ha' : H a ≤ ρ * κ.A ^ 2 / 64 := ha
    change ρ * κ.A ^ 2 / 64 ≤ |H a - M|
    rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); linarith
  · rw [div_le_iff₀ (by positivity)]
    refine c3.trans (le_of_eq ?_)
    simp only [integral_const, probReal_univ, one_smul]
    field_simp; norm_num

theorem inspect_smooth (h : IsVal m W ω) (κ : Cst) (hm : 1 ≤ m) {n k : ℕ} (hk : 1 ≤ k) (hkn : 40 * k ≤ n) (hM : 4 * n ^ 2 ≤ 2 ^ m) :
    κ.A ^ 2 / 128 * (1 / k) ≤ shortfall (SmoothClass m) W 0.05 0.05 n k volume (pT κ m) (πT κ m) := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  have nk : 40 * (k:ℝ) ≤ n := by exact_mod_cast hkn
  have n0 : (0:ℝ) < n := by linarith
  have hM' : 4 * (n:ℝ) ^ 2 ≤ 2 ^ m := by exact_mod_cast hM
  refine le_shortfall h.nonneg (by norm_num) (by omega) fun e _ 𝒜 hon hp => ?_
  by_contra hc
  push Not at hc
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / (2 * k) := ⟨_, rfl⟩
  have r0 : 0 < ρ := by rw [hρ]; positivity
  have r1 : ρ ≤ 1/2 := by rw [hρ]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have := tauU_prob r0.le (by linarith)
  set v := W volume (pT κ m) (πT κ m) - κ.A ^ 2 / 128 * (1 / k) with hv
  have hE : MeasurableSet {l : ℝ | v < l} := measurableSet_Ioi

  have h1 : ENNReal.ofReal (1 - 0.05) ≤ 𝒜.pr volume (pT κ m) (πT κ m) {l | v < l} := hp.trans (audit_pr_mono 𝒜 _ _ fun l hl => by
    have hl' : W volume (pT κ m) (πT κ m) - e ≤ l := hl
    change v < l; rw [hv]; linarith)

  have mix := hidden_mixture 𝒜 (volume : Measure (Cub m)) (tauU ρ) cellN_meas (F := ∅) .empty (ζ := zU κ)
    (fun w => measurable_from_prod_countable_left fun u =>
      (dynS κ (fun _ => sU u) (fun _ => sU_sgn u) 0 le_rfl (by norm_num)).mass_meas (polS κ (fun _ => sU u) fun _ => sU_sgn u) w)
    (ϖ := fun x u => actS (wE (sU u) (κ.am x)))
    (measurable_from_prod_countable_left fun u => (polS κ (fun _ => sU u) fun _ => sU_sgn u).meas)
    (z := fun x w => zU κ x 0 w) (fun w => (pT κ m).mass_meas (πT κ m) w) (ϖ₀ := (πT κ m).tab) (πT κ m).meas (G := {0}) (measurableSet_singleton 0)
    (fun x w => zU_avg κ r0.le (by linarith) x w) (fun x u hu => by rw [Set.mem_singleton_iff.1 hu]; exact ⟨fun _ => rfl, rfl⟩)
    (fun x hx => absurd hx (Set.notMem_empty x)) hE

  have rep := repeat_prob (n := n) (law volume (pT κ m) (πT κ m)) (F := ∅) .empty cellN_meas (δ := ENNReal.ofReal ((1/2) ^ m)) (fun c => by
    rw [law_fst _ _ _ (reg_meas .empty cellN_meas c), cellN_reg])
  have rep' : (Measure.pi fun _ : Fin n => law volume (pT κ m) (πT κ m)) (Good ∅ cellN)ᶜ ≤ ENNReal.ofReal (1/4) := by
    refine rep.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set P0 := 𝒜.ζ.prod (Measure.pi fun _ : Fin n => law volume (pT κ m) (πT κ m)) with hP0
  have g1 : ENNReal.ofReal 0.7 ≤ P0 {y | 𝒜.run y.1 y.2 (fun i => (πT κ m).tab (y.2 i).1) ∈ {l | v < l} ∧ y.2 ∈ Good ∅ cellN} := by
    have s1 : {y | 𝒜.run y.1 y.2 (fun i => (πT κ m).tab (y.2 i).1) ∈ {l | v < l}} ⊆
        {y | 𝒜.run y.1 y.2 (fun i => (πT κ m).tab (y.2 i).1) ∈ {l | v < l} ∧ y.2 ∈ Good ∅ cellN} ∪ Set.univ ×ˢ (Good ∅ cellN)ᶜ := fun y hy => by
      by_cases hg : y.2 ∈ Good ∅ cellN
      · exact Or.inl ⟨hy, hg⟩
      · exact Or.inr ⟨trivial, hg⟩
    have s2 : P0 (Set.univ ×ˢ (Good ∅ cellN)ᶜ) ≤ ENNReal.ofReal (1/4) := by
      rw [hP0, Measure.prod_prod, measure_univ, one_mul]; exact rep'
    have s3 := h1.trans ((measure_mono s1).trans ((measure_union_le _ _).trans (add_le_add_right s2 _)))
    have e7 : ENNReal.ofReal 0.7 = ENNReal.ofReal (1 - 0.05) - ENNReal.ofReal (1/4) := by
      rw [← ENNReal.ofReal_sub _ (by norm_num)]; congr 1; norm_num
    rw [e7]; exact tsub_le_iff_right.2 s3

  have g2 : ∫⁻ a, Audit.pr 𝒜 (dens volume fun x w => ENNReal.ofReal (zU κ x (a (cellN x)) w)) (fun y : Cub m × Path Single => actS (wE (sU (a (cellN y.1))) (κ.am y.1))) {l | v < l}
      ∂(Measure.pi fun _ : Fin (Fintype.card (Fin m → Bool)) => tauU ρ) ≤ ENNReal.ofReal 0.21 := by
    let Bad : Set (Fin (Fintype.card (Fin m → Bool)) → Fin 3) := {a | ∫ x : Cub m, gU κ ω x (a (cellN x)) ≤ ρ * κ.A ^ 2 / 64}
    have pw : ∀ a, Audit.pr 𝒜 (dens volume fun x w => ENNReal.ofReal (zU κ x (a (cellN x)) w)) (fun y : Cub m × Path Single => actS (wE (sU (a (cellN y.1))) (κ.am y.1))) {l | v < l}
        ≤ ENNReal.ofReal 0.05 + Bad.indicator 1 a := fun a => by
      let pa := dynS κ (sA a) (fun _ => sU_sgn _) 0 le_rfl (by norm_num)
      let πa := polS κ (sA a) fun _ => sU_sgn _
      have ea : Audit.pr 𝒜 (dens volume fun x w => ENNReal.ofReal (zU κ x (a (cellN x)) w)) (fun y : Cub m × Path Single => actS (wE (sU (a (cellN y.1))) (κ.am y.1))) {l | v < l}
          = RunAudit.pr 𝒜 volume pa πa {l | v < l} := rfl
      rw [ea]
      by_cases hb : a ∈ Bad
      · rw [Set.indicator_of_mem hb]
        exact (audit_pr_le_one 𝒜 _ _ _).trans le_add_self
      · rw [Set.indicator_of_notMem hb, add_zero]
        have hb' : ¬ ∫ x : Cub m, gU κ ω x (a (cellN x)) ≤ ρ * κ.A ^ 2 / 64 := hb
        push Not at hb'
        refine (audit_pr_mono 𝒜 _ _ fun l hl => ?_).trans (hon volume pa πa (inClass κ _ _ 0 _ _))
        have hl' : v < l := hl
        change W volume pa πa < l
        rw [world_val h κ a]
        have er : ρ * κ.A ^ 2 / 64 = κ.A ^ 2 / 128 * (1 / k) := by rw [hρ]; field_simp; ring
        rw [er] at hb'; rw [hv] at hl'; linarith
    refine (lintegral_mono pw).trans ?_
    have mB : MeasurableSet Bad := (Set.toFinite Bad).measurableSet
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_one mB]
    refine (add_le_add_right (few_bad h κ hm r0 (by linarith)) _).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 : 256 * (1/2:ℝ) ^ m / ρ ^ 2 ≤ 0.16 := by
      have e1 : 256 * (1/2:ℝ) ^ m / ρ ^ 2 = 1024 * k ^ 2 / 2 ^ m := by rw [hρ, one_div (2:ℝ), inv_pow]; field_simp; norm_num
      rw [e1, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have bern : (1/2:ℝ) ≤ (1 - ρ) ^ k := by
    have := one_add_mul_le_pow (a := -ρ) (by linarith) k
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by rw [← sub_eq_add_neg])))
    rw [hρ]; field_simp; norm_num
  have g3 : ENNReal.ofReal (1/2) * ENNReal.ofReal 0.7 ≤ ENNReal.ofReal 0.21 := by
    refine le_trans (mul_le_mul' ?_ g1) (mix.trans g2)
    calc ENNReal.ofReal (1/2) ≤ ENNReal.ofReal ((1 - ρ) ^ k) := ENNReal.ofReal_le_ofReal bern
      _ = ENNReal.ofReal (1 - ρ) ^ k := ENNReal.ofReal_pow (by linarith) k
      _ ≤ _ := pow_le_pow_left tauU_zero k
  rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by norm_num)] at g3
  norm_num at g3

end Full
