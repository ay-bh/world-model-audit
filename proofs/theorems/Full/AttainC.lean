import Full.Attain

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] {T : Tree}

attribute [local irreducible] price score

def runScore (q : Dyn 𝒳 T) (v : 𝒳 × (Path T × Strat T) → ℝ) (y : 𝒳 × Path T) : ℝ :=
  score (fac false T (q.tab y.1)) (fun r => v (y.1, r)) y.2

theorem runScore_slice (q : Dyn 𝒳 T) {v : 𝒳 × (Path T × Strat T) → ℝ} (mv : Measurable v) (w : Path T) :
    Measurable fun x => runScore q v (x, w) := by
  have h1 : Measurable fun x => fac false T (q.tab x) := Measurable.of_eval (fac_rule_meas q)
  have h2 : Measurable fun x (r : Path T × Strat T) => v (x, r) := Measurable.of_eval fun r => slice_meas mv r
  have h := (score_meas w).comp (h1.prodMk h2)
  exact h

theorem runScore_meas (q : Dyn 𝒳 T) {v : 𝒳 × (Path T × Strat T) → ℝ} (mv : Measurable v) :
    Measurable (runScore q v) :=
  meas_uncurry (f := fun x w => runScore q v (x, w)) (runScore_slice q mv)

theorem runScore_abs (q : Dyn 𝒳 T) {v : 𝒳 × (Path T × Strat T) → ℝ} (hv : ∀ y, v y ∈ Set.Icc (0:ℝ) 1)
    (y : 𝒳 × Path T) : |runScore q v y| ≤ 1 :=
  score_abs (q.rows y.1) (fun r => hv (y.1, r)) y.2

theorem envelope_int (μ : Measure 𝒳) [IsProbabilityMeasure μ] (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    Integrable (fun x => envelope (q.tab x) (mass (p.tab x) (π.tab x))) μ :=
  int_unit (envelope_meas q p π) (fun x => envelope_nonneg _ _) fun x =>
    (envelope_le_ftv _ (p.rows x) (π.rows x)).trans (ftv_le_one _ (q.rows x) (p.rows x) (π.rows x))

theorem runScore_int (μ : Measure 𝒳) [IsProbabilityMeasure μ] (q p : Dyn 𝒳 T) (π : Pol 𝒳 T)
    {v : 𝒳 × (Path T × Strat T) → ℝ} (mv : Measurable v) (hv : ∀ y, v y ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun x => ∑ w, mass (p.tab x) (π.tab x) w * runScore q v (x, w)) μ :=
  fiber_int μ (g := fun x w => runScore q v (x, w)) (p.mass_meas π) (fun x => mass_nonneg (p.rows x) (π.rows x))
    (fun x => mass_le_one (p.rows x) (π.rows x)) (runScore_slice q mv) fun x w => runScore_abs q hv (x, w)

theorem runScore_valid (μ : Measure 𝒳) [IsProbabilityMeasure μ] (q p : Dyn 𝒳 T) (π : Pol 𝒳 T)
    {v : 𝒳 × (Path T × Strat T) → ℝ} (mv : Measurable v) (hv : ∀ y, v y ∈ Set.Icc (0:ℝ) 1) :
    ∫ y, runScore q v y ∂(law μ p π) ≤ C q μ p π := by
  rw [int_law μ p π (runScore_meas q mv) (runScore_abs q hv)]
  exact integral_mono (runScore_int μ q p π mv hv) (envelope_int μ q p π) fun x =>
    score_valid (mass_nonneg (p.rows x) (π.rows x)) (mass_sum _ _ _ (p.rows x) (π.rows x)) fun r _ => hv (x, r)

theorem runScore_select (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : 𝒳 × (Path T × Strat T) → ℝ, Measurable v ∧ (∀ y, v y ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ x, envelope (q.tab x) (mass (p.tab x) (π.tab x)) - ε ≤
        ∑ w, mass (p.tab x) (π.tab x) w * runScore q v (x, w) := by
  obtain ⟨Θ, mΘ, hΘ⟩ := exists_meas_select (cube_compact (Path T × Strat T)) (cube_nonempty _)
    (F := fun (y : (Path T → ℝ) × (Path T → ℝ)) v => -∑ w, y.1 w * score y.2 v w)
    score_term_cont
    (envData_meas q p π) hε
  refine ⟨fun y => Θ y.1 y.2, meas_uncurry fun r => (measurable_pi_apply r).comp mΘ,
    fun y => (hΘ y.1).1 y.2 trivial, fun x => ?_⟩
  have z0 := mass_nonneg (p.rows x) (π.rows x)
  have z1 := mass_sum _ _ _ (p.rows x) (π.rows x)
  obtain ⟨v₀, hv₀, h₀⟩ := envelope_dual (q := q.tab x) z0 z1
  have h1 := (hΘ x).2
  have h2 : sInf ((fun v => -∑ w, (envData q p π x).1 w * score (envData q p π x).2 v w) ''
      Cube (Path T × Strat T)) ≤ -∑ w, mass (p.tab x) (π.tab x) w * score (fac false T (q.tab x)) v₀ w := by
    refine csInf_le ⟨-1, ?_⟩ ⟨v₀, hv₀, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    change -1 ≤ -∑ w, mass (p.tab x) (π.tab x) w * score (fac false T (q.tab x)) u w
    rw [neg_le_neg_iff, ← z1]
    refine Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (z0 w) ?_
    exact (le_abs_self _).trans (score_abs (q.rows x) (fun y => hu y trivial) w)
  have h3 : -∑ w, mass (p.tab x) (π.tab x) w * runScore q (fun y => Θ y.1 y.2) (x, w) < _ := h1
  linarith

theorem runScore_swap (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) (φ v : 𝒳 × (Path T × Strat T) → ℝ) (x : 𝒳) :
    ∑ w, mass (p.tab x) (π.tab x) w * runScore q v (x, w)
      - ∑ r : Path T × Strat T, (mass (p.tab x) (π.tab x) r.1 + fac false T (q.tab x) r.1) * |φ (x, r) - v (x, r)|
    ≤ ∑ w, mass (p.tab x) (π.tab x) w * runScore q φ (x, w) := by
  have z0 := mass_nonneg (p.rows x) (π.rows x)
  have z1 := mass_sum _ _ _ (p.rows x) (π.rows x)
  set z := mass (p.tab x) (π.tab x)
  set a := fac false T (q.tab x) with ha
  have a0 : ∀ w, 0 ≤ a w := fac_nonneg _ _ _ (q.rows x)
  have h1 : ∀ w, z w * runScore q v (x, w) - (z w * ∑ t, |φ (x, w, t) - v (x, w, t)| + z w *
      ∑ t, ∑ w', a w' * |φ (x, w', t) - v (x, w', t)|) ≤ z w * runScore q φ (x, w) := fun w => by
    have := mul_le_mul_of_nonneg_left (score_lip a0 (fun r => φ (x, r)) (fun r => v (x, r)) w) (z0 w)
    refine le_trans (le_of_eq ?_) this
    change z w * score a (fun r => v (x, r)) w - _ = _
    ring
  have h2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h1 w
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, z1, one_mul] at h2
  have h3 : ∑ r : Path T × Strat T, (z r.1 + a r.1) * |φ (x, r) - v (x, r)|
      = ∑ w, z w * ∑ t, |φ (x, w, t) - v (x, w, t)| + ∑ t, ∑ w', a w' * |φ (x, w', t) - v (x, w', t)| := by
    rw [Finset.sum_comm (f := fun t w' => a w' * |φ (x, w', t) - v (x, w', t)|), ← Finset.sum_add_distrib,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [h3]; linarith

theorem runScore_tight (μ : Measure 𝒳) [IsProbabilityMeasure μ] (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : Measure (𝒳 × (Path T × Strat T))) (v : 𝒳 × (Path T × Strat T) → ℝ), IsFiniteMeasure m ∧ Measurable v ∧
      (∀ y, v y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ φ : 𝒳 × (Path T × Strat T) → ℝ, Measurable φ → (∀ y, φ y ∈ Set.Icc (0:ℝ) 1) →
        C q μ p π - ε - ∫ y, |φ y - v y| ∂m ≤ ∫ y, runScore q φ y ∂(law μ p π) := by
  obtain ⟨v, mv, hv, near⟩ := runScore_select q p π hε
  have mza : ∀ r : Path T × Strat T, Measurable fun x => mass (p.tab x) (π.tab x) r.1 + fac false T (q.tab x) r.1 :=
    fun r => (p.mass_meas π r.1).add (fac_rule_meas q r.1)
  have za0 : ∀ x (r : Path T × Strat T), 0 ≤ mass (p.tab x) (π.tab x) r.1 + fac false T (q.tab x) r.1 := fun x r =>
    add_nonneg (mass_nonneg (p.rows x) (π.rows x) r.1) (fac_nonneg _ _ _ (q.rows x) r.1)
  have za : ∀ x (r : Path T × Strat T), mass (p.tab x) (π.tab x) r.1 + fac false T (q.tab x) r.1 ≤ 2 := fun x r => by
    have := mass_le_one (p.rows x) (π.rows x) r.1
    have := fac_le_one _ _ _ (q.rows x) r.1
    linarith
  refine ⟨_, v, dens_finite μ mza za, mv, hv, fun φ mφ hφ => ?_⟩
  have mD : Measurable fun y => |φ y - v y| := (mφ.sub mv).abs
  have hD : ∀ y, |φ y - v y| ∈ Set.Icc (0:ℝ) 1 := fun y => diff_unit (hφ y) (hv y)
  rw [int_dens μ mza za0 (integrable_const (2:ℝ)) za mD fun y => unit_abs (hD y),
    int_law μ p π (runScore_meas q mφ) (runScore_abs q hφ)]
  have ie := envelope_int μ q p π
  have iD := fiber_int μ (g := fun x r => |φ (x, r) - v (x, r)|) mza za0 za (fun r => slice_meas mD r)
    fun x r => unit_abs (hD (x, r))
  have key := integral_mono ((ie.sub (integrable_const ε)).sub iD) (runScore_int μ q p π mφ hφ) fun x =>
    (sub_le_sub_right (near x) _).trans (runScore_swap q p π φ v x)
  refine le_trans (le_of_eq ?_) key
  have e1 := integral_sub (ie.sub (integrable_const ε)) iD
  have e2 := integral_sub ie (integrable_const (μ := μ) ε)
  have e3 : ∫ _x : 𝒳, ε ∂μ = ε := by simp
  rw [e3] at e2
  exact (e1.trans (congrArg (· - _) e2)).symm

theorem recorded_attained (q : Dyn 𝒳 T) {α : ℝ} (hα : 0 < α) :
    Attains α law (V .recorded q) (C q) := by
  obtain ⟨φ, mφ, bφ, dφ⟩ := exists_library (𝒳 × (Path T × Strat T))
  refine attains_of (fun μ _ p π => law_prob μ p π) (f := fun i => runScore q (φ i)) (fun i => runScore_meas q (mφ i))
    (c := fun _ => 1) (fun _ => one_pos) (fun i => runScore_abs q (bφ i))
    (fun μ _ p π i => runScore_valid μ q p π (mφ i) (bφ i)) (fun μ _ p π ε hε => ?_)
    (fun μ _ p π => integral_nonneg fun x => envelope_nonneg _ _) (fun μ _ p π => (limitOrder 𝒳 T q μ p π).2.1) hα
  obtain ⟨m, v, hm, mv, hv, h⟩ := runScore_tight μ q p π (half_pos hε)
  obtain ⟨i, hi⟩ := dφ m v mv hv (ε/2) (half_pos hε)
  exact ⟨i, by linarith [h (φ i) (mφ i) (bφ i)]⟩

end Full
