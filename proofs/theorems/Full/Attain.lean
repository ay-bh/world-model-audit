import Full.Conc
import Full.Library
import Full.Dual

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem int_dens {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (κ : Measure 𝒳) [SigmaFinite κ] {z : 𝒳 → Ω → ℝ} (mz : ∀ w, Measurable fun x => z x w)
    (z0 : ∀ x w, 0 ≤ z x w) {h : 𝒳 → ℝ} (hh : Integrable h κ) (zh : ∀ x w, z x w ≤ h x)
    {g : 𝒳 × Ω → ℝ} (mg : Measurable g) {c : ℝ} (gc : ∀ y, |g y| ≤ c) :
    ∫ y, g y ∂(dens κ fun x w => ENNReal.ofReal (z x w)) = ∫ x, ∑ w, z x w * g (x, w) ∂κ := by
  have mz' : Measurable fun y : 𝒳 × Ω => z y.1 y.2 := meas_uncurry mz
  unfold dens
  rw [integral_withDensity_eq_integral_toReal_smul mz'.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have := (int_prod_count κ (f := fun x w => z x w * g (x, w))
    (fun w => (mz w).mul (mg.comp (measurable_id.prodMk measurable_const))) (hh.mul_const c)
    fun x w => by
      rw [abs_mul, abs_of_nonneg (z0 x w)]
      exact mul_le_mul (zh x w) (gc _) (abs_nonneg _) ((z0 x w).trans (zh x w))).2
  rw [← this]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (z0 y.1 y.2), smul_eq_mul]

theorem int_law (μ : Measure 𝒳) [IsFiniteMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T)
    {g : 𝒳 × Path T → ℝ} (mg : Measurable g) {c : ℝ} (gc : ∀ y, |g y| ≤ c) :
    ∫ y, g y ∂(law μ p π) = ∫ x, ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) ∂μ :=
  int_dens μ (p.mass_meas π) (fun x => mass_nonneg (p.rows x) (π.rows x)) (integrable_const (1:ℝ))
    (fun x => mass_le_one (p.rows x) (π.rows x)) mg gc

theorem price_cont : Continuous fun y : (Path T → ℝ) × (Path T → ℝ) => price y.1 y.2 := by
  unfold price
  exact Continuous.finset_sup'_apply _ fun t _ => by fun_prop

theorem price_lip {a : Path T → ℝ} (a0 : ∀ w, 0 ≤ a w) (v v' : Path T → ℝ) :
    |price a v - price a v'| ≤ ∑ w, a w * |v w - v' w| := by
  have key : ∀ v v' : Path T → ℝ, price a v ≤ price a v' + ∑ w, a w * |v w - v' w| := by
    intro v v'
    refine Finset.sup'_le _ _ fun t _ => ?_
    refine le_trans ?_ (add_le_add_left (price_ge a v' t) _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := le_abs_self (v w - v' w)
    have h2 := abs_nonneg (v w - v' w)
    have h3 := mul_nonneg (a0 w) (ind_nonneg t w)
    have h4 : a w * ind T t w ≤ a w := mul_le_of_le_one_right (a0 w) (ind_le_one t w)
    nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_right h4 h2]
  rw [abs_le]
  have h1 := key v v'; have h2 := key v' v
  simp_rw [abs_sub_comm (v' _)] at h2
  constructor <;> linarith

theorem price_smul {r : ℝ} (hr : 0 ≤ r) (a v : Path T → ℝ) : price (fun w => r * a w) v = r * price a v := by
  have e : ∀ t : Strat T, ∑ w, r * a w * ind T t w * v w = r * ∑ w, a w * ind T t w * v w := fun t => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  unfold price
  simp_rw [e]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun t ht => mul_le_mul_of_nonneg_left (Finset.le_sup' (fun t : Strat T => ∑ w, a w * ind T t w * v w) ht) hr
  · obtain ⟨t, ht, e⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Strat T))
      fun t : Strat T => ∑ w, a w * ind T t w * v w
    rw [e]; exact Finset.le_sup' (fun t : Strat T => r * ∑ w, a w * ind T t w * v w) ht

theorem price_mem {q : Tab T} (hq : Rows false T q) {v : Path T → ℝ} (hv : ∀ w, v w ∈ Set.Icc (0:ℝ) 1) :
    price (fac false T q) v ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · refine le_trans ?_ (price_ge _ _ (instNonemptyStrat T).some)
    exact Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg (fac_nonneg _ _ _ hq w) (ind_nonneg _ w)) (hv w).1
  · refine Finset.sup'_le _ _ fun t _ => ?_
    rw [← mass_sum T q (pure T t) hq (pure_rows T t)]
    exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (mass_nonneg hq (pure_rows T t) w) (hv w).2

theorem score_cont (w : Path T) : Continuous fun y : (Path T → ℝ) × (Path T × Strat T → ℝ) => score y.1 y.2 w := by
  unfold score
  exact Continuous.finset_inf'_apply _ fun t _ => by unfold netv; fun_prop

theorem score_lip {a : Path T → ℝ} (a0 : ∀ w, 0 ≤ a w) (v v' : Path T × Strat T → ℝ) (w : Path T) :
    score a v' w - (∑ t, |v (w, t) - v' (w, t)| + ∑ t, ∑ w', a w' * |v (w', t) - v' (w', t)|) ≤ score a v w := by
  refine Finset.le_inf' _ _ fun t ht => ?_
  have h0 : score a v' w ≤ netv a v' w t := Finset.inf'_le _ ht
  have h1 : |v (w, t) - v' (w, t)| ≤ ∑ t, |v (w, t) - v' (w, t)| :=
    Finset.single_le_sum (f := fun t => |v (w, t) - v' (w, t)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
  have h2 : ∑ w', a w' * |v (w', t) - v' (w', t)| ≤ ∑ t, ∑ w', a w' * |v (w', t) - v' (w', t)| :=
    Finset.single_le_sum (f := fun t => ∑ w', a w' * |v (w', t) - v' (w', t)|)
      (fun _ _ => Finset.sum_nonneg fun w' _ => mul_nonneg (a0 w') (abs_nonneg _)) (Finset.mem_univ t)
  have h3 : ∑ w', a w' * ind T t w' * v (w', t) ≤ ∑ w', a w' * ind T t w' * v' (w', t) +
      ∑ w', a w' * |v (w', t) - v' (w', t)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := le_abs_self (v (w, t) - v' (w, t))
    have h2 := abs_nonneg (v (w, t) - v' (w, t))
    have h3 := mul_nonneg (a0 w) (ind_nonneg t w)
    have h4 : a w * ind T t w ≤ a w := mul_le_of_le_one_right (a0 w) (ind_le_one t w)
    nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_right h4 h2]
  have h4 := neg_abs_le (v (w, t) - v' (w, t))
  unfold netv at h0 ⊢
  linarith

theorem score_abs {q : Tab T} (hq : Rows false T q) {v : Path T × Strat T → ℝ}
    (hv : ∀ y, v y ∈ Set.Icc (0:ℝ) 1) (w : Path T) : |score (fac false T q) v w| ≤ 1 := by
  obtain ⟨t, _, e⟩ := Finset.exists_mem_eq_inf' (cons_nonempty w) (netv (fac false T q) v w)
  have h1 : 0 ≤ ∑ w', fac false T q w' * ind T t w' * v (w', t) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg (fac_nonneg _ _ _ hq w) (ind_nonneg _ w)) (hv _).1
  have h2 : ∑ w', fac false T q w' * ind T t w' * v (w', t) ≤ 1 := by
    rw [← mass_sum T q (pure T t) hq (pure_rows T t)]
    exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (mass_nonneg hq (pure_rows T t) w) (hv _).2
  have h3 := hv (w, t)
  unfold score
  rw [e]; unfold netv
  rw [abs_le]; exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

theorem pair_base (μ ν : Measure 𝒳) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ s r : 𝒳 → ℝ, Measurable s ∧ Measurable r ∧ (∀ x, 0 ≤ s x) ∧ (∀ x, 0 ≤ r x) ∧
      μ = ((μ + ν).withDensity fun x => ENNReal.ofReal (s x)) ∧
      ν = ((μ + ν).withDensity fun x => ENNReal.ofReal (r x)) := by
  have key : ∀ ρ : Measure 𝒳, IsFiniteMeasure ρ → ρ ≪ μ + ν →
      ρ = ((μ + ν).withDensity fun x => ENNReal.ofReal (ρ.rnDeriv (μ + ν) x).toReal) := by
    intro ρ _ h
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ρ (μ + ν) h]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top ρ (μ + ν)] with x hx
    rw [ENNReal.ofReal_toReal hx.ne]
  exact ⟨_, _, (Measure.measurable_rnDeriv μ (μ + ν)).ennreal_toReal, (Measure.measurable_rnDeriv ν (μ + ν)).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, fun _ => ENNReal.toReal_nonneg,
    key μ inferInstance (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)),
    key ν inferInstance (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))⟩

theorem int_density (κ : Measure 𝒳) {s : 𝒳 → ℝ} (ms : Measurable s) (s0 : ∀ x, 0 ≤ s x) (g : 𝒳 → ℝ) :
    ∫ x, g x ∂(κ.withDensity fun x => ENNReal.ofReal (s x)) = ∫ x, s x * g x ∂κ := by
  rw [integral_withDensity_eq_integral_toReal_smul ms.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (s0 x), smul_eq_mul]

theorem density_integrable (κ : Measure 𝒳) {s : 𝒳 → ℝ} (ms : Measurable s) (s0 : ∀ x, 0 ≤ s x) {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] (e : μ = κ.withDensity fun x => ENNReal.ofReal (s x)) :
    Integrable s κ ∧ ∫ x, s x ∂κ = 1 := by
  have h : ∫⁻ x, ENNReal.ofReal (s x) ∂κ = 1 := by
    have : μ Set.univ = 1 := measure_univ
    rwa [e, withDensity_apply _ .univ, setLIntegral_univ] at this
  constructor
  · refine ⟨ms.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall s0), h]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall s0) ms.aestronglyMeasurable, h, ENNReal.toReal_one]

theorem test_le_tv {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → ℝ} (mg : Measurable g) (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) : ∫ y, g y ∂P - ∫ y, g y ∂Q ≤ tv P Q := by
  have key : ∀ (P : Measure α) [IsProbabilityMeasure P], ∫ y, g y ∂P = ∫ t in Set.Ioc (0:ℝ) 1, P.real {y | t < g y} := by
    intro P _
    have i : Integrable g P := Integrable.of_bound mg.aestronglyMeasurable 1 (.of_forall fun y => by
      rw [Real.norm_of_nonneg (hg y).1]; exact (hg y).2)
    rw [Integrable.integral_eq_integral_meas_lt i (.of_forall fun y => (hg y).1)]
    have h0 : ∀ t ∈ Set.Ioi (0:ℝ), t ∉ Set.Ioc (0:ℝ) 1 → P.real {y | t < g y} = 0 := by
      intro t ht ht'
      have : {y | t < g y} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hg y).2.trans (not_le.1 fun h => ht' ⟨ht, h⟩).le
      rw [this, measureReal_empty]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun t ht => h0 t ht.1 ht.2
  have mon : ∀ (P : Measure α) [IsProbabilityMeasure P], IntegrableOn (fun t : ℝ => P.real {y | t < g y}) (Set.Ioc 0 1) := by
    intro P _
    have anti : Antitone fun t : ℝ => P.real {y | t < g y} := fun s t hst => measureReal_mono fun y hy => lt_of_le_of_lt hst hy
    exact Integrable.of_bound anti.measurable.aestronglyMeasurable 1 (.of_forall fun t => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [key P, key Q, ← integral_sub (mon P) (mon Q)]
  refine (integral_mono ((mon P).sub (mon Q)) (integrable_const (tv P Q)) fun t =>
    le_tv P Q (measurableSet_lt measurable_const mg)).trans ?_
  simp

theorem unit_abs {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) : |u| ≤ 1 := abs_le.2 ⟨by linarith [h.1], h.2⟩

theorem unit_int {Y : Type*} [MeasurableSpace Y] {g : Y → ℝ} (mg : Measurable g)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) (P : Measure Y) [IsFiniteMeasure P] : Integrable g P :=
  Integrable.of_bound mg.aestronglyMeasurable 1 (.of_forall fun y => by
    rw [Real.norm_of_nonneg (hg y).1]; exact (hg y).2)

theorem diff_unit {u v : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) (h' : v ∈ Set.Icc (0:ℝ) 1) : |u - v| ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨abs_nonneg _, abs_le.2 ⟨by linarith [h.1, h'.2], by linarith [h.2, h'.1]⟩⟩

theorem slice_meas {Y β : Type*} [MeasurableSpace Y] [MeasurableSpace β] {g : 𝒳 × Y → β} (mg : Measurable g) (y : Y) :
    Measurable fun x => g (x, y) := mg.comp (measurable_id.prodMk measurable_const)

theorem fac_rule_meas (q : Dyn 𝒳 T) (w : Path T) : Measurable fun x => fac false T (q.tab x) w :=
  (fac_meas _ _ w).comp q.meas

theorem dens_finite {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (κ : Measure 𝒳)
    [IsFiniteMeasure κ] {z : 𝒳 → Ω → ℝ} (mz : ∀ w, Measurable fun x => z x w) {K : ℝ} (zK : ∀ x w, z x w ≤ K) :
    IsFiniteMeasure (dens κ fun x w => ENNReal.ofReal (z x w)) := by
  constructor
  rw [dens_univ _ fun w => (mz w).ennreal_ofReal]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ∑ _w : Ω, ENNReal.ofReal K) fun x =>
    Finset.sum_le_sum fun w _ => ENNReal.ofReal_le_ofReal (zK x w)) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (by simp [lt_top_iff_ne_top, ENNReal.mul_eq_top]) (measure_lt_top _ _)

theorem fiber_int {Ω : Type*} [Fintype Ω] (κ : Measure 𝒳) [IsFiniteMeasure κ] {z g : 𝒳 → Ω → ℝ}
    (mz : ∀ w, Measurable fun x => z x w) (z0 : ∀ x w, 0 ≤ z x w) {K : ℝ} (zK : ∀ x w, z x w ≤ K)
    (mg : ∀ w, Measurable fun x => g x w) (hg : ∀ x w, |g x w| ≤ 1) :
    Integrable (fun x => ∑ w, z x w * g x w) κ := by
  refine integrable_finsetSum _ fun w _ => Integrable.of_bound ((mz w).mul (mg w)).aestronglyMeasurable K
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (z0 x w)]
  exact (mul_le_of_le_one_right (z0 x w) (hg x w)).trans (zK x w)

theorem price_meas : Measurable fun y : (Path T → ℝ) × (Path T → ℝ) => price y.1 y.2 := price_cont.measurable
theorem score_meas (w : Path T) : Measurable fun y : (Path T → ℝ) × (Path T × Strat T → ℝ) => score y.1 y.2 w :=
  (score_cont w).measurable

theorem price_term_cont : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ)) × (Path T → ℝ) =>
    -(∑ w, y.1.1 w * y.2 w - price y.1.2 y.2) := by
  have h1 : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ)) × (Path T → ℝ) => ∑ w, y.1.1 w * y.2 w := by fun_prop
  have h2 : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ)) × (Path T → ℝ) => (y.1.2, y.2) := by fun_prop
  have h3 := (price_cont (T := T)).comp h2
  exact (h1.sub h3).neg

theorem score_term_cont : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ)) × (Path T × Strat T → ℝ) =>
    -∑ w, y.1.1 w * score y.1.2 y.2 w := by
  have h2 : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ)) × (Path T × Strat T → ℝ) => (y.1.2, y.2) := by fun_prop
  refine (continuous_finsetSum _ fun w _ => ?_).neg
  have h1 : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ)) × (Path T × Strat T → ℝ) => y.1.1 w := by fun_prop
  have h3 := (score_cont w).comp h2
  exact h1.mul h3

end Full
