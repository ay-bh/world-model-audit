import Full.Attain

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] {T : Tree}

attribute [local irreducible] price score

def cost (q : Dyn 𝒳 T) (g : 𝒳 × Path T → ℝ) (x : 𝒳) : ℝ := price (fac false T (q.tab x)) fun w => g (x, w)

theorem cost_meas (q : Dyn 𝒳 T) {g : 𝒳 × Path T → ℝ} (mg : Measurable g) : Measurable (cost q g) := by
  have h1 : Measurable fun x => fac false T (q.tab x) := Measurable.of_eval (fac_rule_meas q)
  have h2 : Measurable fun x (w : Path T) => g (x, w) := Measurable.of_eval fun w => slice_meas mg w
  have h := (price_meas (T := T)).comp (h1.prodMk h2)
  exact h

theorem cost_mem (q : Dyn 𝒳 T) {g : 𝒳 × Path T → ℝ} (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) (x : 𝒳) :
    cost q g x ∈ Set.Icc (0:ℝ) 1 := price_mem (q.rows x) fun w => hg (x, w)

theorem cost_int_mem (ν : Measure 𝒳) [IsProbabilityMeasure ν] (q : Dyn 𝒳 T) {g : 𝒳 × Path T → ℝ}
    (mg : Measurable g) (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) : ∫ x, cost q g x ∂ν ∈ Set.Icc (0:ℝ) 1 :=
  ⟨integral_nonneg fun x => (cost_mem q hg x).1,
    (integral_mono (unit_int (cost_meas q mg) (cost_mem q hg) ν) (integrable_const (1:ℝ))
      fun x => (cost_mem q hg x).2).trans (by simp)⟩

theorem cost_valid (μ ν : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (q p : Dyn 𝒳 T) (π : Pol 𝒳 T)
    {g : 𝒳 × Path T → ℝ} (mg : Measurable g) (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) :
    ∫ y, g y ∂(law μ p π) - ∫ x, cost q g x ∂ν ≤ R (.generated ν) q μ p π := by
  have : Nonempty (Pol 𝒳 T) := ⟨π⟩
  refine le_ciInf fun ρ => ?_
  refine le_trans ?_ (test_le_tv (law μ p π) (law ν q ρ) mg hg)
  refine sub_le_sub_left ?_ _
  rw [int_law ν q ρ mg fun y => unit_abs (hg y)]
  exact integral_mono (fiber_int ν (g := fun x w => g (x, w)) (q.mass_meas ρ) (fun x => mass_nonneg (q.rows x) (ρ.rows x))
    (fun x => mass_le_one (q.rows x) (ρ.rows x)) (fun w => slice_meas mg w) fun x w => unit_abs (hg (x, w)))
    (unit_int (cost_meas q mg) (cost_mem q hg) ν) fun x =>
    price_ctrl (fac false T (q.tab x)) (fun w => g (x, w)) (ρ.rows x)

theorem cost_swap (ν : Measure 𝒳) [IsProbabilityMeasure ν] (q : Dyn 𝒳 T) {φ v : 𝒳 × Path T → ℝ}
    (mφ : Measurable φ) (hφ : ∀ y, φ y ∈ Set.Icc (0:ℝ) 1) (mv : Measurable v) (hv : ∀ y, v y ∈ Set.Icc (0:ℝ) 1) :
    ∫ x, cost q φ x ∂ν ≤ ∫ x, cost q v x ∂ν +
      ∫ y, |φ y - v y| ∂(dens ν fun x w => ENNReal.ofReal (fac false T (q.tab x) w)) := by
  have mD : Measurable fun y => |φ y - v y| := (mφ.sub mv).abs
  have hD : ∀ y, |φ y - v y| ∈ Set.Icc (0:ℝ) 1 := fun y => diff_unit (hφ y) (hv y)
  have a0 : ∀ x w, 0 ≤ fac false T (q.tab x) w := fun x => fac_nonneg _ _ _ (q.rows x)
  have a1 : ∀ x w, fac false T (q.tab x) w ≤ 1 := fun x => fac_le_one _ _ _ (q.rows x)
  rw [int_dens ν (fac_rule_meas q) a0 (integrable_const (1:ℝ)) a1 mD fun y => unit_abs (hD y)]
  have iv := unit_int (cost_meas q mv) (cost_mem q hv) ν
  have iA := fiber_int ν (g := fun x w => |φ (x, w) - v (x, w)|) (fac_rule_meas q) a0 a1 (fun w => slice_meas mD w)
    fun x w => unit_abs (hD (x, w))
  rw [← integral_add iv iA]
  refine integral_mono (unit_int (cost_meas q mφ) (cost_mem q hφ) ν) (iv.add iA) fun x => ?_
  have := (abs_le.1 (price_lip (a0 x) (fun w => φ (x, w)) fun w => v (x, w))).2
  change price (fac false T (q.tab x)) (fun w => φ (x, w)) ≤ price (fac false T (q.tab x)) (fun w => v (x, w)) +
    ∑ w, fac false T (q.tab x) w * |φ (x, w) - v (x, w)|
  linarith

theorem cost_select (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) {s r : 𝒳 → ℝ} (ms : Measurable s) (mr : Measurable r)
    (s0 : ∀ x, 0 ≤ s x) (r0 : ∀ x, 0 ≤ r x) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ v : 𝒳 × Path T → ℝ, Measurable v ∧ (∀ y, v y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ x,
      projv (fun w => s x * mass (p.tab x) (π.tab x) w) (fun w => r x * fac false T (q.tab x) w) - δ
        ≤ s x * ∑ w, mass (p.tab x) (π.tab x) w * v (x, w) - r x * cost q v x := by
  obtain ⟨Θ, mΘ, hΘ⟩ := exists_meas_select (cube_compact (Path T)) (cube_nonempty _)
    (F := fun (y : (Path T → ℝ) × (Path T → ℝ)) v => -(∑ w, y.1 w * v w - price y.2 v))
    price_term_cont
    (y := fun x => (fun w => s x * mass (p.tab x) (π.tab x) w, fun w => r x * fac false T (q.tab x) w))
    ((Measurable.of_eval fun w => ms.mul (p.mass_meas π w)).prodMk
      (Measurable.of_eval fun w => mr.mul (fac_rule_meas q w))) δ0
  refine ⟨fun y => Θ y.1 y.2, meas_uncurry fun w => (measurable_pi_apply w).comp mΘ,
    fun y => (hΘ y.1).1 y.2 trivial, fun x => ?_⟩
  have z0 := mass_nonneg (p.rows x) (π.rows x)
  have z1 := mass_sum _ _ _ (p.rows x) (π.rows x)
  have h1 := (hΘ x).2
  set z := mass (p.tab x) (π.tab x)
  set a := fac false T (q.tab x) with ha
  obtain ⟨v₀, hv₀, h₀⟩ := projv_dual (fun w => s x * z w) (fun w => r x * a w)
  have h2 : sInf ((fun v => -(∑ w, s x * z w * v w - price (fun w => r x * a w) v)) '' Cube (Path T))
      ≤ -(∑ w, s x * z w * v₀ w - price (fun w => r x * a w) v₀) := by
    refine csInf_le ⟨-s x, ?_⟩ ⟨v₀, hv₀, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    have h3 : ∑ w, s x * z w * u w ≤ s x := by
      calc _ ≤ ∑ w, s x * z w := Finset.sum_le_sum fun w _ =>
            mul_le_of_le_one_right (mul_nonneg (s0 x) (z0 w)) (hu w trivial).2
        _ = s x := by rw [← Finset.mul_sum, z1, mul_one]
    have h4 : 0 ≤ price (fun w => r x * a w) u := by
      rw [price_smul (r0 x)]
      exact mul_nonneg (r0 x) (price_mem (q.rows x) fun w => hu w trivial).1
    change -s x ≤ -(∑ w, s x * z w * u w - price (fun w => r x * a w) u)
    linarith
  have h3 : -(∑ w, s x * z w * Θ x w - price (fun w => r x * a w) (Θ x)) < _ := h1
  rw [price_smul (r0 x)] at h3
  have h5 : s x * ∑ w, z w * Θ x w = ∑ w, s x * z w * Θ x w := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  change _ ≤ s x * ∑ w, z w * Θ x w - r x * price a (Θ x)
  rw [h5]
  linarith

theorem cost_tight (μ ν : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (q p : Dyn 𝒳 T) (π : Pol 𝒳 T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : 𝒳 × Path T → ℝ, Measurable v ∧ (∀ y, v y ∈ Set.Icc (0:ℝ) 1) ∧
      R (.generated ν) q μ p π - ε ≤ ∫ y, v y ∂(law μ p π) - ∫ x, cost q v x ∂ν := by
  obtain ⟨s, r, ms, mr, s0, r0, es, er⟩ := pair_base μ ν
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = μ + ν := ⟨_, rfl⟩
  rw [← hκ] at es er
  have : IsFiniteMeasure κ := by rw [hκ]; infer_instance
  obtain ⟨is, s1⟩ := density_integrable κ ms s0 es
  obtain ⟨ir, r1⟩ := density_integrable κ mr r0 er
  have eR := iInf_tv κ ms mr s0 r0 is ir (s1.trans r1.symm) p q π
  rw [← es, ← er] at eR
  have K0 : 0 ≤ κ.real Set.univ := measureReal_nonneg
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (κ.real Set.univ + 1) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δK : δ * κ.real Set.univ ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨v, mv, hv, near⟩ := cost_select q p π ms mr s0 r0 δ0
  refine ⟨v, mv, hv, ?_⟩
  have mm : Measurable fun x => ∑ w, mass (p.tab x) (π.tab x) w * v (x, w) :=
    Finset.measurable_fun_sum _ fun w _ => (p.mass_meas π w).mul (slice_meas mv w)
  have hm : ∀ x, ∑ w, mass (p.tab x) (π.tab x) w * v (x, w) ∈ Set.Icc (0:ℝ) 1 := fun x => by
    have z0 := mass_nonneg (p.rows x) (π.rows x)
    refine ⟨Finset.sum_nonneg fun w _ => mul_nonneg (z0 w) (hv (x, w)).1, ?_⟩
    rw [← mass_sum _ _ _ (p.rows x) (π.rows x)]
    exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (z0 w) (hv (x, w)).2
  have e1 : ∫ y, v y ∂(law μ p π) = ∫ x, s x * ∑ w, mass (p.tab x) (π.tab x) w * v (x, w) ∂κ := by
    rw [int_law μ p π mv fun y => unit_abs (hv y)]
    conv_lhs => rw [es]
    exact int_density κ ms s0 _
  have e2 : ∫ x, cost q v x ∂ν = ∫ x, r x * cost q v x ∂κ := by
    conv_lhs => rw [er]
    exact int_density κ mr r0 _
  have wt : ∀ {u g : 𝒳 → ℝ}, Measurable u → (∀ x, 0 ≤ u x) → Integrable u κ → Measurable g →
      (∀ x, g x ∈ Set.Icc (0:ℝ) 1) → Integrable (fun x => u x * g x) κ := fun mu u0 iu mg hg =>
    iu.mono' (mu.mul mg).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (u0 x) (hg x).1)]
      exact mul_le_of_le_one_right (u0 x) (hg x).2)
  have i1 := wt ms s0 is mm hm
  have i2 := wt mr r0 ir (cost_meas q mv) (cost_mem q hv)
  have i3 : Integrable (fun x => projv (fun w => s x * mass (p.tab x) (π.tab x) w)
      (fun w => r x * fac false T (q.tab x) w)) κ := by
    have mp : Measurable fun x => projv (fun w => s x * mass (p.tab x) (π.tab x) w)
        (fun w => r x * fac false T (q.tab x) w) := by
      have h1 : Measurable fun x w => s x * mass (p.tab x) (π.tab x) w :=
        Measurable.of_eval fun w => ms.mul (p.mass_meas π w)
      have h2 : Measurable fun x w => r x * fac false T (q.tab x) w :=
        Measurable.of_eval fun w => mr.mul (fac_rule_meas q w)
      have h := (projv_meas (T := T)).comp (h1.prodMk h2)
      exact h
    refine is.mono' mp.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (projv_nonneg _ _)]
    refine (projv_le _ _ (pure_rows T (instNonemptyStrat T).some)).trans ((ftv_le_sum (fun w =>
      mul_nonneg (s0 x) (mass_nonneg (p.rows x) (π.rows x) w)) fun w => ?_).trans (le_of_eq ?_))
    · exact mul_nonneg (mul_nonneg (r0 x) (fac_nonneg _ _ _ (q.rows x) w)) (ind_nonneg _ w)
    · rw [← Finset.mul_sum, mass_sum _ _ _ (p.rows x) (π.rows x), mul_one]
  have key := integral_mono (i3.sub (integrable_const δ)) (i1.sub i2) near
  have e3 := integral_sub i3 (integrable_const (μ := κ) δ)
  have e4 := integral_sub i1 i2
  have e5 : ∫ _x : 𝒳, δ ∂κ = δ * κ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  rw [e5] at e3
  have h4 := (e3.symm.le.trans key).trans e4.le
  rw [e1, e2]
  have eR' : R (.generated ν) q μ p π = _ := eR
  rw [eR']
  linarith

theorem R_nonneg (s : Start 𝒳) (q : Dyn 𝒳 T) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : 0 ≤ R s q μ p π :=
  Real.iInf_nonneg fun ρ => tv_nonneg _ _

theorem R_le_V (s : Start 𝒳) (q : Dyn 𝒳 T) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : R s q μ p π ≤ V s q μ p π := by
  have h : BddBelow (Set.range fun ρ : Pol 𝒳 T => tv (law μ p π) (law (s.law μ) q ρ)) :=
    ⟨0, by rintro _ ⟨ρ, rfl⟩; exact tv_nonneg _ _⟩
  exact ciInf_le h π

def genScore (ν : Measure 𝒳) (q : Dyn 𝒳 T) (g : 𝒳 × Path T → ℝ) (y : 𝒳 × Path T) : ℝ :=
  g y - ∫ x, cost q g x ∂ν

theorem genScore_int (ν : Measure 𝒳) (q : Dyn 𝒳 T) {g : 𝒳 × Path T → ℝ} (mg : Measurable g)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) (P : Measure (𝒳 × Path T)) [IsProbabilityMeasure P] :
    ∫ y, genScore ν q g y ∂P = ∫ y, g y ∂P - ∫ x, cost q g x ∂ν := by
  unfold genScore
  rw [integral_sub (unit_int mg hg _) (integrable_const _)]
  simp

theorem genScore_tight (μ ν : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (q p : Dyn 𝒳 T)
    (π : Pol 𝒳 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : Measure (𝒳 × Path T)) (v : 𝒳 × Path T → ℝ), IsFiniteMeasure m ∧ Measurable v ∧
      (∀ y, v y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ φ : 𝒳 × Path T → ℝ, Measurable φ → (∀ y, φ y ∈ Set.Icc (0:ℝ) 1) →
        R (.generated ν) q μ p π - ε - ∫ y, |φ y - v y| ∂m ≤ ∫ y, genScore ν q φ y ∂(law μ p π) := by
  obtain ⟨v, mv, hv, h⟩ := cost_tight μ ν q p π hε
  have hf := dens_finite ν (fac_rule_meas q) (fun x => fac_le_one _ _ _ (q.rows x))
  refine ⟨law μ p π + dens ν fun x w => ENNReal.ofReal (fac false T (q.tab x) w), v, inferInstance, mv, hv,
    fun φ mφ hφ => ?_⟩
  have mD : Measurable fun y => |φ y - v y| := (mφ.sub mv).abs
  have hD : ∀ y, |φ y - v y| ∈ Set.Icc (0:ℝ) 1 := fun y => diff_unit (hφ y) (hv y)
  rw [integral_add_measure (unit_int mD hD _) (unit_int mD hD _), genScore_int ν q mφ hφ]
  have h1 : ∫ y, v y ∂(law μ p π) - ∫ y, |φ y - v y| ∂(law μ p π) ≤ ∫ y, φ y ∂(law μ p π) := by
    rw [← integral_sub (unit_int mv hv _) (unit_int mD hD _)]
    refine integral_mono ((unit_int mv hv _).sub (unit_int mD hD _)) (unit_int mφ hφ _) fun y => ?_
    have := neg_abs_le (φ y - v y)
    change v y - |φ y - v y| ≤ φ y
    linarith
  have h2 := cost_swap ν q mφ hφ mv hv
  linarith

theorem generated_attained (ν : Measure 𝒳) [IsProbabilityMeasure ν] (q : Dyn 𝒳 T) {α : ℝ} (hα : 0 < α) :
    Attains α law (V (.generated ν) q) (R (.generated ν) q) := by
  obtain ⟨φ, mφ, bφ, dφ⟩ := exists_library (𝒳 × Path T)
  refine attains_of (fun μ _ p π => law_prob μ p π) (f := fun i => genScore ν q (φ i))
    (fun i => (mφ i).sub_const _) (c := fun _ => 1) (fun _ => one_pos)
    (fun i y => (diff_unit (bφ i y) (cost_int_mem ν q (mφ i) (bφ i))).2)
    (fun μ _ p π i => ?_) (fun μ _ p π ε hε => ?_)
    (fun μ _ p π => R_nonneg _ _ _ _ _) (fun μ _ p π => R_le_V _ _ _ _ _) hα
  · rw [genScore_int ν q (mφ i) (bφ i)]; exact cost_valid μ ν q p π (mφ i) (bφ i)
  · obtain ⟨m, v, hm, mv, hv, h⟩ := genScore_tight μ ν q p π (half_pos hε)
    obtain ⟨i, hi⟩ := dφ m v mv hv (ε/2) (half_pos hε)
    exact ⟨i, by linarith [h (φ i) (mφ i) (bφ i)]⟩

end Full
