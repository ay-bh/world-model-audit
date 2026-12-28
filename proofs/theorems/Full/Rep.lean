import Full.Transfer

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators unitInterval

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem law_dens (κ : Measure 𝒳) [SigmaFinite κ] {s : 𝒳 → ℝ} (ms : Measurable s) (s0 : ∀ x, 0 ≤ s x)
    (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    law (κ.withDensity fun x => ENNReal.ofReal (s x)) p π
      = dens κ fun x w => ENNReal.ofReal (s x * mass (p.tab x) (π.tab x) w) := by
  have m1 : Measurable fun x => ENNReal.ofReal (s x) := ms.ennreal_ofReal
  have m2 : Measurable fun y : 𝒳 × Path T => ENNReal.ofReal (mass (p.tab y.1) (π.tab y.1) y.2) :=
    meas_uncurry (f := fun x w => ENNReal.ofReal (mass (p.tab x) (π.tab x) w)) fun w =>
      (Rule.mass_meas _ _ w).ennreal_ofReal
  unfold law dens
  rw [prod_withDensity_left m1]
  refine (withDensity_mul (κ.prod Measure.count) (m1.comp measurable_fst) m2).symm.trans ?_
  congr 1
  funext y
  exact (ENNReal.ofReal_mul (s0 _)).symm

theorem int_prod_count {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (κ : Measure 𝒳) [SigmaFinite κ] {f : 𝒳 → Ω → ℝ} (mf : ∀ w, Measurable fun x => f x w)
    {h : 𝒳 → ℝ} (hh : Integrable h κ) (fh : ∀ x w, |f x w| ≤ h x) :
    Integrable (fun y : 𝒳 × Ω => f y.1 y.2) (κ.prod Measure.count) ∧
      ∫ y, f y.1 y.2 ∂(κ.prod Measure.count) = ∫ x, ∑ w, f x w ∂κ := by
  have i : Integrable (fun y : 𝒳 × Ω => f y.1 y.2) (κ.prod Measure.count) :=
    (hh.comp_fst Measure.count).mono' (meas_uncurry mf).aestronglyMeasurable
      (.of_forall fun y => fh _ _)
  refine ⟨i, ?_⟩
  rw [integral_prod _ i]
  exact integral_congr_ae (.of_forall fun x => integral_count _)

theorem mass_le_one {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (w : Path T) :
    mass p π w ≤ 1 :=
  mul_le_one' (fac_le_one _ _ _ hp w) (fac_nonneg _ _ _ hπ w) (fac_le_one _ _ _ hπ w)

theorem tv_local (κ : Measure 𝒳) [SigmaFinite κ] {s r : 𝒳 → ℝ} (ms : Measurable s) (mr : Measurable r)
    (s0 : ∀ x, 0 ≤ s x) (r0 : ∀ x, 0 ≤ r x) (is : Integrable s κ) (ir : Integrable r κ)
    (h : ∫ x, s x ∂κ = ∫ x, r x ∂κ) (p q : Dyn 𝒳 T) (π ρ : Pol 𝒳 T) :
    tv (law (κ.withDensity fun x => ENNReal.ofReal (s x)) p π)
        (law (κ.withDensity fun x => ENNReal.ofReal (r x)) q ρ)
      = ∫ x, ftv (fun w => s x * mass (p.tab x) (π.tab x) w)
          (fun w => r x * mass (q.tab x) (ρ.tab x) w) ∂κ := by
  have aux : ∀ {s : 𝒳 → ℝ} (_ : Measurable s) (_ : ∀ x, 0 ≤ s x) (_ : Integrable s κ) (p : Dyn 𝒳 T)
      (π : Pol 𝒳 T), (∀ w, Measurable fun x => s x * mass (p.tab x) (π.tab x) w) ∧
        (∀ x w, |s x * mass (p.tab x) (π.tab x) w| ≤ s x) := by
    intro s ms s0 _ p π
    refine ⟨fun w => ms.mul (p.mass_meas π w), fun x w => ?_⟩
    rw [abs_of_nonneg (mul_nonneg (s0 x) (mass_nonneg (p.rows x) (π.rows x) w))]
    exact mul_le_of_le_one_right (s0 x) (mass_le_one (p.rows x) (π.rows x) w)
  obtain ⟨a1, a2⟩ := aux ms s0 is p π
  obtain ⟨b1, b2⟩ := aux mr r0 ir q ρ
  obtain ⟨i1, e1⟩ := int_prod_count κ a1 is a2
  obtain ⟨i2, e2⟩ := int_prod_count κ b1 ir b2
  have eq : ∫ y : 𝒳 × Path T, s y.1 * mass (p.tab y.1) (π.tab y.1) y.2 ∂(κ.prod Measure.count)
      = ∫ y : 𝒳 × Path T, r y.1 * mass (q.tab y.1) (ρ.tab y.1) y.2 ∂(κ.prod Measure.count) := by
    rw [e1, e2]
    simp_rw [← Finset.mul_sum, mass_sum _ _ _ (p.rows _) (π.rows _), mass_sum _ _ _ (q.rows _) (ρ.rows _),
      mul_one]
    exact h
  rw [law_dens κ ms s0, law_dens κ mr r0]
  unfold dens
  rw [tv_eq _ i1 i2 (meas_uncurry a1) (meas_uncurry b1)
    (fun y => mul_nonneg (s0 _) (mass_nonneg (p.rows _) (π.rows _) _))
    (fun y => mul_nonneg (r0 _) (mass_nonneg (q.rows _) (ρ.rows _) _)) eq]
  exact (int_prod_count κ (f := fun x w => max (s x * mass (p.tab x) (π.tab x) w
      - r x * mass (q.tab x) (ρ.tab x) w) 0) (fun w => ((a1 w).sub (b1 w)).max measurable_const) is
    fun x w => by
      rw [abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (s0 x)
      have := le_of_abs_le (a2 x w)
      have := mul_nonneg (r0 x) (mass_nonneg (q.rows x) (ρ.rows x) w)
      linarith).2

theorem tv_shared (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p q : Dyn 𝒳 T) (π ρ : Pol 𝒳 T) :
    tv (law μ p π) (law μ q ρ) =
      ∫ x, ftv (mass (p.tab x) (π.tab x)) (mass (q.tab x) (ρ.tab x)) ∂μ := by
  have e : μ = μ.withDensity fun x => ENNReal.ofReal ((fun _ => (1:ℝ)) x) := by simp
  have := tv_local μ (s := fun _ => 1) (r := fun _ => 1) measurable_const measurable_const
    (fun _ => zero_le_one) (fun _ => zero_le_one) (integrable_const _) (integrable_const _) rfl p q π ρ
  rw [← e] at this
  simpa using this

theorem sampler {S : Type} [Fintype S] [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {b : 𝒳 → S → ℝ} (mb : ∀ t, Measurable fun x => b x t) (hb : ∀ x, b x ∈ Simplex S) :
    ∃ f : 𝒳 → I → S, Measurable (Function.uncurry f) ∧
      ∀ x (h : S → ℝ), ∫ u, h (f x u) = ∑ t, b x t * h t := by
  have mk : Measurable fun x => ∑ t, ENNReal.ofReal (b x t) • Measure.dirac t := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun t _ => (mb t).ennreal_ofReal.mul_const _
  let K : Kernel 𝒳 S := ⟨_, mk⟩
  have hK : IsMarkovKernel K := ⟨fun x => ⟨by
    change (∑ t, ENNReal.ofReal (b x t) • Measure.dirac t : Measure S) Set.univ = 1
    simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => (hb x).1 t, (hb x).2, ENNReal.ofReal_one]⟩⟩
  obtain ⟨f, mf, hf⟩ := K.exists_measurable_map_eq_unitInterval
  refine ⟨f, mf, fun x h => ?_⟩
  have m1 : Measurable (f x) := mf.comp measurable_prodMk_left
  have e : ∫ u, h (f x u) = ∫ t, h t ∂(volume.map (f x)) :=
    (integral_map m1.aemeasurable (measurable_of_countable h).aestronglyMeasurable).symm
  rw [e, hf x]
  change ∫ t, h t ∂(∑ t, ENNReal.ofReal (b x t) • Measure.dirac t : Measure S) = _
  have fin : ∀ t, IsFiniteMeasure (ENNReal.ofReal (b x t) • Measure.dirac t : Measure S) := fun t =>
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure fun t _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ((hb x).1 t), smul_eq_mul]

theorem seed_integral {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) {S : Type} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {f : I → S} (mf : Measurable f) (A : ℝ) (h : S → ℝ) :
    ∫ u : I × I, (if (u.1 : ℝ) ≤ r then A else h (f u.2)) = r * A + (1 - r) * ∫ u, h (f u) := by
  let G : Set I := {u | (u : ℝ) ≤ r}
  have mG : MeasurableSet G := measurableSet_le measurable_subtypeVal measurable_const
  have vG : (volume : Measure I).real G = r := by
    have : G = Set.Iic (⟨r, r0, r1⟩ : I) := rfl
    rw [this, measureReal_def, unitInterval.volume_Iic]; exact ENNReal.toReal_ofReal r0
  have ih : Integrable (fun u => h (f u)) (volume : Measure I) := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun s => ‖h s‖).bddAbove
    exact Integrable.of_bound ((measurable_of_countable h).comp mf).aestronglyMeasurable M
      (.of_forall fun u => hM ⟨_, rfl⟩)
  have i1 : Integrable (G.indicator fun _ => (1:ℝ)) (volume : Measure I) :=
    (integrable_const _).indicator mG
  have e : ∀ u : I × I, (if (u.1 : ℝ) ≤ r then A else h (f u.2))
      = (G.indicator (fun _ => (1:ℝ)) u.1) * A + (Gᶜ.indicator (fun _ => (1:ℝ)) u.1) * h (f u.2) := by
    intro u
    by_cases hu : (u.1 : ℝ) ≤ r
    · have h1 : u.1 ∈ G := hu
      simp [hu, h1]
    · have h1 : u.1 ∉ G := hu
      simp [hu, h1]
  have i2 : Integrable (Gᶜ.indicator fun _ => (1:ℝ)) (volume : Measure I) :=
    (integrable_const _).indicator mG.compl
  simp_rw [e]
  have a1 : Integrable (fun u : I × I => (G.indicator (fun _ => (1:ℝ)) u.1) * A) :=
    (i1.comp_fst (volume : Measure I)).mul_const A
  have a2 : Integrable (fun u : I × I => (Gᶜ.indicator (fun _ => (1:ℝ)) u.1) * h (f u.2)) :=
    i2.mul_prod ih
  rw [integral_add a1 a2]
  congr 1
  · have := integral_prod_mul (μ := (volume : Measure I)) (ν := (volume : Measure I))
      (G.indicator fun _ => (1:ℝ)) (fun _ => A)
    refine this.trans ?_
    rw [integral_indicator mG]; simp [vG]
  · refine (integral_prod_mul (μ := (volume : Measure I)) (ν := (volume : Measure I))
      (Gᶜ.indicator fun _ => (1:ℝ)) (fun u => h (f u))).trans ?_
    rw [integral_indicator mG.compl]
    simp [probReal_compl_eq_one_sub mG, vG]

theorem seed_prob {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    (volume : Measure (I × I)) {u | (u.1 : ℝ) ≤ r} = ENNReal.ofReal r := by
  have : {u : I × I | (u.1 : ℝ) ≤ r} = Set.Iic (⟨r, r0, r1⟩ : I) ×ˢ Set.univ := by
    ext u; simp [← Subtype.coe_le_coe]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, unitInterval.volume_Iic, measure_univ, mul_one]

end Full
