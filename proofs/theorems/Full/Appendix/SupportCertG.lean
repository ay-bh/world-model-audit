import Full.Appendix.SupportCert

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem sb_ac' {μ μ' : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {p p' : Dyn 𝒳 T} {γ : Pol 𝒳 T} (h1 : μ' ≪ μ)
    (h2 : ∀ᵐ x ∂μ', ∀ w, mass (p.tab x) (γ.tab x) w = 0 → mass (p'.tab x) (γ.tab x) w = 0) : law μ' p' γ ≪ law μ p γ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h => ?_
  rw [sb_law_null μ p γ hA] at h
  rw [sb_law_null μ' p' γ hA]
  filter_upwards [h1.ae_le h, h2] with x hx hx' w hw using hx' w (hx w hw)

theorem sb_split (ρ μ : Measure 𝒳) [IsFiniteMeasure ρ] [IsFiniteMeasure μ] :
    ∃ (E : Set 𝒳) (r : 𝒳 → ℝ), MeasurableSet E ∧ μ Eᶜ = 0 ∧ Measurable r ∧ (∀ x, 0 ≤ r x) ∧
      ρ.restrict E = μ.withDensity fun x => ENNReal.ofReal (r x) := by
  obtain ⟨N, mN, h1, h2⟩ : ∃ N, MeasurableSet N ∧ ρ.singularPart μ N = 0 ∧ μ Nᶜ = 0 := Measure.mutuallySingular_singularPart ρ μ
  refine ⟨N, fun x => (ρ.rnDeriv μ x).toReal, mN, h2, (Measure.measurable_rnDeriv ρ μ).ennreal_toReal, fun x => ENNReal.toReal_nonneg, ?_⟩
  have e1 : (ρ.singularPart μ).restrict N = 0 := Measure.restrict_eq_zero.2 h1
  have e2 : μ.restrict N = μ := Measure.restrict_eq_self_of_ae_mem (by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with x hx using not_not.1 hx)
  conv_lhs => rw [Measure.haveLebesgueDecomposition_add ρ μ]
  rw [Measure.restrict_add, e1, zero_add, restrict_withDensity mN, e2]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top ρ μ] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

theorem sb_cert_generated [StandardBorelSpace 𝒳] (ν : Measure 𝒳) [IsProbabilityMeasure ν] (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (p : Dyn 𝒳 T) (γ : Pol 𝒳 T) :
    ∃ S : Set (𝒳 × Path T), MeasurableSet S ∧ law μ p γ Sᶜ = 0 ∧
      ∀ (μ' : Measure 𝒳) [IsProbabilityMeasure μ'] (p' : Dyn 𝒳 T) (π : Pol 𝒳 T),
        Hγ (.generated ν) q μ p γ - ∫ y, sbX S π γ y ∂(law μ' p' π) ≤ V (.generated ν) q μ' p' π := by
  classical
  obtain ⟨E, rν, mE, E0, mrν, rν0, eν⟩ := sb_split ν μ
  have mS := sbS_meas mE p γ
  refine ⟨sbS E p γ, mS, sbS_full mE μ E0 p γ, fun μ' _ p' π => ?_⟩
  have hX := sbX_mem (sbS E p γ) π γ
  have mX := sbX_meas mS π γ
  obtain ⟨E1, r, mE1, E10, mr, r0, er⟩ := sb_split μ' μ

  have νN : ν (E \ E1) = 0 := by
    have h1 : μ (E \ E1) = 0 := measure_mono_null (fun x hx => hx.2) E10
    have h2 : (ν.restrict E) (E \ E1) = 0 := by rw [eν]; exact withDensity_absolutelyContinuous _ _ h1
    rwa [Measure.restrict_apply (mE.diff mE1), Set.inter_eq_left.2 Set.sdiff_subset] at h2
  have eA : μ'.restrict (E ∩ E1) = μ.withDensity fun x => ENNReal.ofReal (r x) := by
    rw [← Measure.restrict_restrict mE, er, restrict_withDensity mE, Measure.restrict_eq_self_of_ae_mem]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 E0] with x hx using not_not.1 hx

  have rl : ∫⁻ x, ENNReal.ofReal (r x) ∂μ ≤ 1 := by
    have h1 : (μ'.restrict (E ∩ E1)) Set.univ = ∫⁻ x, ENNReal.ofReal (r x) ∂μ := by
      rw [eA, withDensity_apply _ .univ, setLIntegral_univ]
    rw [← h1, Measure.restrict_apply_univ]; exact prob_le_one
  obtain ⟨c, hc⟩ : ∃ c, c = (∫⁻ x, ENNReal.ofReal (r x) ∂μ).toReal := ⟨_, rfl⟩
  have hc' : ENNReal.ofReal c = ∫⁻ x, ENNReal.ofReal (r x) ∂μ := by
    rw [hc]; exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top rl)
  have c0 : 0 ≤ c := hc ▸ ENNReal.toReal_nonneg
  have c1 : c ≤ 1 := by
    have : ENNReal.ofReal c ≤ ENNReal.ofReal 1 := by rw [hc', ENNReal.ofReal_one]; exact rl
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 this
  have b0 : 0 ≤ 1 - c := by linarith
  have ir : Integrable r μ := by
    refine ⟨mr.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall r0)]
    exact rl.trans_lt ENNReal.one_lt_top

  let u : 𝒳 → ℝ := fun _ => 1 - c
  have mu : Measurable u := measurable_const
  let μ1 : Measure 𝒳 := μ.withDensity fun x => ENNReal.ofReal (r x + u x)
  let p1 : Dyn 𝒳 T := sbMix mr mu r0 (fun _ => b0) (sbRedR p p') p
  have mru : Measurable fun x => r x + u x := mr.add mu
  have w0 : ∀ x, 0 ≤ r x + u x := fun x => add_nonneg (r0 x) b0
  haveI hp1 : IsProbabilityMeasure μ1 := by
    constructor
    rw [withDensity_apply _ .univ, setLIntegral_univ]
    have : ∀ x, ENNReal.ofReal (r x + u x) = ENNReal.ofReal (r x) + ENNReal.ofReal (1 - c) := fun x => ENNReal.ofReal_add (r0 x) b0
    simp_rw [this]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, ← hc', ← ENNReal.ofReal_add c0 b0,
      add_sub_cancel, ENNReal.ofReal_one]
  have mm : ∀ x w, (r x + u x) * mass (p1.tab x) (γ.tab x) w
      = r x * mass ((sbRedR p p').tab x) (γ.tab x) w + u x * mass (p.tab x) (γ.tab x) w := fun x w =>
    sbMix_mass mr mu r0 (fun _ => b0) (sbRedR p p') p γ x w
  have ac : law μ1 p1 γ ≪ law μ p γ := by
    refine sb_ac' (withDensity_absolutelyContinuous _ _) ?_
    rw [ae_withDensity_iff mru.ennreal_ofReal]
    refine .of_forall fun x hx w h0 => ?_
    have hx' : r x + u x ≠ 0 := fun h => hx (by change ENNReal.ofReal (r x + u x) = 0; rw [h, ENNReal.ofReal_zero])
    have := mm x w
    rw [h0, show mass ((sbRedR p p').tab x) (γ.tab x) w = 0 from sbRed_mass_zero h0, mul_zero, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hx'
  have hH := sb_H_le (s := .generated ν) (q := q) ac
  obtain ⟨v, mv, hv, -, ev⟩ := best_event μ1 ν q p1 γ
  change _ ≤ tv (law μ1 p1 γ) (law ν q γ) at hH
  rw [ev] at hH
  have v1 : ∀ y, 1 - v y ∈ Set.Icc (0:ℝ) 1 := fun y => ⟨by linarith [(hv y).2], by linarith [(hv y).1]⟩
  have mv1 : Measurable fun y => 1 - v y := measurable_const.sub mv
  let G : 𝒳 → ℝ := sbK (sbRedR p p') γ fun y => 1 - v y
  have mG : Measurable G := sbK_meas _ γ mv1
  have hG : ∀ x, G x ∈ Set.Icc (0:ℝ) 1 := sbK_mem _ γ v1

  have s1 : ∫ x in E ∩ E1, G x ∂μ' ≤ 1 - ∫ x, ∑ w, mass (p1.tab x) (γ.tab x) w * v (x, w) ∂μ1 := by
    have e1 : 1 - ∫ x, ∑ w, mass (p1.tab x) (γ.tab x) w * v (x, w) ∂μ1 = ∫ x, sbK p1 γ (fun y => 1 - v y) x ∂μ1 := by
      have i1 : Integrable (fun x => ∑ w, mass (p1.tab x) (γ.tab x) w * v (x, w)) μ1 :=
        unit_int (sbK_meas p1 γ mv) (sbK_mem p1 γ hv) μ1
      have e : (fun x => sbK p1 γ (fun y => 1 - v y) x) = fun x => 1 - ∑ w, mass (p1.tab x) (γ.tab x) w * v (x, w) := by
        funext x
        unfold sbK
        simp_rw [mul_sub, mul_one]
        rw [Finset.sum_sub_distrib, mass_sum T _ _ (p1.rows x) (γ.rows x)]
      rw [e, integral_sub (integrable_const _) i1]; simp
    rw [e1, eA, int_density μ mr r0, int_density μ mru w0]
    have bdd : ∀ (g : 𝒳 → ℝ), Measurable g → (∀ x, g x ∈ Set.Icc (0:ℝ) 1) → ∀ (t : 𝒳 → ℝ), Measurable t → (∀ x, 0 ≤ t x) → Integrable t μ →
        Integrable (fun x => t x * g x) μ := fun g mg hg t mt t0 it =>
      it.mono' (mt.mul mg).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (t0 x) (hg x).1)]; exact mul_le_of_le_one_right (t0 x) (hg x).2)
    refine integral_mono (bdd G mG hG r mr r0 ir)
      (bdd _ (sbK_meas p1 γ mv1) (sbK_mem p1 γ v1) _ mru w0 (ir.add (integrable_const _))) fun x => ?_
    change r x * ∑ w, mass ((sbRedR p p').tab x) (γ.tab x) w * (1 - v (x, w)) ≤ (r x + u x) * ∑ w, mass (p1.tab x) (γ.tab x) w * (1 - v (x, w))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_assoc, ← mul_assoc, mm]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg b0 (mass_nonneg (p.rows x) (γ.rows x) w)]) (v1 _).1

  let v' : 𝒳 × Path T → ℝ := fun y => if y.1 ∈ E \ E1 then 1 else v y
  have mv' : Measurable v' := Measurable.ite (measurable_fst (mE.diff mE1)) measurable_const mv
  have hv' : ∀ y, v' y ∈ Set.Icc (0:ℝ) 1 := fun y => by simp only [v']; split_ifs; exacts [⟨zero_le_one, le_rfl⟩, hv y]
  have keep : ∀ y, 1 - sbX (sbS E p γ) π γ y ∈ Set.Icc (0:ℝ) 1 := fun y => ⟨by linarith [(hX y).2], by linarith [(hX y).1]⟩
  have prod01 : ∀ {f g : 𝒳 × Path T → ℝ}, (∀ y, f y ∈ Set.Icc (0:ℝ) 1) → (∀ y, g y ∈ Set.Icc (0:ℝ) 1) → ∀ y, f y * g y ∈ Set.Icc (0:ℝ) 1 :=
    fun hf hg y => ⟨mul_nonneg (hf y).1 (hg y).1, mul_le_one_real (hf y).2 (hg y).1 (hg y).2⟩
  have mk : Measurable fun y => 1 - sbX (sbS E p γ) π γ y := measurable_const.sub mX
  have mkv : Measurable fun y => (1 - sbX (sbS E p γ) π γ y) * v' y := mk.mul mv'
  have key := test_le_tv (law μ' p' π) (law ν q π) mkv (prod01 keep hv')
  have q1 : ∫ y, (1 - sbX (sbS E p γ) π γ y) * v' y ∂(law ν q π) ≤ ∫ x, ∑ w, mass (q.tab x) (γ.tab x) w * v (x, w) ∂ν := by
    rw [int_law ν q π mkv fun y => unit_abs (prod01 keep hv' y)]
    have e2 : ∫ x, ∑ w, mass (q.tab x) (γ.tab x) w * v (x, w) ∂ν = ∫ x, sbK q γ v' x ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 νN] with x hx
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [v']; rw [ite_eq_right hx]
    rw [e2]
    refine integral_mono (unit_int (sbK_meas q π mkv) (sbK_mem q π (prod01 keep hv')) ν)
      (unit_int (sbK_meas q γ mv') (sbK_mem q γ hv') ν) fun x => Finset.sum_le_sum fun w _ => ?_
    have := mul_le_mul_of_nonneg_right (sb_keep_model (sbS E p γ) q π γ x w) (hv' (x, w)).1
    change mass (q.tab x) (π.tab x) w * ((1 - sbX (sbS E p γ) π γ (x, w)) * v' (x, w)) ≤ _
    rwa [← mul_assoc]
  have q2 : 1 - ∫ y, sbX (sbS E p γ) π γ y ∂(law μ' p' π) - ∫ x in E ∩ E1, G x ∂μ'
      ≤ ∫ y, (1 - sbX (sbS E p γ) π γ y) * v' y ∂(law μ' p' π) := by
    have v1' : ∀ y, 1 - v' y ∈ Set.Icc (0:ℝ) 1 := fun y => ⟨by linarith [(hv' y).2], by linarith [(hv' y).1]⟩
    have mv1' : Measurable fun y => 1 - v' y := measurable_const.sub mv'
    have mkv1 : Measurable fun y => (1 - sbX (sbS E p γ) π γ y) * (1 - v' y) := mk.mul mv1'
    have e3 : ∫ y, (1 - sbX (sbS E p γ) π γ y) * v' y ∂(law μ' p' π)
        = 1 - ∫ y, sbX (sbS E p γ) π γ y ∂(law μ' p' π) - ∫ y, (1 - sbX (sbS E p γ) π γ y) * (1 - v' y) ∂(law μ' p' π) := by
      have i1 := unit_int mX hX (law μ' p' π)
      have i2 := unit_int mkv1 (prod01 keep v1') (law μ' p' π)
      have e4 : (fun y => (1 - sbX (sbS E p γ) π γ y) * v' y)
          = fun y => (1 - sbX (sbS E p γ) π γ y) - (1 - sbX (sbS E p γ) π γ y) * (1 - v' y) := by funext y; ring
      have i3 : Integrable (fun y => 1 - sbX (sbS E p γ) π γ y) (law μ' p' π) := (integrable_const 1).sub i1
      rw [e4, integral_sub i3 i2, integral_sub (integrable_const 1) i1]; simp
    rw [e3]
    refine sub_le_sub_left ?_ _
    rw [int_law μ' p' π mkv1 fun y => unit_abs (prod01 keep v1' y), ← integral_indicator (mE.inter mE1)]
    refine integral_mono (unit_int (sbK_meas p' π mkv1) (sbK_mem p' π (prod01 keep v1')) μ')
      ((unit_int mG hG μ').indicator (mE.inter mE1)) fun x => ?_
    change ∑ w, mass (p'.tab x) (π.tab x) w * ((1 - sbX (sbS E p γ) π γ (x, w)) * (1 - v' (x, w))) ≤ (E ∩ E1).indicator G x
    by_cases hx : x ∈ E
    · by_cases hx1 : x ∈ E1
      · rw [Set.indicator_of_mem (show x ∈ E ∩ E1 from ⟨hx, hx1⟩)]
        refine Finset.sum_le_sum fun w _ => ?_
        have : v' (x, w) = v (x, w) := by simp only [v']; rw [ite_eq_right fun h => h.2 hx1]
        rw [this, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (sb_keep_real E p p' π γ x w) (v1 _).1
      · rw [Set.indicator_of_notMem (show x ∉ E ∩ E1 from fun h => hx1 h.2)]
        refine (Finset.sum_eq_zero fun w _ => ?_).le
        have : v' (x, w) = 1 := by simp only [v']; rw [ite_eq_left ⟨hx, hx1⟩]
        rw [this]; ring
    · rw [Set.indicator_of_notMem (show x ∉ E ∩ E1 from fun h => hx h.1)]
      refine (Finset.sum_eq_zero fun w _ => ?_).le
      have hn : (x, w) ∉ sbS E p γ := fun h => hx h.1
      rw [sbX_keep, Set.indicator_of_notMem hn]; ring
  change _ ≤ tv (law μ' p' π) (law ν q π)
  linarith

end Full
