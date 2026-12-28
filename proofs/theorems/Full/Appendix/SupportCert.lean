import Full.Appendix.SupportRed
import Full.Appendix.SupportLow
import Full.Appendix.SupportPrice

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def sbS (E : Set 𝒳) (p : Dyn 𝒳 T) (γ : Pol 𝒳 T) : Set (𝒳 × Path T) :=
  {y | y.1 ∈ E ∧ mass (p.tab y.1) (γ.tab y.1) y.2 ≠ 0}

theorem sbS_meas {E : Set 𝒳} (hE : MeasurableSet E) (p : Dyn 𝒳 T) (γ : Pol 𝒳 T) : MeasurableSet (sbS E p γ) :=
  (measurable_fst hE).inter (measurableSet_eq_fun (meas_uncurry (f := fun x w => mass (p.tab x) (γ.tab x) w)
    fun w => p.mass_meas γ w) measurable_const).compl

theorem sbS_full {E : Set 𝒳} (hE : MeasurableSet E) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (h : μ Eᶜ = 0) (p : Dyn 𝒳 T) (γ : Pol 𝒳 T) :
    law μ p γ (sbS E p γ)ᶜ = 0 := by
  rw [sb_law_null μ p γ (sbS_meas hE p γ).compl]
  have : ∀ᵐ x ∂μ, x ∈ E := by
    have := measure_eq_zero_iff_ae_notMem.1 h
    filter_upwards [this] with x hx using not_not.1 hx
  filter_upwards [this] with x hx w hw
  by_contra h0
  exact hw ⟨hx, h0⟩

theorem sbX_keep (S : Set (𝒳 × Path T)) (π γ : Pol 𝒳 T) (y : 𝒳 × Path T) :
    1 - sbX S π γ y = S.indicator (fun _ => 1) y * (1 - sbR π γ y) := by unfold sbX; ring

theorem sb_keep_model (S : Set (𝒳 × Path T)) (q : Dyn 𝒳 T) (π γ : Pol 𝒳 T) (x : 𝒳) (w : Path T) :
    mass (q.tab x) (π.tab x) w * (1 - sbX S π γ (x, w)) ≤ mass (q.tab x) (γ.tab x) w := by
  have q0 := fac_nonneg false T _ (q.rows x) w
  have m0 := mass_nonneg (q.rows x) (γ.rows x) w
  rw [sbX_keep]
  by_cases h : (x, w) ∈ S
  · rw [Set.indicator_of_mem h, one_mul]
    have c := sbR_cut π γ (x, w)
    have e1 : mass (q.tab x) (π.tab x) w * (1 - sbR π γ (x, w)) = fac false T (q.tab x) w * (sbD π (x, w) * (1 - sbR π γ (x, w))) := by
      unfold mass sbD; ring
    rw [e1, c]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) q0
  · rw [Set.indicator_of_notMem h, zero_mul, mul_zero]; exact m0

theorem sb_keep_real (E : Set 𝒳) (p p' : Dyn 𝒳 T) (π γ : Pol 𝒳 T) (x : 𝒳) (w : Path T) :
    mass (p'.tab x) (π.tab x) w * (1 - sbX (sbS E p γ) π γ (x, w)) ≤ mass ((sbRedR p p').tab x) (γ.tab x) w := by
  have m0 := mass_nonneg ((sbRedR p p').rows x) (γ.rows x) w
  rw [sbX_keep]
  by_cases h : (x, w) ∈ sbS E p γ
  · rw [Set.indicator_of_mem h, one_mul]
    have c := sbR_cut π γ (x, w)
    have e1 : mass (p'.tab x) (π.tab x) w * (1 - sbR π γ (x, w)) = fac false T (p'.tab x) w * (sbD π (x, w) * (1 - sbR π γ (x, w))) := by
      unfold mass sbD; ring
    rw [e1, c]
    exact sbRed_mass (p.rows x) (p'.rows x) (π.rows x) (γ.rows x) h.2
  · rw [Set.indicator_of_notMem h, zero_mul, mul_zero]; exact m0

theorem sbRedR_ac {μ μ' : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (p p' : Dyn 𝒳 T) (γ : Pol 𝒳 T) (h : μ' ≪ μ) :
    law μ' (sbRedR p p') γ ≪ law μ p γ := sb_ac h fun _ _ => sbRed_mass_zero

theorem sb_recorded_set (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (γ : Pol 𝒳 T) :
    ∃ E : Set 𝒳, MeasurableSet E ∧ μ Eᶜ = 0 ∧ ∀ x ∈ E, ∀ t, Rows false T t →
      Hγ .recorded q μ p γ ≤ ftv (mass (sbRed T (p.tab x) t) (γ.tab x)) (mass (q.tab x) (γ.tab x)) := by
  obtain ⟨H, hH⟩ : ∃ H, H = Hγ .recorded q μ p γ := ⟨_, rfl⟩
  rw [← hH]
  let F : 𝒳 → Tab T → ℝ := fun x t => ftv (mass (sbRed T (p.tab x) t) (γ.tab x)) (mass (q.tab x) (γ.tab x))
  obtain ⟨D, cD, dD⟩ := TopologicalSpace.exists_countable_dense {t : Tab T | Rows false T t}
  have mF : ∀ t : {t : Tab T | Rows false T t}, Measurable fun x => F x t := fun t =>
    ftv_meas (fun w => (sbRedR p (constRule false 𝒳 t.1 t.2)).mass_meas γ w) fun w => q.mass_meas γ w
  have null : ∀ t : {t : Tab T | Rows false T t}, μ {x | F x t < H} = 0 := fun t => by
    by_contra h0
    have mB : MeasurableSet {x | F x t < H} := measurableSet_lt (mF t) measurable_const
    haveI : IsProbabilityMeasure (μ[|{x | F x t < H}]) := cond_isProbabilityMeasure h0
    have ac : μ[|{x | F x t < H}] ≪ μ := cond_absolutelyContinuous
    have h1 := sb_H_le (s := .recorded) (q := q) (sbRedR_ac p (constRule false 𝒳 t.1 t.2) γ ac)
    have h2 : V .recorded q (μ[|{x | F x t < H}]) (sbRedR p (constRule false 𝒳 t.1 t.2)) γ = ∫ x, F x t ∂(μ[|{x | F x t < H}]) :=
      tv_shared _ _ _ _ _
    have c0 : (μ[|{x | F x t < H}]) {x | F x t < H}ᶜ = 0 := by
      have := cond_apply_self (μ := μ) (s := {x | F x t < H}) h0 (measure_ne_top _ _)
      exact (prob_compl_eq_zero_iff mB).2 this
    have i : Integrable (fun x => F x t) (μ[|{x | F x t < H}]) := Integrable.of_bound (mF t).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_of_nonneg (ftv_nonneg _ _)]
      exact ftv_le_one _ (q.rows x) (sbRed_rows T _ _ (p.rows x) t.2) (γ.rows x))
    obtain ⟨x, hx, hx'⟩ := exists_notMem_null_integral_le i c0
    have h3 : F x t < H := not_not.1 hx
    rw [h2, ← hH] at h1
    linarith
  refine ⟨⋂ t ∈ D, {x | F x t < H}ᶜ, .biInter cD fun t _ => (measurableSet_lt (mF t) measurable_const).compl, ?_, fun x hx t ht => ?_⟩
  · rw [Set.compl_iInter₂]
    simp only [compl_compl]
    exact (measure_biUnion_null_iff cD).2 fun t _ => null t
  · have hD : ∀ t ∈ D, H ≤ F x t := fun t h => not_lt.1 (Set.mem_iInter₂.1 hx t h)
    have cF : Continuous fun t : {t : Tab T | Rows false T t} => F x t := by
      refine continuous_finsetSum _ fun w _ => Continuous.max ?_ continuous_const
      refine Continuous.sub ?_ continuous_const
      exact (((fac_cont false T w).comp (sbRed_cont T (p.tab x))).mul continuous_const).comp continuous_subtypeVal
    have cl : IsClosed {t : {t : Tab T | Rows false T t} | H ≤ F x t} := isClosed_le continuous_const cF
    obtain ⟨t', et⟩ : ∃ t' : {t : Tab T | Rows false T t}, t'.1 = t := ⟨⟨t, ht⟩, rfl⟩
    have key : t' ∈ {t : {t : Tab T | Rows false T t} | H ≤ F x t} := (cl.closure_subset_iff.2 hD) (dD t')
    have key' : H ≤ F x t'.1 := key
    rw [et] at key'
    exact key'

theorem sb_H_le_one {s : Start 𝒳} (hs : s.Prob) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (γ : Pol 𝒳 T) :
    Hγ s q μ p γ ≤ 1 := (sb_H_le_V s q μ p γ).trans (sb_V_le_one hs q μ p γ)

theorem sb_cert_recorded (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (γ : Pol 𝒳 T) :
    ∃ S : Set (𝒳 × Path T), MeasurableSet S ∧ law μ p γ Sᶜ = 0 ∧
      ∀ (μ' : Measure 𝒳) [IsProbabilityMeasure μ'] (p' : Dyn 𝒳 T) (π : Pol 𝒳 T),
        Hγ .recorded q μ p γ - ∫ y, sbX S π γ y ∂(law μ' p' π) ≤ V .recorded q μ' p' π := by
  obtain ⟨E, mE, E0, hE⟩ := sb_recorded_set q μ p γ
  have H1 := sb_H_le_one (s := .recorded) (fun ν h => by cases h) q μ p γ
  generalize Hγ .recorded q μ p γ = H at hE H1 ⊢
  have mS := sbS_meas mE p γ
  refine ⟨sbS E p γ, mS, sbS_full mE μ E0 p γ, fun μ' _ p' π => ?_⟩
  have hX := sbX_mem (sbS E p γ) π γ
  have mX := sbX_meas mS π γ

  have pt : ∀ x, H - ∑ w, mass (p'.tab x) (π.tab x) w * sbX (sbS E p γ) π γ (x, w)
      ≤ ftv (mass (p'.tab x) (π.tab x)) (mass (q.tab x) (π.tab x)) := fun x => by
    have z0 := mass_nonneg (p'.rows x) (π.rows x)
    have z1 := mass_sum T _ _ (p'.rows x) (π.rows x)
    by_cases hx : x ∈ E
    · obtain ⟨v, hv, ev⟩ := ftv_test (mass (sbRed T (p.tab x) (p'.tab x)) (γ.tab x)) (mass (q.tab x) (γ.tab x))
      have hH := hE x hx _ (p'.rows x)
      rw [← ev] at hH
      have v01 := fun w => mem_cube hv w
      have r1 : ∑ w, mass (sbRed T (p.tab x) (p'.tab x)) (γ.tab x) w = 1 := mass_sum T _ _ ((sbRedR p p').rows x) (γ.rows x)
      have t1 : (fun w => (1 - sbX (sbS E p γ) π γ (x, w)) * v w) ∈ Cube (Path T) := fun w _ =>
        ⟨mul_nonneg (by linarith [(hX (x, w)).2]) (v01 w).1,
          mul_le_one_real (by linarith [(hX (x, w)).1]) (v01 w).1 (v01 w).2⟩
      refine le_trans ?_ (test_le_ftv _ _ t1)
      have each : ∀ w, mass (p'.tab x) (π.tab x) w * (1 - sbX (sbS E p γ) π γ (x, w))
          - mass (sbRed T (p.tab x) (p'.tab x)) (γ.tab x) w * (1 - v w) - mass (q.tab x) (γ.tab x) w * v w
          ≤ (mass (p'.tab x) (π.tab x) w - mass (q.tab x) (π.tab x) w) * ((1 - sbX (sbS E p γ) π γ (x, w)) * v w) := fun w => by
        have k1 := mul_le_mul_of_nonneg_right (sb_keep_real E p p' π γ x w) (by linarith [(v01 w).2] : 0 ≤ 1 - v w)
        have k2 := mul_le_mul_of_nonneg_right (sb_keep_model (sbS E p γ) q π γ x w) (v01 w).1
        change _ ≤ mass (sbRed T (p.tab x) (p'.tab x)) (γ.tab x) w * (1 - v w) at k1
        nlinarith
      refine le_trans ?_ (Finset.sum_le_sum fun w _ => each w)
      have s1 : ∑ w, (mass (p'.tab x) (π.tab x) w * (1 - sbX (sbS E p γ) π γ (x, w))
          - mass (sbRed T (p.tab x) (p'.tab x)) (γ.tab x) w * (1 - v w) - mass (q.tab x) (γ.tab x) w * v w)
          = (∑ w, mass (p'.tab x) (π.tab x) w - ∑ w, mass (p'.tab x) (π.tab x) w * sbX (sbS E p γ) π γ (x, w))
            - ∑ w, mass (sbRed T (p.tab x) (p'.tab x)) (γ.tab x) w
            + ∑ w, (mass (sbRed T (p.tab x) (p'.tab x)) (γ.tab x) w - mass (q.tab x) (γ.tab x) w) * v w := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [s1, z1, r1]; linarith
    · have : ∀ w, sbX (sbS E p γ) π γ (x, w) = 1 := fun w => by
        have hn : (x, w) ∉ sbS E p γ := fun h => hx h.1
        unfold sbX; rw [Set.indicator_of_notMem hn]; ring
      simp_rw [this, mul_one, z1]
      linarith [ftv_nonneg (mass (p'.tab x) (π.tab x)) (mass (q.tab x) (π.tab x))]
  have eV : V .recorded q μ' p' π = ∫ x, ftv (mass (p'.tab x) (π.tab x)) (mass (q.tab x) (π.tab x)) ∂μ' := tv_shared _ _ _ _ _
  rw [eV, int_law μ' p' π mX fun y => unit_abs (hX y)]
  have mI := sbK_meas p' π mX
  have hI := sbK_mem p' π hX
  have iI : Integrable (fun x => ∑ w, mass (p'.tab x) (π.tab x) w * sbX (sbS E p γ) π γ (x, w)) μ' := unit_int mI hI μ'
  have e1 : H - ∫ x, ∑ w, mass (p'.tab x) (π.tab x) w * sbX (sbS E p γ) π γ (x, w) ∂μ'
      = ∫ x, (H - ∑ w, mass (p'.tab x) (π.tab x) w * sbX (sbS E p γ) π γ (x, w)) ∂μ' := by
    rw [integral_sub (integrable_const _) iI]; simp
  rw [e1]
  refine integral_mono ((integrable_const _).sub iI) ?_ pt
  exact Integrable.of_bound (ftv_meas (fun w => p'.mass_meas π w) fun w => q.mass_meas π w).aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_of_nonneg (ftv_nonneg _ _)]
    exact ftv_le_one _ (q.rows x) (p'.rows x) (π.rows x))

end Full
