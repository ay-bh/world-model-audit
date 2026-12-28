import Full.Appendix.Sweep2

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

set_option linter.unusedSectionVars false
noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] {T : Tree}

def sw_f (φ : Guess 𝒳 T) (y : 𝒳 × Path T) : ℝ := φ (y.1, (y.2, false))

def sw_G (φ : Guess 𝒳 T) (y : 𝒳 × Path T) : ℝ := φ (y.1, (y.2, true))

theorem sw_f_meas {φ : Guess 𝒳 T} (mφ : Measurable φ) : Measurable (sw_f φ) :=
  meas_uncurry (f := fun x w => φ (x, (w, false))) fun w => slice_meas mφ (w, false)
theorem sw_G_meas {φ : Guess 𝒳 T} (mφ : Measurable φ) : Measurable (sw_G φ) :=
  meas_uncurry (f := fun x w => φ (x, (w, true))) fun w => slice_meas mφ (w, true)

theorem sw_near {D G g f f' : ℝ} (hD : D ∈ Set.Icc (0:ℝ) 1) (hG : G ∈ Set.Icc (0:ℝ) 1) (hf : f ∈ Set.Icc (0:ℝ) 1)
    (hf' : f' ∈ Set.Icc (0:ℝ) 1) (hg : g ∈ Set.Icc (0:ℝ) 1) :
    g * (D * f') - (|f - f'| + |G - D|) ≤ g * (min D G * f) ∧ g * (G * f) ≤ g * (D * f') + (|f - f'| + |G - D|) := by
  have a0 := abs_nonneg (f - f'); have b0 := abs_nonneg (G - D)
  have a1 := neg_abs_le (f - f'); have a2 := le_abs_self (f - f')
  have b1 := neg_abs_le (G - D); have b2 := le_abs_self (G - D)
  have k : D * f' - (|f - f'| + |G - D|) ≤ min D G * f := by
    have m : D - |G - D| ≤ min D G := le_min (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right m hf.1
    nlinarith [mul_le_mul_of_nonneg_left a1 hD.1, mul_nonneg a0 (sub_nonneg.2 hD.2), mul_nonneg b0 (sub_nonneg.2 hf.2)]
  have k' : G * f ≤ D * f' + (|f - f'| + |G - D|) := by
    nlinarith [mul_le_mul_of_nonneg_right b2 hf.1, mul_le_mul_of_nonneg_left a2 hD.1, mul_nonneg a0 (sub_nonneg.2 hD.2),
      mul_nonneg b0 (sub_nonneg.2 hf.2)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left k hg.1, mul_nonneg (add_nonneg a0 b0) (sub_nonneg.2 hg.2)]
  · nlinarith [mul_le_mul_of_nonneg_left k' hg.1, mul_nonneg (add_nonneg a0 b0) (sub_nonneg.2 hg.2)]

theorem sw_tight (s : Start 𝒳) (hs : s.Prob) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    ∃ (m : Measure (𝒳 × (Path T × Bool))) (v : Guess 𝒳 T), IsFiniteMeasure m ∧ Measurable v ∧
      (∀ y, v y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ φ : Guess 𝒳 T, Measurable φ → (∀ y, φ y ∈ Set.Icc (0:ℝ) 1) →
        V s q μ p π - ∫ y, |φ y - v y| ∂m ≤ ∫ x, sw_J (sw_f φ) (sw_G φ) p π x ∂μ - ∫ x, sw_c0 q (sw_f φ) (sw_G φ) x ∂(s.law μ) := by
  have hν := start_prob' s hs μ
  obtain ⟨g, mg, hg, _, eV⟩ := best_event μ (s.law μ) q p π
  let v : Guess 𝒳 T := fun y => if y.2.2 then sw_D π (y.1, y.2.1) else g (y.1, y.2.1)
  have mv : Measurable v := by
    refine meas_uncurry (f := fun x (r : Path T × Bool) => if r.2 then sw_D π (x, r.1) else g (x, r.1)) ?_
    rintro ⟨w, b⟩
    cases b
    · exact slice_meas mg w
    · exact slice_meas (sw_D_meas π) w
  have hv : ∀ y, v y ∈ Set.Icc (0:ℝ) 1 := by
    rintro ⟨x, w, b⟩
    cases b
    · exact hg (x, w)
    · exact sw_D_mem π (x, w)
  have fin : ∀ ρ : Measure 𝒳, IsProbabilityMeasure ρ →
      IsFiniteMeasure (dens ρ fun (_ : 𝒳) (_ : Path T × Bool) => ENNReal.ofReal 1) := fun ρ _ =>
    dens_finite ρ (fun _ => measurable_const) (fun _ _ => le_rfl)
  have f1 := fin μ inferInstance
  have f2 := fin (s.law μ) hν
  refine ⟨(dens μ fun _ _ => ENNReal.ofReal 1) + dens (s.law μ) fun _ _ => ENNReal.ofReal 1, v, inferInstance,
    mv, hv, fun φ mφ hφ => ?_⟩
  have mD : Measurable fun y => |φ y - v y| := (mφ.sub mv).abs
  have hD : ∀ y, |φ y - v y| ∈ Set.Icc (0:ℝ) 1 := fun y => diff_unit (hφ y) (hv y)
  have iD : ∀ ρ : Measure 𝒳, IsProbabilityMeasure ρ → Integrable (fun x => ∑ r : Path T × Bool, 1 * |φ (x, r) - v (x, r)|) ρ :=
    fun ρ _ => fiber_int ρ (z := fun _ _ => 1) (g := fun x r => |φ (x, r) - v (x, r)|) (fun _ => measurable_const) (fun _ _ => zero_le_one)
      (fun _ _ => le_rfl) (fun r => slice_meas mD r) fun x r => unit_abs (hD (x, r))
  rw [integral_add_measure (unit_int mD hD _) (unit_int mD hD _),
    int_dens μ (fun _ => measurable_const) (fun _ _ => zero_le_one) (integrable_const 1) (fun _ _ => le_rfl) mD fun y => unit_abs (hD y),
    int_dens (s.law μ) (fun _ => measurable_const) (fun _ _ => zero_le_one) (integrable_const 1) (fun _ _ => le_rfl) mD fun y => unit_abs (hD y)]
  have parts : ∀ x, ∑ w, (|sw_f φ (x, w) - g (x, w)| + |sw_G φ (x, w) - sw_D π (x, w)|) = ∑ r : Path T × Bool, 1 * |φ (x, r) - v (x, r)| := by
    intro x
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_bool, add_comm, one_mul, one_mul]; rfl
  have hf : ∀ y, sw_f φ y ∈ Set.Icc (0:ℝ) 1 := fun _ => hφ _
  have hG : ∀ y, sw_G φ y ∈ Set.Icc (0:ℝ) 1 := fun _ => hφ _
  have j1 := fiber_int μ (g := fun x w => g (x, w)) (p.mass_meas π) (fun x => mass_nonneg (p.rows x) (π.rows x))
    (fun x => mass_le_one (p.rows x) (π.rows x)) (fun w => slice_meas mg w) fun x w => unit_abs (hg (x, w))
  have j2 := fiber_int (s.law μ) (g := fun x w => g (x, w)) (q.mass_meas π) (fun x => mass_nonneg (q.rows x) (π.rows x))
    (fun x => mass_le_one (q.rows x) (π.rows x)) (fun w => slice_meas mg w) fun x w => unit_abs (hg (x, w))
  have h1 : ∫ x, ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) ∂μ - ∫ x, ∑ r : Path T × Bool, 1 * |φ (x, r) - v (x, r)| ∂μ
      ≤ ∫ x, sw_J (sw_f φ) (sw_G φ) p π x ∂μ := by
    rw [← integral_sub j1 (iD μ inferInstance)]
    refine integral_mono (j1.sub (iD μ inferInstance)) (sw_J_int (sw_f_meas mφ) (sw_G_meas mφ) hf hG p π μ) fun x => ?_
    change ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) - ∑ r : Path T × Bool, 1 * |φ (x, r) - v (x, r)| ≤ _
    rw [← parts x, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have := (sw_near (sw_D_mem π (x, w)) (hG (x, w)) (hf (x, w)) (hg (x, w))
      ⟨fac_nonneg false T _ (p.rows x) w, fac_le_one false T _ (p.rows x) w⟩).1
    rw [← mul_assoc] at this; exact this
  have h2 : ∫ x, sw_c0 q (sw_f φ) (sw_G φ) x ∂(s.law μ) ≤ ∫ x, ∑ w, mass (q.tab x) (π.tab x) w * g (x, w) ∂(s.law μ)
      + ∫ x, ∑ r : Path T × Bool, 1 * |φ (x, r) - v (x, r)| ∂(s.law μ) := by
    rw [← integral_add j2 (iD _ hν)]
    refine integral_mono (sw_c0_int (sw_f_meas mφ) (sw_G_meas mφ) hf hG q _) (j2.add (iD _ hν)) fun x => ?_
    change _ ≤ ∑ w, mass (q.tab x) (π.tab x) w * g (x, w) + ∑ r : Path T × Bool, 1 * |φ (x, r) - v (x, r)|
    rw [← parts x, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have := (sw_near (sw_D_mem π (x, w)) (hG (x, w)) (hf (x, w)) (hg (x, w))
      ⟨fac_nonneg false T _ (q.rows x) w, fac_le_one false T _ (q.rows x) w⟩).2
    rw [← mul_assoc _ (sw_D π (x, w))] at this; exact this
  have h3 : V s q μ p π = _ := eV
  linarith

end Full
