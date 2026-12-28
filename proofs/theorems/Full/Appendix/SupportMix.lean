import Full.Rates
import Full.Appendix.SupportProb

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem sbMix_meas : ∀ T : Tree, Measurable fun z : (ℝ × ℝ) × (Tab T × Tab T) => mix T z.1.1 z.1.2 z.2.1 z.2.2
  | .leaf => measurable_const
  | .node c k f => by
    have ma : Measurable fun z : (ℝ × ℝ) × (Tab (.node c k f) × Tab (.node c k f)) => z.1.1 := measurable_fst.comp measurable_fst
    have mb : Measurable fun z : (ℝ × ℝ) × (Tab (.node c k f) × Tab (.node c k f)) => z.1.2 := measurable_snd.comp measurable_fst
    have mp : Measurable fun z : (ℝ × ℝ) × (Tab (.node c k f) × Tab (.node c k f)) => z.2.1 := measurable_fst.comp measurable_snd
    have mq : Measurable fun z : (ℝ × ℝ) × (Tab (.node c k f) × Tab (.node c k f)) => z.2.2 := measurable_snd.comp measurable_snd
    have p1 : ∀ i, Measurable fun z : (ℝ × ℝ) × (Tab (.node c k f) × Tab (.node c k f)) => z.2.1.1 i := fun i =>
      (measurable_pi_apply i).comp ((meas_row f).comp mp)
    have q1 : ∀ i, Measurable fun z : (ℝ × ℝ) × (Tab (.node c k f) × Tab (.node c k f)) => z.2.2.1 i := fun i =>
      (measurable_pi_apply i).comp ((meas_row f).comp mq)
    have ch : ∀ i, Measurable fun z : (ℝ × ℝ) × (Tab (.node c k f) × Tab (.node c k f)) => (z.2.1.2 i, z.2.2.2 i) := fun i =>
      ((meas_child f i).comp mp).prodMk ((meas_child f i).comp mq)
    refine Measurable.prodMk ?_ (Measurable.of_eval fun i => ?_)
    · cases c with
      | true => exact measurable_const
      | false =>
        exact Measurable.of_eval fun i => Measurable.ite (measurableSet_eq_fun (ma.add mb) measurable_const) (p1 i)
          (((ma.mul (p1 i)).add (mb.mul (q1 i))).div (ma.add mb))
    · cases c with
      | true => exact (sbMix_meas (f i)).comp ((ma.prodMk mb).prodMk (ch i))
      | false => exact (sbMix_meas (f i)).comp (((ma.mul (p1 i)).prodMk (mb.mul (q1 i))).prodMk (ch i))

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def sbMix {a b : 𝒳 → ℝ} (ma : Measurable a) (mb : Measurable b) (a0 : ∀ x, 0 ≤ a x) (b0 : ∀ x, 0 ≤ b x) (p p' : Dyn 𝒳 T) : Dyn 𝒳 T where
  tab x := mix T (a x) (b x) (p.tab x) (p'.tab x)
  meas := (sbMix_meas T).comp ((ma.prodMk mb).prodMk (p.meas.prodMk p'.meas))
  rows x := mix_rows T _ _ _ _ (a0 x) (b0 x) (p.rows x) (p'.rows x)

section
variable {a b : 𝒳 → ℝ} (ma : Measurable a) (mb : Measurable b) (a0 : ∀ x, 0 ≤ a x) (b0 : ∀ x, 0 ≤ b x) (p p' : Dyn 𝒳 T)

theorem sbMix_mass (γ : Pol 𝒳 T) (x : 𝒳) (w : Path T) :
    (a x + b x) * mass ((sbMix ma mb a0 b0 p p').tab x) (γ.tab x) w
      = a x * mass (p.tab x) (γ.tab x) w + b x * mass (p'.tab x) (γ.tab x) w := by
  have h := mix_fac T (a x) (b x) (p.tab x) (p'.tab x) (a0 x) (b0 x) (p.rows x) (p'.rows x) w
  change (a x + b x) * (fac false T (mix T (a x) (b x) (p.tab x) (p'.tab x)) w * fac true T (γ.tab x) w) = _
  rw [← mul_assoc, h]; unfold mass; ring

theorem sbMix_law (μ : Measure 𝒳) [SigmaFinite μ] (γ : Pol 𝒳 T) :
    law (μ.withDensity fun x => ENNReal.ofReal (a x + b x)) (sbMix ma mb a0 b0 p p') γ
      = dens μ fun x w => ENNReal.ofReal (a x * mass (p.tab x) (γ.tab x) w + b x * mass (p'.tab x) (γ.tab x) w) := by
  rw [law_dens μ (s := fun x => a x + b x) (ma.add mb) (fun x => add_nonneg (a0 x) (b0 x))]
  simp_rw [sbMix_mass ma mb a0 b0 p p' γ]

end

theorem sb_dens_add {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (μ : Measure 𝒳) {f g : 𝒳 → Ω → ℝ} (mf : ∀ w, Measurable fun x => f x w)
    (f0 : ∀ x w, 0 ≤ f x w) (g0 : ∀ x w, 0 ≤ g x w) {r t : ℝ} (r0 : 0 ≤ r) (t0 : 0 ≤ t) :
    dens μ (fun x w => ENNReal.ofReal (r * f x w + t * g x w))
      = ENNReal.ofReal r • dens μ (fun x w => ENNReal.ofReal (f x w)) + ENNReal.ofReal t • dens μ (fun x w => ENNReal.ofReal (g x w)) := by
  have m1 : Measurable fun y : 𝒳 × Ω => ENNReal.ofReal (f y.1 y.2) :=
    meas_uncurry (f := fun x w => ENNReal.ofReal (f x w)) fun w => (mf w).ennreal_ofReal
  unfold dens
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← withDensity_add_left (m1.const_smul _)]
  congr 1; funext y
  change _ = ENNReal.ofReal r * ENNReal.ofReal (f y.1 y.2) + ENNReal.ofReal t * ENNReal.ofReal (g y.1 y.2)
  rw [← ENNReal.ofReal_mul r0, ← ENNReal.ofReal_mul t0, ← ENNReal.ofReal_add (mul_nonneg r0 (f0 _ _)) (mul_nonneg t0 (g0 _ _))]

theorem sb_abs_tv {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {E : Set α}
    (hE : MeasurableSet E) : |P.real E - Q.real E| ≤ tv P Q :=
  le_ciSup (tv_bdd P Q) ⟨E, hE⟩

theorem sb_tv_le {α : Type*} [MeasurableSpace α] (P Q : Measure α) {c : ℝ} (h : ∀ E, MeasurableSet E → |P.real E - Q.real E| ≤ c) :
    tv P Q ≤ c := by
  haveI : Nonempty {E : Set α // MeasurableSet E} := ⟨⟨∅, .empty⟩⟩
  exact ciSup_le fun E => h E.1 E.2

theorem sb_tv_mix {α : Type*} [MeasurableSpace α] {P P' Q Q' M N : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {ε : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1)
    (hM : M = ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • P') (hN : N = ENNReal.ofReal (1 - ε) • Q + ENNReal.ofReal ε • Q') :
    tv M N ≤ (1 - ε) * tv P Q + ε * tv P' Q' := by
  have e : ∀ (A B : Measure α) [IsProbabilityMeasure A] [IsProbabilityMeasure B] (E : Set α),
      (ENNReal.ofReal (1 - ε) • A + ENNReal.ofReal ε • B).real E = (1 - ε) * A.real E + ε * B.real E := fun A B _ _ E => by
    rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ε0]; rfl
  refine sb_tv_le _ _ fun E hE => ?_
  rw [hM, hN, e, e]
  have h1 := sb_abs_tv P Q hE
  have h2 := sb_abs_tv P' Q' hE
  have h3 : (1 - ε) * P.real E + ε * P'.real E - ((1 - ε) * Q.real E + ε * Q'.real E)
      = (1 - ε) * (P.real E - Q.real E) + ε * (P'.real E - Q'.real E) := by ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ε), abs_of_nonneg ε0]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 ε0)

theorem sb_ac {μ μ' : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {p p' : Dyn 𝒳 T} {γ : Pol 𝒳 T} (h1 : μ' ≪ μ)
    (h2 : ∀ x w, mass (p.tab x) (γ.tab x) w = 0 → mass (p'.tab x) (γ.tab x) w = 0) : law μ' p' γ ≪ law μ p γ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h => ?_
  rw [sb_law_null μ p γ hA] at h
  rw [sb_law_null μ' p' γ hA]
  filter_upwards [h1.ae_le h] with x hx w hw using h2 x w (hx w hw)

end Full
