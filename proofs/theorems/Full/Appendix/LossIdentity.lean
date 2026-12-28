import Full.Appendix.LossPoint

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree} {s : Start 𝒳} {μ : Measure 𝒳}

theorem lo_law_prob (hs : s.Prob) (μ : Measure 𝒳) [IsProbabilityMeasure μ] : IsProbabilityMeasure (s.law μ) := by
  cases s with
  | generated ν => exact hs ν rfl
  | recorded => change IsProbabilityMeasure μ; infer_instance

theorem lo_law {κ : Measure 𝒳} [SigmaFinite κ] {a : 𝒳 → ℝ} (ma : Measurable a) (a0 : ∀ x, 0 ≤ a x) {μ : Measure 𝒳}
    (e : μ = κ.withDensity fun x => ENNReal.ofReal (a x)) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    law μ p π = (κ.prod Measure.count).withDensity fun y => ENNReal.ofReal (Dprod π y * (a y.1 * fac false T (p.tab y.1) y.2)) := by
  rw [e, law_dens κ ma a0]
  unfold dens
  refine congrArg _ (funext fun y => congrArg ENNReal.ofReal ?_)
  unfold mass Dprod; ring

namespace Base
variable (B : Base s μ)

abbrev M (T : Tree) : Measure (𝒳 × Path T) := B.κ.prod Measure.count

theorem lo_pm (p : Dyn 𝒳 T) : Measurable (B.p p) :=
  (B.ma.comp measurable_fst).mul (meas_uncurry (f := fun x w => fac false T (p.tab x) w) fun w => (fac_meas false T w).comp p.meas)
theorem lo_qm (q : Dyn 𝒳 T) : Measurable (B.q q) :=
  (B.mb.comp measurable_fst).mul (meas_uncurry (f := fun x w => fac false T (q.tab x) w) fun w => (fac_meas false T w).comp q.meas)
theorem lo_p0 (p : Dyn 𝒳 T) (y : 𝒳 × Path T) : 0 ≤ B.p p y := mul_nonneg (B.a0 _) (fac_nonneg false T _ (p.rows y.1) y.2)
theorem lo_q0 (q : Dyn 𝒳 T) (y : 𝒳 × Path T) : 0 ≤ B.q q y := mul_nonneg (B.b0 _) (fac_nonneg false T _ (q.rows y.1) y.2)

theorem lo_real (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    law μ p π = (B.M T).withDensity fun y => ENNReal.ofReal (Dprod π y * B.p p y) := by
  have := B.sigma
  exact lo_law B.ma B.a0 B.real p π
theorem lo_model (q : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    law (s.law μ) q π = (B.M T).withDensity fun y => ENNReal.ofReal (Dprod π y * B.q q y) := by
  have := B.sigma
  exact lo_law B.mb B.b0 B.model q π

theorem lo_mean_real (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (h : 𝒳 × Path T → ℝ) :
    ∫ y, h y ∂law μ p π = ∫ y, Dprod π y * B.p p y * h y ∂(B.M T) := by
  rw [B.lo_real p π]
  exact int_density (B.M T) ((lo_Dm π).mul (B.lo_pm p)) (fun y => mul_nonneg (lo_D0 π y) (B.lo_p0 p y)) h
theorem lo_mean_model (q : Dyn 𝒳 T) (π : Pol 𝒳 T) (h : 𝒳 × Path T → ℝ) :
    ∫ y, h y ∂law (s.law μ) q π = ∫ y, Dprod π y * B.q q y * h y ∂(B.M T) := by
  rw [B.lo_model q π]
  exact int_density (B.M T) ((lo_Dm π).mul (B.lo_qm q)) (fun y => mul_nonneg (lo_D0 π y) (B.lo_q0 q y)) h

theorem lo_pi [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) : Integrable (B.p p) (B.M T) := by
  have := B.sigma
  exact (int_prod_count B.κ (f := fun x w => B.a x * fac false T (p.tab x) w) (fun w => B.ma.mul ((fac_meas false T w).comp p.meas))
    (density_integrable B.κ B.ma B.a0 B.real).1 fun x w => by
      rw [abs_of_nonneg (mul_nonneg (B.a0 x) (fac_nonneg false T _ (p.rows x) w))]
      exact mul_le_of_le_one_right (B.a0 x) (fac_le_one false T _ (p.rows x) w)).1
theorem lo_qi [IsProbabilityMeasure (s.law μ)] (q : Dyn 𝒳 T) : Integrable (B.q q) (B.M T) := by
  have := B.sigma
  exact (int_prod_count B.κ (f := fun x w => B.b x * fac false T (q.tab x) w) (fun w => B.mb.mul ((fac_meas false T w).comp q.meas))
    (density_integrable B.κ B.mb B.b0 B.model).1 fun x w => by
      rw [abs_of_nonneg (mul_nonneg (B.b0 x) (fac_nonneg false T _ (q.rows x) w))]
      exact mul_le_of_le_one_right (B.b0 x) (fac_le_one false T _ (q.rows x) w)).1

theorem lo_dom [IsProbabilityMeasure μ] [IsProbabilityMeasure (s.law μ)] (p q : Dyn 𝒳 T) {h : 𝒳 × Path T → ℝ} (mh : Measurable h) (c : ℝ)
    (hh : ∀ y, |h y| ≤ c * (B.p p y + B.q q y)) : Integrable h (B.M T) :=
  (((B.lo_pi p).add (B.lo_qi q)).const_mul c).mono' mh.aestronglyMeasurable (.of_forall fun y => hh y)

theorem lo_one [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    Integrable (fun y => Dprod π y * B.p p y) (B.M T) ∧ ∫ y, Dprod π y * B.p p y ∂(B.M T) = 1 :=
  density_integrable (B.M T) ((lo_Dm π).mul (B.lo_pm p)) (fun y => mul_nonneg (lo_D0 π y) (B.lo_p0 p y)) (B.lo_real p π)
theorem lo_one' [IsProbabilityMeasure (s.law μ)] (q : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    Integrable (fun y => Dprod π y * B.q q y) (B.M T) ∧ ∫ y, Dprod π y * B.q q y ∂(B.M T) = 1 :=
  density_integrable (B.M T) ((lo_Dm π).mul (B.lo_qm q)) (fun y => mul_nonneg (lo_D0 π y) (B.lo_q0 q y)) (B.lo_model q π)

theorem lo_tv [IsProbabilityMeasure μ] [IsProbabilityMeasure (s.law μ)] (p q : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    tv (law μ p π) (law (s.law μ) q π) = ∫ y, Dprod π y * max (B.p p y - B.q q y) 0 ∂(B.M T) := by
  obtain ⟨i1, e1⟩ := B.lo_one p π
  obtain ⟨i2, e2⟩ := B.lo_one' q π
  rw [B.lo_real p π, B.lo_model q π, tv_eq _ i1 i2 ((lo_Dm π).mul (B.lo_pm p)) ((lo_Dm π).mul (B.lo_qm q))
    (fun y => mul_nonneg (lo_D0 π y) (B.lo_p0 p y)) (fun y => mul_nonneg (lo_D0 π y) (B.lo_q0 q y)) (e1.trans e2.symm)]
  exact integral_congr_ae (.of_forall fun y => lo_scale (lo_D0 π y) _ _)

theorem lo_tau [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π γ : Pol 𝒳 T) :
    tv (law μ p π) (law μ p γ) = ∫ y, max (Dprod π y - Dprod γ y) 0 * B.p p y ∂(B.M T) ∧
      ∫ y, |Dprod π y - Dprod γ y| * B.p p y ∂(B.M T) = 2 * tv (law μ p π) (law μ p γ) := by
  obtain ⟨i1, e1⟩ := B.lo_one p π
  obtain ⟨i2, e2⟩ := B.lo_one p γ
  have sc : ∀ y, max (Dprod π y * B.p p y - Dprod γ y * B.p p y) 0 = max (Dprod π y - Dprod γ y) 0 * B.p p y := fun y => by
    rw [← sub_mul, max_mul_of_nonneg _ _ (B.lo_p0 p y), zero_mul]
  have h1 : tv (law μ p π) (law μ p γ) = ∫ y, max (Dprod π y - Dprod γ y) 0 * B.p p y ∂(B.M T) := by
    rw [B.lo_real p π, B.lo_real p γ, tv_eq _ i1 i2 ((lo_Dm π).mul (B.lo_pm p)) ((lo_Dm γ).mul (B.lo_pm p))
      (fun y => mul_nonneg (lo_D0 π y) (B.lo_p0 p y)) (fun y => mul_nonneg (lo_D0 γ y) (B.lo_p0 p y)) (e1.trans e2.symm)]
    exact integral_congr_ae (.of_forall sc)
  refine ⟨h1, ?_⟩
  have i3 : Integrable (fun y => max (Dprod π y - Dprod γ y) 0 * B.p p y) (B.M T) := by
    have := (i1.sub i2).pos_part
    refine this.congr (.of_forall fun y => ?_)
    exact sc y
  have e : (fun y => |Dprod π y - Dprod γ y| * B.p p y) = fun y => 2 * (max (Dprod π y - Dprod γ y) 0 * B.p p y)
      - (Dprod π y * B.p p y - Dprod γ y * B.p p y) := by funext y; rw [lo_abs]; ring
  have i4 : Integrable (fun y => Dprod π y * B.p p y - Dprod γ y * B.p p y) (B.M T) := i1.sub i2
  rw [e, integral_sub (i3.const_mul 2) i4, integral_sub i1 i2, integral_const_mul, e1, e2, ← h1]; ring

end Base

section
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure (s.law μ)] (B : Base s μ) (p q : Dyn 𝒳 T) (π γ : Pol 𝒳 T)
  {f : 𝒳 × Path T → ℝ} (mf : Measurable f) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) {k : ℕ} (g : Grid k)

theorem lo_abs3 {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : 0 ≤ c) : |a * b * c| ≤ c := by
  rw [abs_mul, abs_mul, abs_of_nonneg hc]
  have := Full.mul_le_one' ha (abs_nonneg b) hb
  exact mul_le_of_le_one_left hc this

include mf hf in

theorem lo_int12 : Integrable (fun y => min (Dprod π y) (Dprod γ y) * (max (B.p p y - B.q q y) 0 - f y * (B.p p y - B.q q y))) (B.M T) ∧
    Integrable (fun y => max (Dprod π y - Dprod γ y) 0 * max (B.p p y - B.q q y) 0 + max (Dprod γ y - Dprod π y) 0 * f y * B.q q y) (B.M T) ∧
    Integrable (fun y => f y * B.p p y * (min (Dprod π y) (Dprod γ y) - Dprod π y * Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y)))) (B.M T) ∧
    Integrable (fun y => Dprod γ y * (max (B.p p y - B.q q y) 0 - f y * (B.p p y - B.q q y))) (B.M T) := by
  have mD := lo_Dm (T := T) π
  have mG := lo_Dm (T := T) γ
  have mP := B.lo_pm p
  have mQ := B.lo_qm q
  have mr : Measurable fun y => max (B.p p y - B.q q y) 0 - f y * (B.p p y - B.q q y) :=
    ((mP.sub mQ).max measurable_const).sub (mf.mul (mP.sub mQ))
  have r0 := fun y => lo_r0 (hf y).1 (hf y).2 (B.p p y) (B.q q y)
  have r1 := fun y => lo_r1 (B.lo_p0 p y) (B.lo_q0 q y) (hf y).1 (hf y).2
  refine ⟨B.lo_dom p q ((mD.min mG).mul mr) 1 fun y => ?_,
    B.lo_dom p q ((((mD.sub mG).max measurable_const).mul ((mP.sub mQ).max measurable_const)).add ((((mG.sub mD).max measurable_const).mul mf).mul mQ)) 1 fun y => ?_,
    B.lo_dom p q ((mf.mul mP).mul ((mD.min mG).sub ((mD.mul mG).div ((g.lo_upm π).max (g.lo_upm γ))))) g.gap fun y => ?_,
    B.lo_dom p q (mG.mul mr) 1 fun y => ?_⟩
  · have a0 : 0 ≤ min (Dprod π y) (Dprod γ y) := le_min (lo_D0 π y) (lo_D0 γ y)
    have a1 : min (Dprod π y) (Dprod γ y) ≤ 1 := (min_le_left _ _).trans (lo_D1 π y)
    rw [abs_of_nonneg (mul_nonneg a0 (r0 y)), one_mul]
    exact (mul_le_of_le_one_left (r0 y) a1).trans (r1 y)
  · have u1 : max (Dprod π y - Dprod γ y) 0 ≤ 1 := max_le (by linarith [lo_D1 π y, lo_D0 γ y]) zero_le_one
    have u2 : max (Dprod γ y - Dprod π y) 0 ≤ 1 := max_le (by linarith [lo_D1 γ y, lo_D0 π y]) zero_le_one
    have t1 : max (Dprod π y - Dprod γ y) 0 * max (B.p p y - B.q q y) 0 ≤ B.p p y :=
      (mul_le_of_le_one_left (le_max_right _ _) u1).trans (lo_pos_le (B.lo_p0 p y) (B.lo_q0 q y))
    have t2 : max (Dprod γ y - Dprod π y) 0 * f y * B.q q y ≤ B.q q y :=
      mul_le_of_le_one_left (B.lo_q0 q y) (Full.mul_le_one' u2 (hf y).1 (hf y).2)
    have t3 : 0 ≤ max (Dprod π y - Dprod γ y) 0 * max (B.p p y - B.q q y) 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    have t4 : 0 ≤ max (Dprod γ y - Dprod π y) 0 * f y * B.q q y := mul_nonneg (mul_nonneg (le_max_right _ _) (hf y).1) (B.lo_q0 q y)
    rw [abs_of_nonneg (add_nonneg t3 t4)]; linarith
  · obtain ⟨w0, w1⟩ := g.lo_weight (lo_D0 γ y) (lo_D1 γ y) (lo_D0 π y) (lo_D1 π y)
    have t1 : f y * B.p p y ≤ B.p p y := mul_le_of_le_one_left (B.lo_p0 p y) (hf y).2
    have t0 : 0 ≤ f y * B.p p y := mul_nonneg (hf y).1 (B.lo_p0 p y)
    rw [abs_of_nonneg (mul_nonneg t0 w0)]
    have := mul_le_mul t1 w1 w0 (B.lo_p0 p y)
    nlinarith [mul_nonneg g.lo_gap0 (B.lo_q0 q y)]
  · rw [abs_of_nonneg (mul_nonneg (lo_D0 γ y) (r0 y)), one_mul]
    exact (mul_le_of_le_one_left (r0 y) (lo_D1 γ y)).trans (r1 y)

include mf hf in
theorem lo_means :
    Integrable (fun y => Dprod π y * B.p p y * (f y * (Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y))))) (B.M T) ∧
    Integrable (fun y => Dprod γ y * B.p p y * f y) (B.M T) ∧
    Integrable (fun y => Dprod γ y * B.q q y * f y) (B.M T) ∧
    Integrable (fun y => Dprod π y * max (B.p p y - B.q q y) 0) (B.M T) := by
  have mD := lo_Dm (T := T) π
  have mG := lo_Dm (T := T) γ
  have mP := B.lo_pm p
  have mQ := B.lo_qm q
  have ratio : ∀ y, |Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y))| ≤ 1 := fun y => by
    have h1 := (g.lo_le_up (lo_D1 γ y)).trans (le_max_right (g.up (Dprod π y)) _)
    have h2 := lo_D0 γ y
    rw [abs_of_nonneg (div_nonneg h2 (h2.trans h1))]
    exact div_le_one_of_le₀ h1 (h2.trans h1)
  have fa : ∀ y, |f y| ≤ 1 := fun y => unit_abs (hf y)
  have Da : ∀ (π : Pol 𝒳 T) y, |Dprod π y| ≤ 1 := fun π y => unit_abs ⟨lo_D0 π y, lo_D1 π y⟩
  refine ⟨B.lo_dom p q ((mD.mul mP).mul (mf.mul (mG.div ((g.lo_upm π).max (g.lo_upm γ))))) 1 fun y => ?_,
    B.lo_dom p q ((mG.mul mP).mul mf) 1 fun y => ?_, B.lo_dom p q ((mG.mul mQ).mul mf) 1 fun y => ?_,
    B.lo_dom p q (mD.mul ((mP.sub mQ).max measurable_const)) 1 fun y => ?_⟩
  · have e : Dprod π y * B.p p y * (f y * (Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y))))
        = Dprod π y * (f y * (Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y)))) * B.p p y := by ring
    rw [e]
    have := lo_abs3 (Da π y) (by rw [abs_mul]; exact Full.mul_le_one' (fa y) (abs_nonneg _) (ratio y)) (B.lo_p0 p y)
    linarith [B.lo_q0 q y]
  · rw [mul_right_comm]; linarith [lo_abs3 (Da γ y) (fa y) (B.lo_p0 p y), B.lo_q0 q y]
  · rw [mul_right_comm]; linarith [lo_abs3 (Da γ y) (fa y) (B.lo_q0 q y), B.lo_p0 p y]
  · have h1 := lo_pos_le (B.lo_p0 p y) (B.lo_q0 q y)
    rw [abs_of_nonneg (mul_nonneg (lo_D0 π y) (le_max_right _ _))]
    linarith [mul_le_of_le_one_left (le_max_right (B.p p y - B.q q y) 0) (lo_D1 π y), B.lo_q0 q y]

end
end Full
