import Full.Appendix.LossIdentity

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree} {s : Start 𝒳} {μ : Measure 𝒳}

section
variable [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π γ : Pol 𝒳 T)
  {f : 𝒳 × Path T → ℝ} (mf : Measurable f) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) {k : ℕ} (g : Grid k)

include mf in
theorem lo_chm (i : Fin k) : Measurable fun y => g.charge i (f y) (Dprod γ y) (bit π (g.t i.castSucc) y) :=
  g.lo_charge_meas i mf (lo_Dm γ) (bit_meas π _)

include mf hf in
theorem lo_chi (i : Fin k) : Integrable (fun y => g.charge i (f y) (Dprod γ y) (bit π (g.t i.castSucc) y)) (law μ p π) :=
  Integrable.of_bound (lo_chm π γ mf g i).aestronglyMeasurable (g.lo_cap i) (.of_forall fun y =>
    g.lo_charge_cap i (hf y).1 (hf y).2 (lo_D0 γ y) (lo_D1 γ y) _)

include mf hf in

theorem lo_charge_mean : meanCharge g μ p π γ f =
    ∫ y, (f y * (Dprod γ y / g.up (Dprod γ y)) - f y * (Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y)))) ∂law μ p π := by
  unfold meanCharge
  rw [← integral_finsetSum _ fun i _ => lo_chi p π γ mf hf g i, ← integral_div]
  exact integral_congr_ae (.of_forall fun y => g.lo_charge_sum (lo_D0 γ y) (lo_D1 γ y) (lo_D1 π y))

theorem lo_ratio (y : 𝒳 × Path T) : Dprod γ y / g.up (Dprod γ y) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (lo_D0 γ y) (g.lo_up0 (lo_D1 γ y)), div_le_one_of_le₀ (g.lo_le_up (lo_D1 γ y)) (g.lo_up0 (lo_D1 γ y))⟩

theorem lo_ratio2 (y : 𝒳 × Path T) : Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y)) ∈ Set.Icc (0:ℝ) 1 := by
  have h1 := (g.lo_le_up (lo_D1 γ y)).trans (le_max_right (g.up (Dprod π y)) _)
  have h2 := lo_D0 γ y
  exact ⟨div_nonneg h2 (h2.trans h1), div_le_one_of_le₀ h1 (h2.trans h1)⟩

include mf hf in

theorem lo_charge_bound [IsProbabilityMeasure (s.law μ)] (B : Base s μ) (q : Dyn 𝒳 T) :
    meanCharge g μ p π γ f ≤ tv (law μ p π) (law μ p γ) + B.int (B.p p) * g.gap := by
  rw [lo_charge_mean p π γ mf hf g, B.lo_mean_real p π, (B.lo_tau p π γ).1]
  have iP := B.lo_pi p
  have mD := lo_Dm (T := T) π
  have mG := lo_Dm (T := T) γ
  have mP := B.lo_pm p
  have i1 : Integrable (fun y => max (Dprod π y - Dprod γ y) 0 * B.p p y) (B.M T) :=
    B.lo_dom p q (((mD.sub mG).max measurable_const).mul mP) 1 fun y => by
      have u1 : max (Dprod π y - Dprod γ y) 0 ≤ 1 := max_le (by linarith [lo_D1 π y, lo_D0 γ y]) zero_le_one
      rw [abs_of_nonneg (mul_nonneg (le_max_right _ _) (B.lo_p0 p y))]
      linarith [mul_le_of_le_one_left (B.lo_p0 p y) u1, B.lo_q0 q y]
  have e : (∫ y, max (Dprod π y - Dprod γ y) 0 * B.p p y ∂(B.M T)) + B.int (B.p p) * g.gap
      = ∫ y, (max (Dprod π y - Dprod γ y) 0 * B.p p y + B.p p y * g.gap) ∂(B.M T) := by
    rw [integral_add i1 (iP.mul_const _), integral_mul_const]; rfl
  rw [e]
  refine integral_mono ?_ (i1.add (iP.mul_const _)) fun y => ?_
  · refine B.lo_dom p q ((mD.mul mP).mul ((mf.mul (mG.div (g.lo_upm γ))).sub (mf.mul (mG.div ((g.lo_upm π).max (g.lo_upm γ)))))) 1 fun y => ?_
    have r1 := lo_ratio γ g y
    have r2 := lo_ratio2 π γ g y
    have h1 : f y * (Dprod γ y / g.up (Dprod γ y)) ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg (hf y).1 r1.1, Full.mul_le_one' (hf y).2 r1.1 r1.2⟩
    have h2 : f y * (Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y))) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (hf y).1 r2.1, Full.mul_le_one' (hf y).2 r2.1 r2.2⟩
    rw [mul_right_comm]
    linarith [lo_abs3 (unit_abs ⟨lo_D0 π y, lo_D1 π y⟩) (unit_abs ⟨abs_nonneg _, (diff_unit h1 h2).2⟩ |>.trans_eq' (abs_abs _)) (B.lo_p0 p y), B.lo_q0 q y]
  · beta_reduce
    have w := g.lo_weight_charge (lo_D0 γ y) (lo_D1 γ y) (lo_D0 π y) (lo_D1 π y)
    have r1 := lo_ratio γ g y
    have h0 : 0 ≤ Dprod π y * (Dprod γ y / g.up (Dprod γ y) - Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y))) := by
      obtain ⟨w0, _⟩ := g.lo_weight (lo_D0 γ y) (lo_D1 γ y) (lo_D0 π y) (lo_D1 π y)
      refine mul_nonneg (lo_D0 π y) (sub_nonneg.2 ?_)
      rcases (g.lo_up0 (lo_D1 γ y)).eq_or_lt with h | h
      · have : Dprod γ y = 0 := le_antisymm (h ▸ g.lo_le_up (lo_D1 γ y)) (lo_D0 γ y)
        rw [this]; simp
      · exact div_le_div_of_nonneg_left (lo_D0 γ y) h (le_max_right _ _)
    calc Dprod π y * B.p p y * (f y * (Dprod γ y / g.up (Dprod γ y)) - f y * (Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y))))
        = f y * (Dprod π y * (Dprod γ y / g.up (Dprod γ y) - Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y)))) * B.p p y := by ring
      _ ≤ (max (Dprod π y - Dprod γ y) 0 + g.gap) * B.p p y :=
          mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left h0 (hf y).2).trans w) (B.lo_p0 p y)
      _ = _ := by ring

end

theorem proposition3 : Proposition3 := by
  intro 𝒳 _ T s hs q μ _ B p π γ f mf hf k g
  have := lo_law_prob hs μ
  intro D G P Q r E₁ E₂ E₃ τ Λ
  obtain ⟨i1, i2, i3, i4⟩ := lo_int12 B p q π γ mf hf g
  obtain ⟨j1, j2, j3, j4⟩ := lo_means B p q π γ mf hf g
  have p0 : ∀ y, 0 ≤ P y := B.lo_p0 p
  have q0 : ∀ y, 0 ≤ Q y := B.lo_q0 q
  have r0 : ∀ y, 0 ≤ r y := fun y => lo_r0 (hf y).1 (hf y).2 _ _
  have eV : V s q μ p π = ∫ y, D y * max (P y - Q y) 0 ∂(B.M T) := B.lo_tv p q π
  have eJ : Jf g s q μ p π γ f = ∫ y, D y * P y * (f y * (G y / max (g.up (D y)) (g.up (G y)))) ∂(B.M T) - ∫ y, G y * Q y * f y ∂(B.M T) := by
    unfold Jf; rw [B.lo_mean_real p π, B.lo_mean_model q γ]
  have eL : eventLoss s q μ p γ f = B.int fun y => G y * r y := by
    unfold eventLoss
    have j5 := (lo_means B p q γ γ mf hf g).2.2.2
    rw [B.lo_tv p q γ, B.lo_mean_real p γ, B.lo_mean_model q γ, ← integral_sub j2 j3]
    have j6 : Integrable (fun y => Dprod γ y * B.p p y * f y - Dprod γ y * B.q q y * f y) (B.M T) := j2.sub j3
    rw [← integral_sub j5 j6]
    exact integral_congr_ae (.of_forall fun y => by simp only [r, G, P, Q]; ring)
  have eG : (∫ y, |D y - G y| * P y ∂(B.M T)) = 2 * τ := (B.lo_tau p π γ).2
  refine ⟨?_, integral_nonneg fun y => ?_, integral_nonneg fun y => ?_, integral_nonneg fun y => ?_, eL, ?_, ?_, ?_⟩
  · have j7 : Integrable (fun y => D y * P y * (f y * (G y / max (g.up (D y)) (g.up (G y)))) - G y * Q y * f y) (B.M T) := j1.sub j3
    rw [eV, eJ, ← integral_sub j1 j3, ← integral_sub j4 j7]
    have e : E₁ + E₂ + E₃ = ∫ y, (min (D y) (G y) * r y + (max (D y - G y) 0 * max (P y - Q y) 0 + max (G y - D y) 0 * f y * Q y)
        + f y * P y * (min (D y) (G y) - D y * G y / max (g.up (D y)) (g.up (G y)))) ∂(B.M T) := by
      have i5 : Integrable (fun y => min (D y) (G y) * r y + (max (D y - G y) 0 * max (P y - Q y) 0 + max (G y - D y) 0 * f y * Q y)) (B.M T) := i1.add i2
      rw [integral_add i5 i3, integral_add i1 i2]; rfl
    rw [e]
    exact integral_congr_ae (.of_forall fun y => lo_exact _ _ _ _ _ _)
  · exact mul_nonneg (le_min (lo_D0 π y) (lo_D0 γ y)) (r0 y)
  · exact add_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (mul_nonneg (mul_nonneg (le_max_right _ _) (hf y).1) (q0 y))
  · exact mul_nonneg (mul_nonneg (hf y).1 (p0 y)) (g.lo_weight (lo_D0 γ y) (lo_D1 γ y) (lo_D0 π y) (lo_D1 π y)).1
  · have i6 : Integrable (fun y => |D y - G y| * P y) (B.M T) := by
      refine B.lo_dom p q (((lo_Dm π).sub (lo_Dm γ)).abs.mul (B.lo_pm p)) 1 fun y => ?_
      have h1 := diff_unit ⟨lo_D0 π y, lo_D1 π y⟩ ⟨lo_D0 γ y, lo_D1 γ y⟩
      rw [abs_of_nonneg (mul_nonneg h1.1 (p0 y))]
      linarith [mul_le_of_le_one_left (p0 y) h1.2, q0 y]
    rw [eL, ← eG]
    have e1 : E₁ + E₂ = ∫ y, (min (D y) (G y) * r y + (max (D y - G y) 0 * max (P y - Q y) 0 + max (G y - D y) 0 * f y * Q y)) ∂(B.M T) :=
      (integral_add i1 i2).symm
    have e2 : (B.int fun y => G y * r y) + ∫ y, |D y - G y| * P y ∂(B.M T) = ∫ y, (G y * r y + |D y - G y| * P y) ∂(B.M T) :=
      (integral_add i4 i6).symm
    rw [e1, e2]
    exact integral_mono (i1.add i2) (i4.add i6) fun y => lo_two (p0 y) (q0 y) (hf y).1 (hf y).2
  · have e : Λ * g.gap = ∫ y, P y * g.gap ∂(B.M T) := (integral_mul_const _ _).symm
    rw [e]
    refine integral_mono i3 ((B.lo_pi p).mul_const _) fun y => ?_
    obtain ⟨w0, w1⟩ := g.lo_weight (lo_D0 γ y) (lo_D1 γ y) (lo_D0 π y) (lo_D1 π y)
    exact mul_le_mul (mul_le_of_le_one_left (p0 y) (hf y).2) w1 w0 (p0 y)
  · exact lo_charge_bound p π γ mf hf g B q

end Full
