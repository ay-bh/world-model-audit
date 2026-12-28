import Full.Appendix.LossGrid
import Full.Core

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace Full

theorem lo_exact (D G P Q f u : ℝ) :
    D * max (P - Q) 0 - (D * P * (f * (G / u)) - G * Q * f)
      = min D G * (max (P - Q) 0 - f * (P - Q)) + (max (D - G) 0 * max (P - Q) 0 + max (G - D) 0 * f * Q)
        + f * P * (min D G - D * G / u) := by
  rcases le_total D G with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : D - G ≤ 0), max_eq_left (by linarith : 0 ≤ G - D)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith : 0 ≤ D - G), max_eq_right (by linarith : G - D ≤ 0)]; ring

section
variable {D G P Q f : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (f0 : 0 ≤ f) (f1 : f ≤ 1)

include f0 f1 in
theorem lo_r0 (P Q : ℝ) : 0 ≤ max (P - Q) 0 - f * (P - Q) := by
  rcases le_total P Q with h | h
  · rw [max_eq_right (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith)]; nlinarith

include hP hQ f0 f1 in
theorem lo_r1 : max (P - Q) 0 - f * (P - Q) ≤ P + Q := by
  rcases le_total P Q with h | h
  · rw [max_eq_right (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith)]; nlinarith

include hP hQ in
theorem lo_pos_le : max (P - Q) 0 ≤ P := max_le (by linarith) hP

include hP hQ f0 f1 in
theorem lo_two : min D G * (max (P - Q) 0 - f * (P - Q)) + (max (D - G) 0 * max (P - Q) 0 + max (G - D) 0 * f * Q)
    ≤ G * (max (P - Q) 0 - f * (P - Q)) + |D - G| * P := by
  have h1 := lo_pos_le hP hQ
  have h2 : f * Q ≤ (max (P - Q) 0 - f * (P - Q)) + P := by nlinarith [le_max_right (P - Q) 0, mul_le_of_le_one_left hP f1]
  rcases le_total D G with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : D - G ≤ 0), max_eq_left (by linarith : 0 ≤ G - D), abs_of_nonpos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h)]
  · rw [min_eq_right h, max_eq_left (by linarith : 0 ≤ D - G), max_eq_right (by linarith : G - D ≤ 0), abs_of_nonneg (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h)]

end

theorem lo_scale {D : ℝ} (hD : 0 ≤ D) (P Q : ℝ) : max (D * P - D * Q) 0 = D * max (P - Q) 0 := by
  rw [← mul_sub, mul_max_of_nonneg _ _ hD, mul_zero]

theorem lo_abs (x : ℝ) : |x| = 2 * max x 0 - x := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonneg h, max_eq_left h]; ring

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem lo_D0 (π : Pol 𝒳 T) (y : 𝒳 × Path T) : 0 ≤ Dprod π y := fac_nonneg true T _ (π.rows y.1) y.2
theorem lo_D1 (π : Pol 𝒳 T) (y : 𝒳 × Path T) : Dprod π y ≤ 1 := fac_le_one true T _ (π.rows y.1) y.2
theorem lo_Dm (π : Pol 𝒳 T) : Measurable (Dprod π) :=
  meas_uncurry (f := fun x w => fac true T (π.tab x) w) fun w => (fac_meas true T w).comp π.meas

namespace Grid
variable {k : ℕ} (g : Grid k)

theorem lo_up_mono : Monotone fun d => g.up (min d 1) := fun a b h => by
  obtain ⟨i, e, hi⟩ := g.lo_up_mem (min_le_right b 1)
  beta_reduce
  rw [e]; exact g.lo_up_le ((min_le_min_right 1 h).trans hi)

theorem lo_upm (π : Pol 𝒳 T) : Measurable fun y => g.up (Dprod π y) := by
  have e : (fun y => g.up (Dprod π y)) = fun y => (fun d => g.up (min d 1)) (Dprod π y) := by
    funext y; beta_reduce; rw [min_eq_left (lo_D1 π y)]
  rw [e]; exact g.lo_up_mono.measurable.comp (lo_Dm π)

theorem lo_charge_meas (i : Fin k) {f G : 𝒳 × Path T → ℝ} {χ : 𝒳 × Path T → Bool} (mf : Measurable f) (mG : Measurable G)
    (mχ : Measurable χ) : Measurable fun y => g.charge i (f y) (G y) (χ y) := by
  unfold charge
  refine Measurable.ite ?_ (((measurable_const.mul mf).mul mG).mul_const _) measurable_const
  have h1 : MeasurableSet {y | χ y = true} := mχ (measurableSet_singleton true)
  have h2 : MeasurableSet {y | 0 < G y} := measurableSet_lt measurable_const mG
  have h3 : MeasurableSet {y | G y ≤ g.t i.castSucc} := measurableSet_le mG measurable_const
  exact h1.inter (h2.inter h3)

def lo_cap (i : Fin k) : ℝ := k * |1 / g.t i.castSucc - 1 / g.t i.succ|

theorem lo_charge_cap (i : Fin k) {f G : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1) (G0 : 0 ≤ G) (G1 : G ≤ 1) (χ : Bool) :
    |g.charge i f G χ| ≤ g.lo_cap i := by
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  unfold charge lo_cap
  split_ifs with h
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc k * f * G ≤ k * 1 * 1 := by gcongr
      _ = k := by ring
  · rw [abs_zero]; positivity

end Grid
end Full
