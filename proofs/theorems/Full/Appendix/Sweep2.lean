import Full.Appendix.Sweep1
import Full.Pairs
import Full.Core

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

set_option linter.unusedSectionVars false
noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] {T : Tree}

def sw_A (n : ℕ) (f G : 𝒳 × Path T → ℝ) (y : 𝒳 × Path T) : ℝ := if 1 / (n:ℝ) ≤ G y then f y else 0

def sw_Z (n i : ℕ) (f G : 𝒳 × Path T → ℝ) (χ : Bool) (y : 𝒳 × Path T) : ℝ :=
  if χ then n * (sw_A n f G y * sw_d n i (G y)) else 0

def sw_c0 (q : Dyn 𝒳 T) (f G : 𝒳 × Path T → ℝ) (x : 𝒳) : ℝ :=
  ∑ w, fac false T (q.tab x) w * (G (x, w) * f (x, w))

def sw_D (π : Pol 𝒳 T) (y : 𝒳 × Path T) : ℝ := fac true T (π.tab y.1) y.2

def sw_H (n : ℕ) (f G : 𝒳 × Path T → ℝ) (π : Pol 𝒳 T) (y : 𝒳 × Path T) : ℝ :=
  sw_A n f G y * sw_c n (sw_D π y) (G y)

theorem sw_d_meas (n i : ℕ) : Measurable (sw_d n i) := by
  unfold sw_d sw_k
  split_ifs <;> fun_prop

theorem sw_c_meas (n : ℕ) : Measurable fun y : ℝ × ℝ => sw_c n y.1 y.2 := by
  have h : Measurable fun y : ℝ × ℝ => ∑ i ∈ Finset.range n, (if sw_u n i < y.1 then sw_d n i y.2 else 0) :=
    Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (measurableSet_lt measurable_const measurable_fst) ((sw_d_meas n i).comp measurable_snd) measurable_const
  exact measurable_const.sub h

attribute [local irreducible] sw_c sw_d

theorem sw_D_meas (π : Pol 𝒳 T) : Measurable (sw_D π) :=
  meas_uncurry (f := fun x w => fac true T (π.tab x) w) fun w => (fac_meas true T w).comp π.meas

theorem sw_D_mem (π : Pol 𝒳 T) (y : 𝒳 × Path T) : sw_D π y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨fac_nonneg _ _ _ (π.rows _) _, fac_le_one _ _ _ (π.rows _) _⟩

section
variable {f G : 𝒳 × Path T → ℝ} (mf : Measurable f) (mG : Measurable G) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
  (hG : ∀ y, G y ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (hn : 2 ≤ n)

include mf mG in
theorem sw_A_meas (n : ℕ) : Measurable (sw_A n f G) := Measurable.ite (measurableSet_le measurable_const mG) mf measurable_const

include hf in
theorem sw_A_mem (n : ℕ) (y : 𝒳 × Path T) : sw_A n f G y ∈ Set.Icc (0:ℝ) 1 := by
  unfold sw_A; split_ifs
  · exact hf y
  · simp

include mf mG in
theorem sw_Z_meas (n i : ℕ) : Measurable fun q : (𝒳 × Path T) × Bool => sw_Z n i f G q.2 q.1 := by
  unfold sw_Z
  refine Measurable.ite (measurable_snd (measurableSet_singleton true)) ?_ measurable_const
  exact (((sw_A_meas mf mG n).comp measurable_fst).mul ((sw_d_meas n i).comp (mG.comp measurable_fst))).const_mul _

include hf hG hn in
theorem sw_Z_nonneg (i : ℕ) (χ : Bool) (y : 𝒳 × Path T) : 0 ≤ sw_Z n i f G χ y := by
  unfold sw_Z; split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sw_A_mem hf n y).1 (sw_d_nonneg hn (hG y).1 i))
  · exact le_rfl

include hf hG hn in
theorem sw_Z_le (i : ℕ) (χ : Bool) (y : 𝒳 × Path T) : sw_Z n i f G χ y ≤ 2 * Real.log n := by
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by have := sw_n2 hn; linarith)
  unfold sw_Z; split_ifs
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (sw_b_le hn)
    unfold sw_A; split_ifs with h
    · exact (mul_le_of_le_one_left (sw_d_nonneg hn (hG y).1 i) (hf y).2).trans (sw_d_le hn h i)
    · rw [zero_mul]; exact (sw_b_mem hn).1
  · positivity

include mf mG in
theorem sw_c0_meas (q : Dyn 𝒳 T) : Measurable (sw_c0 q f G) :=
  Finset.measurable_fun_sum _ fun w _ => (fac_rule_meas q w).mul ((slice_meas mG w).mul (slice_meas mf w))

include hf hG in
theorem sw_c0_mem (q : Dyn 𝒳 T) (x : 𝒳) : sw_c0 q f G x ∈ Set.Icc (0:ℝ) (Fintype.card (Path T)) := by
  have p0 := fun w => fac_nonneg false T _ (q.rows x) w
  have p1 := fun w => fac_le_one false T _ (q.rows x) w
  have g0 : ∀ w, 0 ≤ G (x, w) * f (x, w) := fun w => mul_nonneg (hG _).1 (hf _).1
  refine ⟨Finset.sum_nonneg fun w _ => mul_nonneg (p0 w) (g0 w), ?_⟩
  calc _ ≤ ∑ _w : Path T, (1:ℝ) := Finset.sum_le_sum fun w _ =>
        mul_le_one_real (p1 w) (g0 w) (mul_le_one_real (hG _).2 (hf _).1 (hf _).2)
    _ = _ := by simp

include mf mG in
theorem sw_H_meas (n : ℕ) (π : Pol 𝒳 T) : Measurable (sw_H n f G π) := by
  have h : Measurable fun y => sw_c n (sw_D π y) (G y) := (sw_c_meas n).comp ((sw_D_meas π).prodMk mG)
  exact (sw_A_meas mf mG n).mul h

include hf hG hn in
theorem sw_H_mem (π : Pol 𝒳 T) (y : 𝒳 × Path T) : sw_H n f G π y ∈ Set.Icc (0:ℝ) 1 := by
  have h1 := sw_A_mem (G := G) hf n y
  have h2 := sw_c_mem hn (sw_D_mem π y).2 (hG y).1
  exact ⟨mul_nonneg h1.1 h2.1, mul_le_one_real h1.2 h2.1 h2.2⟩

theorem sw_path (n : ℕ) (f G : 𝒳 × Path T → ℝ) (π : Pol 𝒳 T) (y : 𝒳 × Path T) :
    ∑ i : Fin n, sw_Z n i f G (bit π (sweepThr n i) y) y = n * (sw_A n f G y - sw_H n f G π y) := by
  have e : ∀ i : Fin n, sw_Z n i f G (bit π (sweepThr n i) y) y
      = n * (sw_A n f G y * (if sw_u n i < sw_D π y then sw_d n i (G y) else 0)) := fun i => by
    unfold sw_Z
    by_cases h : sw_u n i < sw_D π y
    · have : bit π (sweepThr n i) y = true := decide_eq_true h
      rw [this, ite_eq_left h]; rfl
    · have : bit π (sweepThr n i) y = false := decide_eq_false h
      rw [this, ite_eq_right h, mul_zero, mul_zero]; rfl
  simp_rw [e]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => if sw_u n i < sw_D π y then sw_d n i (G y) else 0)]
  unfold sw_H
  have h : sw_c n (sw_D π y) (G y) = 1 - ∑ i ∈ Finset.range n, (if sw_u n i < sw_D π y then sw_d n i (G y) else 0) := by
    unfold sw_c; rfl
  rw [h]; ring

variable (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T)

def sw_ZB (n i : ℕ) (f G : 𝒳 × Path T → ℝ) (π : Pol 𝒳 T) (y : 𝒳 × Path T) : ℝ := sw_Z n i f G (bit π (sw_u n i) y) y

include mf mG in
theorem sw_ZB_meas (n i : ℕ) : Measurable (sw_ZB n i f G π) :=
  (sw_Z_meas mf mG n i).comp (measurable_id.prodMk (bit_meas π _))

include mf mG hf hG hn in
theorem sw_ZB_int (i : ℕ) : Integrable (sw_ZB n i f G π) (law μ p π) :=
  Integrable.of_bound (sw_ZB_meas mf mG π n i).aestronglyMeasurable (2 * Real.log n) (.of_forall fun y => by
    unfold sw_ZB
    rw [Real.norm_of_nonneg (sw_Z_nonneg hf hG hn _ _ _)]; exact sw_Z_le hf hG hn _ _ _)

include mf mG hf hG hn in
theorem sw_Z_mean : ∑ i : Fin n, ∫ y, sw_ZB n i f G π y ∂(law μ p π)
    = n * (∫ y, sw_A n f G y ∂(law μ p π) - ∫ y, sw_H n f G π y ∂(law μ p π)) := by
  rw [← integral_finsetSum (f := fun (i : Fin n) y => sw_ZB n i f G π y) Finset.univ fun i _ => sw_ZB_int mf mG hf hG hn μ p π i,
    ← integral_sub (unit_int (sw_A_meas mf mG n) (sw_A_mem hf n) _) (unit_int (sw_H_meas mf mG n π) (sw_H_mem hf hG hn π) _),
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => sw_path n f G π y)

variable (s : Start 𝒳) (hs : s.Prob) (q : Dyn 𝒳 T)

include mf mG hf hG in
theorem sw_c0_int (ν : Measure 𝒳) [IsProbabilityMeasure ν] : Integrable (sw_c0 q f G) ν :=
  Integrable.of_bound (sw_c0_meas mf mG q).aestronglyMeasurable (Fintype.card (Path T)) (.of_forall fun x => by
    have h := sw_c0_mem hf hG q x
    rw [Real.norm_of_nonneg h.1]; exact h.2)

include mf mG hf hG hn hs in

theorem sw_valid : ∫ y, sw_H n f G π y ∂(law μ p π) - ∫ x, sw_c0 q f G x ∂(s.law μ) ≤ V s q μ p π := by
  have hν := start_prob' s hs μ
  have mH := sw_H_meas mf mG n π
  have bH := sw_H_mem hf hG hn π
  refine le_trans ?_ (test_le_tv (law μ p π) (law (s.law μ) q π) mH bH)
  refine sub_le_sub_left ?_ _
  rw [int_law (s.law μ) q π mH fun y => unit_abs (bH y)]
  refine integral_mono (fiber_int (s.law μ) (g := fun x w => sw_H n f G π (x, w)) (q.mass_meas π)
    (fun x => mass_nonneg (q.rows x) (π.rows x)) (fun x => mass_le_one (q.rows x) (π.rows x)) (fun w => slice_meas mH w)
    fun x w => unit_abs (bH (x, w))) (sw_c0_int mf mG hf hG q _) fun x => Finset.sum_le_sum fun w _ => ?_
  have h1 := sw_c_le hn (sw_D_mem π (x, w)).1 (sw_D_mem π (x, w)).2 (hG (x, w)).1
  have h2 := sw_c_mem hn (sw_D_mem π (x, w)).2 (hG (x, w)).1
  have h3 := sw_A_mem (G := G) hf n (x, w)
  have h4 : sw_A n f G (x, w) ≤ f (x, w) := by
    unfold sw_A; split_ifs
    · exact le_rfl
    · exact (hf _).1
  change fac false T (q.tab x) w * sw_D π (x, w) * (sw_A n f G (x, w) * sw_c n (sw_D π (x, w)) (G (x, w))) ≤ _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (fac_nonneg _ _ _ (q.rows x) w)
  calc sw_D π (x, w) * (sw_A n f G (x, w) * sw_c n (sw_D π (x, w)) (G (x, w)))
      = (sw_D π (x, w) * sw_c n (sw_D π (x, w)) (G (x, w))) * sw_A n f G (x, w) := by ring
    _ ≤ G (x, w) * f (x, w) := mul_le_mul h1 h4 h3.1 (hG _).1

def sw_J (f G : 𝒳 × Path T → ℝ) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (x : 𝒳) : ℝ :=
  ∑ w, fac false T (p.tab x) w * (min (sw_D π (x, w)) (G (x, w)) * f (x, w))

include mf mG hf hG in
theorem sw_J_int (μ : Measure 𝒳) [IsProbabilityMeasure μ] : Integrable (sw_J f G p π) μ :=
  fiber_int μ (fun w => fac_rule_meas p w) (fun x => fac_nonneg _ _ _ (p.rows x)) (fun x => fac_le_one _ _ _ (p.rows x))
    (g := fun x w => min (sw_D π (x, w)) (G (x, w)) * f (x, w))
    (fun w => ((slice_meas (sw_D_meas π) w).min (slice_meas mG w)).mul (slice_meas mf w)) fun x w => by
      have h1 := sw_D_mem π (x, w); have h2 := hG (x, w); have h3 := hf (x, w)
      exact unit_abs ⟨mul_nonneg (le_min h1.1 h2.1) h3.1, mul_le_one_real ((min_le_left _ _).trans h1.2) h3.1 h3.2⟩

include mf mG hf hG hn in

theorem sw_lower : ∫ x, sw_J f G p π x ∂μ - Fintype.card (Path T) * (sw_b n + 1 / n) ≤ ∫ y, sw_H n f G π y ∂(law μ p π) := by
  have mH := sw_H_meas mf mG n π
  have bH := sw_H_mem hf hG hn π
  rw [int_law μ p π mH fun y => unit_abs (bH y)]
  have i1 := sw_J_int mf mG hf hG p π μ
  have e : ∫ x, sw_J f G p π x ∂μ - Fintype.card (Path T) * (sw_b n + 1 / n)
      = ∫ x, (sw_J f G p π x - Fintype.card (Path T) * (sw_b n + 1 / n)) ∂μ := by
    rw [integral_sub i1 (integrable_const _)]; simp
  rw [e]
  refine integral_mono (i1.sub (integrable_const _)) (fiber_int μ (g := fun x w => sw_H n f G π (x, w)) (p.mass_meas π)
    (fun x => mass_nonneg (p.rows x) (π.rows x)) (fun x => mass_le_one (p.rows x) (π.rows x)) (fun w => slice_meas mH w)
    fun x w => unit_abs (bH (x, w))) fun x => ?_
  have hb := sw_b_mem hn
  have n0 : (0:ℝ) < 1 / n := by have := sw_n2 hn; positivity
  have c : (Fintype.card (Path T) : ℝ) * (sw_b n + 1 / n) = ∑ _w : Path T, (sw_b n + 1 / n) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change ∑ w, _ - _ ≤ _
  rw [c, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have h1 := sw_D_mem π (x, w); have h2 := hG (x, w); have h3 := hf (x, w)
  have k1 := sw_c_ge hn h1.1 h1.2 h2.1 h2.2
  have k2 := sw_c_mem hn h1.2 h2.1
  have k3 : min (sw_D π (x, w)) (G (x, w)) * f (x, w) - (sw_b n + 1 / n) ≤ sw_D π (x, w) * sw_H n f G π (x, w) := by
    unfold sw_H sw_A
    split_ifs with h
    · have := mul_le_mul_of_nonneg_right k1 h3.1
      nlinarith [mul_nonneg hb.1 (sub_nonneg.2 h3.2), mul_nonneg n0.le (sub_nonneg.2 h3.2)]
    · have a1 : min (sw_D π (x, w)) (G (x, w)) ≤ 1 / n := (min_le_right _ _).trans (not_le.1 h).le
      have a2 := mul_le_mul_of_nonneg_right a1 h3.1
      have a3 := mul_le_of_le_one_right n0.le h3.2
      rw [zero_mul, mul_zero]; linarith [hb.1]
  have p0 := fac_nonneg false T _ (p.rows x) w
  have p1 := fac_le_one false T _ (p.rows x) w
  change fac false T (p.tab x) w * _ - _ ≤ fac false T (p.tab x) w * sw_D π (x, w) * sw_H n f G π (x, w)
  have := mul_le_mul_of_nonneg_left k3 p0
  rw [mul_assoc]
  nlinarith [mul_nonneg (sub_nonneg.2 p1) (add_nonneg hb.1 n0.le)]

end

end Full
