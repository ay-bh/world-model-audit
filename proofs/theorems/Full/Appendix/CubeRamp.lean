import Full.Bump

open MeasureTheory
open scoped BigOperators Topology ContDiff

noncomputable section
namespace Full

def sqe : ℝ := 1 / 2 ^ 24

def sq_rho (s : ℝ) : ℝ := 512 * (Real.smoothTransition (s / sqe) * Real.smoothTransition ((1/512 - s) / sqe))

def sq_ramp (y : ℝ) : ℝ := ∫ s in (0:ℝ)..y, sq_rho s

theorem sqe_pos : 0 < sqe := by unfold sqe; positivity

theorem sq_rho_smooth : ContDiff ℝ ∞ sq_rho := by
  unfold sq_rho
  exact contDiff_const.mul ((Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))

theorem sq_rho_cont : Continuous sq_rho := sq_rho_smooth.continuous

theorem sq_rho_mem (s : ℝ) : sq_rho s ∈ Set.Icc (0:ℝ) 512 := by
  have a0 := Real.smoothTransition.nonneg (s / sqe)
  have a1 := Real.smoothTransition.le_one (s / sqe)
  have b0 := Real.smoothTransition.nonneg ((1/512 - s) / sqe)
  have b1 := Real.smoothTransition.le_one ((1/512 - s) / sqe)
  unfold sq_rho
  exact ⟨by positivity, by nlinarith [mul_nonneg a0 b0]⟩

theorem sq_rho_left {s : ℝ} (h : s ≤ 0) : sq_rho s = 0 := by
  unfold sq_rho
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h sqe_pos.le)]; ring

theorem sq_rho_right {s : ℝ} (h : 1/512 ≤ s) : sq_rho s = 0 := by
  unfold sq_rho
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (show 1/512 - s ≤ 0 by linarith) sqe_pos.le)]; ring

theorem sq_rho_mid {s : ℝ} (h1 : sqe ≤ s) (h2 : s ≤ 1/512 - sqe) : sq_rho s = 512 := by
  unfold sq_rho
  rw [Real.smoothTransition.one_of_one_le ((one_le_div sqe_pos).2 h1), Real.smoothTransition.one_of_one_le ((one_le_div sqe_pos).2 (by linarith))]
  ring

theorem sq_rho_int (a b : ℝ) : IntervalIntegrable sq_rho volume a b := sq_rho_cont.intervalIntegrable a b

theorem sq_ramp_deriv (y : ℝ) : HasDerivAt sq_ramp (sq_rho y) y := (sq_rho_cont.integral_hasStrictDerivAt 0 y).hasDerivAt

theorem sq_ramp_smooth : ContDiff ℝ ∞ sq_ramp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun y => (sq_ramp_deriv y).differentiableAt, ?_⟩
  have : deriv sq_ramp = sq_rho := funext fun y => (sq_ramp_deriv y).deriv
  rw [this]; exact sq_rho_smooth

theorem sq_ramp_add (a b : ℝ) : sq_ramp b = sq_ramp a + ∫ s in a..b, sq_rho s :=
  (intervalIntegral.integral_add_adjacent_intervals (sq_rho_int 0 a) (sq_rho_int a b)).symm

theorem sq_ramp_mono : Monotone sq_ramp := fun a b h => by
  rw [sq_ramp_add a b]
  have := intervalIntegral.integral_nonneg (μ := volume) h fun s (_ : s ∈ Set.Icc a b) => (sq_rho_mem s).1
  linarith

theorem sq_ramp_left {y : ℝ} (h : y ≤ 0) : sq_ramp y = 0 := by
  have e : ∫ s in y..0, sq_rho s = ∫ _s in y..0, (0:ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le h] at hs
    exact sq_rho_left hs.2
  have h0 : sq_ramp 0 = 0 := intervalIntegral.integral_same
  have := sq_ramp_add y 0
  rw [e, h0] at this
  simpa using this.symm

theorem sq_ramp_nonneg (y : ℝ) : 0 ≤ sq_ramp y := by
  rcases le_total y 0 with h | h
  · rw [sq_ramp_left h]
  · have := sq_ramp_mono h
    rwa [sq_ramp_left le_rfl] at this

theorem sq_ramp_le_one (y : ℝ) : sq_ramp y ≤ 1 := by
  have key : sq_ramp (1/512) ≤ 1 := by
    have := intervalIntegral.integral_mono_on (a := (0:ℝ)) (b := 1/512) (by norm_num) (sq_rho_int 0 (1/512)) (intervalIntegrable_const (c := (512:ℝ)))
      fun s _ => (sq_rho_mem s).2
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const]; norm_num
  rcases le_total y (1/512) with h | h
  · exact (sq_ramp_mono h).trans key
  · have e : ∫ s in (1/512)..y, sq_rho s = ∫ _s in (1/512)..y, (0:ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le h] at hs
      exact sq_rho_right hs.1
    rw [sq_ramp_add (1/512) y, e]; simpa using key

theorem sq_ramp_low (y : ℝ) : min (512 * y) 1 - 1024 * sqe ≤ sq_ramp y := by
  have e0 := sqe_pos
  have e1 : 2 * sqe ≤ 1/512 := by unfold sqe; norm_num
  have mid : ∀ y, sqe ≤ y → y ≤ 1/512 - sqe → 512 * y - 512 * sqe ≤ sq_ramp y := fun y h1 h2 => by
    have e : ∫ s in sqe..y, sq_rho s = ∫ _s in sqe..y, (512:ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le h1] at hs
      exact sq_rho_mid hs.1 (hs.2.trans h2)
    rw [sq_ramp_add sqe y, e, intervalIntegral.integral_const, smul_eq_mul]
    linarith [sq_ramp_nonneg sqe]
  have m1 := min_le_left (512 * y) 1
  have m2 := min_le_right (512 * y) 1
  rcases le_total y sqe with h | h
  · linarith [sq_ramp_nonneg y]
  rcases le_total y (1/512 - sqe) with h' | h'
  · linarith [mid y h h']
  · have := (mid (1/512 - sqe) (by linarith) le_rfl).trans (sq_ramp_mono h')
    linarith

end Full
