import Full.Appendix.RatesLowerBase
import Full.Appendix.RatesLowerReal

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def rl_sg (s : Bool) : ℝ := if s then 1 else -1

theorem rl_sg_abs (s : Bool) : |rl_sg s| = 1 := by cases s <;> simp [rl_sg]

def rl_c (ε t : ℝ) (s : Bool) : ℝ := 1 + (1 - ε) * (rl_sg s * t)

theorem rl_c_sum (ε t : ℝ) : (rl_c ε t true + rl_c ε t false) / 2 = 1 := by simp [rl_c, rl_sg]; ring

theorem rl_c_nonneg {ε t : ℝ} (hε : ε = 0 ∨ ε = 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (s : Bool) : 0 ≤ rl_c ε t s := by
  rcases hε with rfl | rfl <;> cases s <;> simp [rl_c, rl_sg] <;> linarith

namespace rl_Tilt
variable {T : Tree} {ε : ℝ} {q p π : Tab T} {g : Path T → ℝ} (X : rl_Tilt ε T q p π g)

def pt (t : ℝ) (s : Bool) : Tab T := X.P (rl_sg s * t)

def at' (t δ : ℝ) (s : Bool) : Tab T := X.D (δ * (t - rl_sg s))

theorem dabs {t δ : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d0 : 0 ≤ δ) (s : Bool) : |δ * (t - rl_sg s)| ≤ 2 * δ := by
  rw [abs_mul, abs_of_nonneg d0]
  have : |t - rl_sg s| ≤ 2 := by
    cases s <;> simp only [rl_sg, ite_true, Bool.false_eq_true, ite_false] <;> rw [abs_le] <;> constructor <;> linarith
  nlinarith

theorem pt_rows {t : ℝ} (t0 : 0 ≤ t) (ht : t ≤ X.τ) (s : Bool) : Rows false T (X.pt t s) :=
  X.rP _ (by rw [abs_mul, rl_sg_abs, one_mul, abs_of_nonneg t0]; exact ht)

theorem at_rows {t δ : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d0 : 0 ≤ δ) (hd : 2 * δ ≤ X.τ) (s : Bool) : Rows true T (X.at' t δ s) :=
  X.rD _ ((dabs t0 t1 d0 s).trans hd)

def wt (t : ℝ) (s : Bool) (w : Path T) : ℝ := rl_c ε t s * (1 + ε * (rl_sg s * t) * X.A w)

theorem wt_eq (hε : ε = 0 ∨ ε = 1) (t : ℝ) (s : Bool) (w : Path T) :
    X.wt t s w = 1 + rl_sg s * t * (if ε = 0 then 1 else X.A w) := by
  unfold wt rl_c
  rcases hε with rfl | rfl
  · simp
  · simp

theorem mass_type (t δ : ℝ) (s : Bool) (w : Path T) : rl_c ε t s * mass (X.pt t s) (X.at' t δ s) w
    = fac false T p w * (X.wt t s w * (fac true T π w + δ * (t - rl_sg s) * X.U w)) := by
  unfold mass pt at' wt
  rw [X.fP, X.fD]; ring

theorem mass_model (t δ : ℝ) (s : Bool) (w : Path T) :
    mass q (X.at' t δ s) w = mass q π w + δ * (t - rl_sg s) * (fac false T q w * X.U w) := by
  unfold mass at'
  rw [X.fD]; ring

theorem avg_real (hε : ε = 0 ∨ ε = 1) (t δ : ℝ) (w : Path T) : (rl_c ε t true * mass (X.pt t true) (X.at' t δ true) w +
    rl_c ε t false * mass (X.pt t false) (X.at' t δ false) w) / 2 = mass p π w := by
  rw [X.mass_type, X.mass_type, X.wt_eq hε, X.wt_eq hε]
  have h : (if ε = 0 then 1 else X.A w) * X.U w = X.U w := by
    split_ifs
    · exact one_mul _
    · exact X.AU w
  unfold mass
  simp only [rl_sg, ite_true, Bool.false_eq_true, ite_false]
  linear_combination (- fac false T p w * δ * t) * h

theorem avg_model (t δ : ℝ) (w : Path T) : (mass q (X.at' t δ true) w + mass q (X.at' t δ false) w) / 2
    = mass q π w + δ * t * (fac false T q w * X.U w) := by
  rw [X.mass_model, X.mass_model]
  simp only [rl_sg, ite_true, Bool.false_eq_true, ite_false]; ring

theorem consts (hε : ε = 0 ∨ ε = 1) (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
    (nt : ∀ w, mass p π w ≠ mass q π w) :
    ∃ t δ₀ : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ X.τ ∧ 0 < δ₀ ∧ 2 * δ₀ ≤ X.τ ∧ ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ s w,
      max (rl_c ε t s * mass (X.pt t s) (X.at' t δ s) w - mass q (X.at' t δ s) w) 0
        = (rl_c ε t s * mass (X.pt t s) (X.at' t δ s) w - mass q (X.at' t δ s) w) * rl_ev (mass p π) (mass q π) w := by
  obtain ⟨w₀⟩ := instNonemptyPath T
  obtain ⟨w₁, -, hw₁⟩ := Finset.exists_min_image Finset.univ (fun w => |mass p π w - mass q π w|) ⟨w₀, Finset.mem_univ _⟩
  let η := |mass p π w₁ - mass q π w₁|
  have η0 : 0 < η := abs_pos.2 (sub_ne_zero.2 (nt w₁))
  have ηw : ∀ w, η ≤ |mass p π w - mass q π w| := fun w => hw₁ w (Finset.mem_univ w)
  let K : ℝ := 1 + ∑ w, |X.A w| + ∑ w, |X.U w|
  have sA : 0 ≤ ∑ w, |X.A w| := Finset.sum_nonneg fun w _ => abs_nonneg _
  have sU : 0 ≤ ∑ w, |X.U w| := Finset.sum_nonneg fun w _ => abs_nonneg _
  have KA : ∀ w, |if ε = 0 then 1 else X.A w| ≤ K := fun w => by
    have := Finset.single_le_sum (f := fun w => |X.A w|) (fun w _ => abs_nonneg _) (Finset.mem_univ w)
    split_ifs
    · rw [abs_one]; simp only [K]; linarith
    · simp only [K]; linarith
  have KU : ∀ w, |X.U w| ≤ K := fun w => by
    have := Finset.single_le_sum (f := fun w => |X.U w|) (fun w _ => abs_nonneg _) (Finset.mem_univ w)
    simp only [K]; linarith
  have K1 : 1 ≤ K := by simp only [K]; linarith
  let t : ℝ := min (min 1 X.τ) (η / (8 * K))
  let δ₀ : ℝ := min (X.τ / 2) (η / (8 * ((1 + K) * (2 * K))))
  have t0 : 0 < t := lt_min (lt_min one_pos X.τ0) (by positivity)
  have t1 : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have tK : t * K ≤ η / 8 := by
    have : t ≤ η / (8 * K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have dK : δ₀ * ((1 + K) * (2 * K)) ≤ η / 8 := by
    have : δ₀ ≤ η / (8 * ((1 + K) * (2 * K))) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨t, δ₀, t0, t1, (min_le_left _ _).trans (min_le_right _ _), lt_min (half_pos X.τ0) (by positivity), ?_, fun δ d0 hd s w => ?_⟩
  · have : δ₀ ≤ X.τ / 2 := min_le_left _ _
    linarith
  have fp0 := fac_nonneg false T p hp w
  have fp1 := fac_le_one false T p hp w
  have fq0 := fac_nonneg false T q hq w
  have fq1 := fac_le_one false T q hq w
  have fπ0 := fac_nonneg true T π hπ w
  have fπ1 := fac_le_one true T π hπ w
  have dt := dabs t0.le t1 d0 s
  have dd : δ * ((1 + K) * (2 * K)) ≤ η / 8 := (mul_le_mul_of_nonneg_right hd (by positivity)).trans dK
  have mU : |δ * (t - rl_sg s) * X.U w| ≤ 2 * δ * K := by
    rw [abs_mul]; exact mul_le_mul dt (KU w) (abs_nonneg _) (by linarith)

  have e1 : |rl_c ε t s * mass (X.pt t s) (X.at' t δ s) w - mass p π w| ≤ η / 4 := by
    rw [X.mass_type, X.wt_eq hε]
    set a := if ε = 0 then 1 else X.A w
    have : fac false T p w * ((1 + rl_sg s * t * a) * (fac true T π w + δ * (t - rl_sg s) * X.U w)) - mass p π w
        = fac false T p w * (rl_sg s * t * a * fac true T π w + (1 + rl_sg s * t * a) * (δ * (t - rl_sg s) * X.U w)) := by
      unfold mass; ring
    rw [this, abs_mul, abs_of_nonneg fp0]
    have b1 : |rl_sg s * t * a| ≤ t * K := by
      rw [abs_mul, abs_mul, rl_sg_abs, one_mul, abs_of_pos t0]; exact mul_le_mul_of_nonneg_left (KA w) t0.le
    have b2 : |rl_sg s * t * a * fac true T π w| ≤ η / 8 := by
      rw [abs_mul, abs_of_nonneg fπ0]
      exact (mul_le_of_le_one_right (abs_nonneg _) fπ1).trans (b1.trans tK)
    have b3 : |1 + rl_sg s * t * a| ≤ 1 + K := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      have : t * K ≤ K := mul_le_of_le_one_left (by linarith) t1
      linarith
    have b4 : |(1 + rl_sg s * t * a) * (δ * (t - rl_sg s) * X.U w)| ≤ η / 8 := by
      rw [abs_mul]
      refine (mul_le_mul b3 mU (abs_nonneg _) (by linarith)).trans (le_trans (le_of_eq (by ring)) dd)
    refine (mul_le_of_le_one_left (abs_nonneg _) fp1).trans ((abs_add_le _ _).trans ?_)
    linarith

  have e2 : |mass q (X.at' t δ s) w - mass q π w| ≤ η / 8 := by
    rw [X.mass_model]
    have : mass q π w + δ * (t - rl_sg s) * (fac false T q w * X.U w) - mass q π w = fac false T q w * (δ * (t - rl_sg s) * X.U w) := by ring
    rw [this, abs_mul, abs_of_nonneg fq0]
    refine (mul_le_of_le_one_left (abs_nonneg _) fq1).trans (mU.trans (le_trans ?_ dd))
    have : 0 ≤ δ * (K * (2 * K)) := by positivity
    nlinarith
  have h1 := abs_le.1 e1
  have h2 := abs_le.1 e2
  have h3 := ηw w
  unfold rl_ev
  split_ifs with h
  · rw [abs_of_pos (by linarith)] at h3
    rw [mul_one, max_eq_left (by linarith)]
  · have : mass p π w < mass q π w := lt_of_le_of_ne (not_lt.1 h) (nt w)
    rw [abs_of_neg (by linarith)] at h3
    rw [mul_zero, max_eq_right (by linarith)]

end rl_Tilt
end Full
