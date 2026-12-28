import Full.Appendix.Defs
import Full.World

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def xP (s b : ℝ) : ℝ := 1/2 + s * b / 6

def xE (s b : ℝ) (o : Fin 2) : ℝ := 1/2 - 3 * (so o * s) * b / 16 + s ^ 2 * b ^ 2 / 16

def xV (s b : ℝ) (o a : Fin 2) : ℝ :=
  3/4 - 3 * (so o * s) * b / 20 + (1 - s ^ 2) * (![-(17 * b ^ 2 - b ^ 4) / 160, (b ^ 2 - b ^ 4) / 160] a)

def yV (b : ℝ) (_ a : Fin 2) : ℝ := ![19/20, 11/20 - b ^ 2 / 10] a

section
variable {s b : ℝ} (hs : Sgn s) (b0 : 0 ≤ b) (b1 : b ≤ 1)
include hs b0 b1

theorem xP_mem : xP s b ∈ Set.Icc (1/3:ℝ) (2/3) := by
  unfold xP; rcases hs with rfl | rfl | rfl <;> constructor <;> linarith

theorem xE_mem (o : Fin 2) : xE s b o ∈ Set.Icc (1/4:ℝ) (3/4) := by
  have q : b ^ 2 ≤ 1 := by nlinarith
  have q0 := sq_nonneg b
  unfold xE so
  rcases hs with rfl | rfl | rfl <;> fin_cases o <;> constructor <;> norm_num <;> linarith

theorem xV_mem (o a : Fin 2) : xV s b o a ∈ Set.Icc (3/5:ℝ) (9/10) := by
  have q : b ^ 2 ≤ 1 := by nlinarith
  have q0 := sq_nonneg b
  have r0 : 0 ≤ b ^ 4 := by positivity
  have r1 : b ^ 4 ≤ b ^ 2 := by nlinarith
  unfold xV so
  rcases hs with rfl | rfl | rfl <;> fin_cases o <;> fin_cases a <;> constructor <;> norm_num <;> linarith

end

theorem yV_mem {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) (o a : Fin 2) : yV b o a ∈ Set.Icc (0:ℝ) 1 := by
  have q : b ^ 2 ≤ 1 := by nlinarith
  have q0 := sq_nonneg b
  unfold yV; fin_cases a <;> constructor <;> norm_num <;> linarith

theorem xpick {p e v v' t : ℝ} (e0 : 0 ≤ e) (e1 : 0 ≤ 1 - e) (a1 : 1/40 ≤ p * (1 - v)) (a2 : p * v ≤ 19/40)
    (a3 : p * (1 - v') ≤ 9/40 + t/20) (a4 : 11/40 - t/20 ≤ p * v') :
    max (p * ((1 - e) * (1 - v)) - (1/2) * ((1 - e) * (1 - 19/20))) 0 = p * ((1 - e) * (1 - v)) - (1 - e) / 40 ∧
    max (p * ((1 - e) * v) - (1/2) * ((1 - e) * (19/20))) 0 = 0 ∧
    max (p * (e * (1 - v')) - (1/2) * (e * (1 - (11/20 - t/10)))) 0 = 0 ∧
    max (p * (e * v') - (1/2) * (e * (11/20 - t/10))) 0 = p * (e * v') - (11/40 - t/20) * e := by
  have c1 := mul_le_mul_of_nonneg_left a1 e1
  have c2 := mul_le_mul_of_nonneg_left a2 e1
  have c3 := mul_le_mul_of_nonneg_left a3 e0
  have c4 := mul_le_mul_of_nonneg_left a4 e0
  refine ⟨?_, max_eq_right ?_, max_eq_right ?_, ?_⟩
  · rw [max_eq_left (by linarith)]; ring
  · linarith
  · linarith
  · rw [max_eq_left (by linarith)]; ring

theorem xsigns {s b : ℝ} (hs : Sgn s) (b0 : 0 ≤ b) (b1 : b ≤ 1) (o : Fin 2) :
    1/40 ≤ bn (xP s b) o * (1 - xV s b o 0) ∧ bn (xP s b) o * xV s b o 0 ≤ 19/40 ∧
      bn (xP s b) o * (1 - xV s b o 1) ≤ 9/40 + b ^ 2 / 20 ∧ 11/40 - b ^ 2 / 20 ≤ bn (xP s b) o * xV s b o 1 := by
  have q : b ^ 2 ≤ 1 := by nlinarith
  have q0 := sq_nonneg b
  have r0 : 0 ≤ b ^ 4 := by positivity
  have r1 : b ^ 4 ≤ b ^ 2 := by nlinarith
  unfold xP xV so
  rcases hs with rfl | rfl | rfl <;> fin_cases o <;>
    simp only [Fin.zero_eta, Fin.mk_one, bn_zero, bn_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

def wV' (s b : ℝ) : ℝ := 1/5 + (1 - s ^ 2) * (b ^ 2 * (17 - b ^ 2) / 160) + s ^ 2 * (3 * b ^ 2 / 40)

def wD' (s b : ℝ) : ℝ := (1 - s ^ 2) * (b ^ 2 * (9 - b ^ 2) / 80)

theorem x_tv {s b : ℝ} (hs : Sgn s) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    ftv (mass (obsS (xP s b) (xV s b)) (actS (xE s b))) (mass (obsS (1/2) (yV b)) (actS (xE s b))) = wV' s b := by
  have hE := xE_mem hs b0 b1
  have E0 : ∀ o, 0 ≤ xE s b o := fun o => by linarith [(hE o).1]
  have E1 : ∀ o, 0 ≤ 1 - xE s b o := fun o => by linarith [(hE o).2]
  obtain ⟨a1, a2, a3, a4⟩ := xsigns hs b0 b1 0
  obtain ⟨c1, c2, c3, c4⟩ := xsigns hs b0 b1 1
  obtain ⟨h1, h2, h3, h4⟩ := xpick (E0 0) (E1 0) a1 a2 a3 a4
  obtain ⟨k1, k2, k3, k4⟩ := xpick (E0 1) (E1 1) c1 c2 c3 c4
  unfold ftv
  rw [sum_single]
  have y0 : ∀ o, yV b o 0 = 19/20 := fun _ => rfl
  have y1 : ∀ o, yV b o 1 = 11/20 - b ^ 2 / 10 := fun _ => rfl
  have hf : (1:ℝ) - 1/2 = 1/2 := by norm_num
  simp only [bn_zero, bn_one] at h1 h2 h3 h4 k1 k2 k3 k4
  simp only [Fin.sum_univ_two, mass_gl, bn_zero, bn_one, y0, y1]
  rw [hf, h1, h2, h3, h4, k1, k2, k3, k4]
  unfold xP xE xV so wV'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hs with rfl | rfl | rfl <;> ring

theorem x_loss {s b : ℝ} (hs : Sgn s) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    lossAt (S := Report) (K := fun _ => 0) (fun _ => 0) (obsS (xP s b) (xV s b)) (actS (xE s b)) = wD' s b := by
  have q : b ^ 2 ≤ 1 := by nlinarith
  have q0 := sq_nonneg b
  have r1 : b ^ 4 ≤ b ^ 2 := by nlinarith
  have le : ∀ o, xV s b o 0 ≤ xV s b o 1 := fun o => by
    unfold xV
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : 0 ≤ 1 - s ^ 2 := by rcases hs with rfl | rfl | rfl <;> norm_num
    have h2 : -(17 * b ^ 2 - b ^ 4) / 160 ≤ (b ^ 2 - b ^ 4) / 160 := by linarith
    exact add_le_add_right (mul_le_mul_of_nonneg_left h2 h1) _
  rw [loss_gl]
  simp only [Fin.sum_univ_two, max_eq_right (le _), bn_zero, bn_one]
  unfold xP xV so wD'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hs with rfl | rfl | rfl <;> ring

theorem x_avg (b : ℝ) (w : Path Single) :
    (mass (obsS (xP 1 b) (xV 1 b)) (actS (xE 1 b)) w + mass (obsS (xP (-1) b) (xV (-1) b)) (actS (xE (-1) b)) w) / 2
      = mass (obsS (xP 0 b) (xV 0 b)) (actS (xE 0 b)) w := by
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  simp only [mass_gl]
  unfold xP xE xV so
  fin_cases o <;> fin_cases a <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, bn_zero, bn_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> ring

theorem succ_gl (P : ℝ) (v : Fin 2 → Fin 2 → ℝ) (e : Fin 2 → ℝ) :
    meanSucc (obsS P v) (actS e) = ∑ o, ∑ a, bn P o * (bn (e o) a * v o a) := by
  unfold meanSucc
  rw [sum_single]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun a _ => ?_
  have e0 : ∀ y : Fin 2, outcome Report (fun _ => 0) (gl o a y) = y := fun y => rfl
  simp only [e0, mass_gl, Fin.sum_univ_two, Fin.isValue, zero_ne_one, ite_false, ite_true, bn_one, zero_add]

theorem x_succ (b : ℝ) : meanSucc (obsS (xP 0 b) (xV 0 b)) (actS (xE 0 b)) = meanSucc (obsS (1/2) (yV b)) (actS (xE 0 b)) := by
  rw [succ_gl, succ_gl]
  simp only [Fin.sum_univ_two, bn_zero, bn_one]
  unfold xP xE xV yV so
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end Full
