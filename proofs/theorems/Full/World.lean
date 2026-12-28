import Full.DecTree
import Full.Library

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def bn (r : ℝ) : Fin 2 → ℝ := ![1 - r, r]
@[simp] theorem bn_zero (r : ℝ) : bn r 0 = 1 - r := rfl
@[simp] theorem bn_one (r : ℝ) : bn r 1 = r := rfl

theorem bn_simplex {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : bn r ∈ Simplex (Fin 2) := by
  refine ⟨fun i => ?_, by rw [Fin.sum_univ_two]; simp⟩
  fin_cases i
  · change 0 ≤ 1 - r; linarith
  · exact h0

def obsS (P : ℝ) (v : Fin 2 → Fin 2 → ℝ) : Tab Single :=
  (show Tab (.node false 1 fun _ => .node true 1 fun _ => .node false 1 fun _ => .leaf) from
    (bn P, fun o => (0, fun a => (bn (v o a), fun _ => ()))))

def actS (e : Fin 2 → ℝ) : Tab Single :=
  (show Tab (.node false 1 fun _ => .node true 1 fun _ => .node false 1 fun _ => .leaf) from
    (0, fun o => (bn (e o), fun _ => (0, fun _ => ()))))

def gl (o a y : Fin 2) : Path Single := glue Report (fun _ => 0) ⟨o, ()⟩ a y

theorem gl_surj (w : Path Single) : ∃ o a y, w = gl o a y := by
  obtain ⟨⟨o, ⟨⟩⟩, a, y, rfl⟩ := glue_surj Report (fun _ => 0) w
  exact ⟨o, a, y, rfl⟩

theorem sum_report (g : Path Report → ℝ) : ∑ h, g h = ∑ o : Fin 2, g ⟨o, ()⟩ :=
  (sum_path _ g).trans (Finset.sum_congr rfl fun _ _ => Fintype.sum_unique (ι := Unit) _)

theorem sum_single (g : Path Single → ℝ) : ∑ w, g w = ∑ o : Fin 2, ∑ a : Fin 2, ∑ y : Fin 2, g (gl o a y) :=
  (sum_glue Report (fun _ => 0) g).trans (sum_report _)

theorem mass_gl (P : ℝ) (v : Fin 2 → Fin 2 → ℝ) (e : Fin 2 → ℝ) (o a y : Fin 2) :
    mass (obsS P v) (actS e) (gl o a y) = bn P o * (bn (e o) a * bn (v o a) y) := by
  refine (mass_glue Report (fun _ => 0) _ _ ⟨o, ()⟩ a y).trans ?_
  change bn P o * 1 * (bn (e o) a * bn (v o a) y) = _
  rw [mul_one]

theorem fac_true_gl (e : Fin 2 → ℝ) (o a y : Fin 2) : fac true Single (actS e) (gl o a y) = bn (e o) a := by
  change (1:ℝ) * (bn (e o) a * (1 * 1)) = _; ring

theorem fac_false_gl (P : ℝ) (v : Fin 2 → Fin 2 → ℝ) (o a y : Fin 2) :
    fac false Single (obsS P v) (gl o a y) = bn P o * bn (v o a) y := by
  change bn P o * (1 * (bn (v o a) y * 1)) = _; ring

theorem obsS_rows {P : ℝ} {v : Fin 2 → Fin 2 → ℝ} (hP : P ∈ Set.Icc (0:ℝ) 1) (hv : ∀ o a, v o a ∈ Set.Icc (0:ℝ) 1) :
    Rows false Single (obsS P v) :=
  ⟨bn_simplex hP.1 hP.2, fun o => ⟨rfl, fun a => ⟨bn_simplex (hv o a).1 (hv o a).2, fun _ => trivial⟩⟩⟩

theorem actS_rows {e : Fin 2 → ℝ} (he : ∀ o, e o ∈ Set.Icc (0:ℝ) 1) : Rows true Single (actS e) :=
  ⟨rfl, fun o => ⟨bn_simplex (he o).1 (he o).2, fun _ => ⟨rfl, fun _ => trivial⟩⟩⟩

theorem actS_floor {e : Fin 2 → ℝ} (he : ∀ o, e o ∈ Set.Icc (1/4:ℝ) (3/4)) : Floor (1/4) Single (actS e) := by
  refine ⟨fun h => absurd h (by decide), fun o => ⟨fun _ i => ?_, fun _ => ⟨fun h => absurd h (by decide), fun _ => trivial⟩⟩⟩
  have := he o
  change 1/4 ≤ bn (e o) i
  fin_cases i
  · change 1/4 ≤ 1 - e o; linarith [this.2]
  · exact this.1

theorem loss_gl (P : ℝ) (v : Fin 2 → Fin 2 → ℝ) (e : Fin 2 → ℝ) :
    lossAt (S := Report) (K := fun _ => 0) (fun _ => 0) (obsS P v) (actS e) = ∑ o, bn P o * (max (v o 0) (v o 1) - v o 0) := by
  unfold lossAt
  rw [sum_report]
  refine Finset.sum_congr rfl fun o _ => ?_
  have e1 : reach Report (fun _ => 0) (obsS P v) (actS e) ⟨o, ()⟩ = bn P o := mul_one _
  have e2 : ∀ a : Fin 2, succ Report (fun _ => 0) (obsS P v) ⟨o, ()⟩ a = v o a := fun a => rfl
  rw [e1]
  refine congrArg (bn P o * ·) ?_
  unfold regret
  refine congrArg₂ (· - ·) ?_ rfl
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) (max_le ?_ ?_)
  · have : (a : Fin 2) = 0 ∨ (a : Fin 2) = 1 := by have := a.2; rcases a with ⟨a, h⟩; interval_cases a <;> simp
    rcases this with h | h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _
  · exact le_best (S := Report) (K := fun _ => 0) (p := obsS P v) ⟨o, ()⟩ (0 : Fin 2)
  · exact le_best (S := Report) (K := fun _ => 0) (p := obsS P v) ⟨o, ()⟩ (1 : Fin 2)

def so : Fin 2 → ℝ := ![-1, 1]

def wP (s b : ℝ) : ℝ := 1/2 + s * b / 4

def wE (s b : ℝ) (o : Fin 2) : ℝ := 1/2 - so o * s * b / 4 + s ^ 2 * b ^ 2 / 8

def wV (s δ b : ℝ) (o a : Fin 2) : ℝ :=
  3/4 - so o * s * b / 4 + (1 - s ^ 2) * (![-b ^ 2 / 4 + b ^ 4 / 32 + δ * b ^ 2, -b ^ 4 / 32 - δ * b ^ 2] a)

def qV (_ a : Fin 2) : ℝ := ![19/20, 11/20] a

def Sgn (s : ℝ) : Prop := s = 0 ∨ s = 1 ∨ s = -1

section
variable {s δ b : ℝ} (hs : Sgn s) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1/10) (b0 : 0 ≤ b) (b1 : b ≤ 1/8)
include hs b0 b1

theorem wP_mem : wP s b ∈ Set.Icc (7/16:ℝ) (9/16) := by
  unfold wP; rcases hs with rfl | rfl | rfl <;> constructor <;> linarith

theorem wE_mem (o : Fin 2) : wE s b o ∈ Set.Icc (1/4:ℝ) (3/4) := by
  have q : b ^ 2 ≤ 1/8 := by nlinarith
  have q0 := sq_nonneg b
  unfold wE so
  rcases hs with rfl | rfl | rfl <;> fin_cases o <;> constructor <;> norm_num <;> linarith

include δ0 δ1 in
theorem wV_mem (o a : Fin 2) : wV s δ b o a ∈ Set.Icc (17/25:ℝ) (41/50) := by
  have q : b ^ 2 ≤ 1/64 := by nlinarith
  have q0 := sq_nonneg b
  have r0 : 0 ≤ b ^ 4 := by positivity
  have r1 : b ^ 4 ≤ 1/64 := by nlinarith
  have d0 : 0 ≤ δ * b ^ 2 := mul_nonneg δ0 q0
  have d1 : δ * b ^ 2 ≤ 1/64 := by nlinarith
  unfold wV so
  rcases hs with rfl | rfl | rfl <;> fin_cases o <;> fin_cases a <;> constructor <;> norm_num <;> linarith

end

theorem pick0 {p e v : ℝ} (e0 : 0 ≤ e) (hp : p ∈ Set.Icc (7/16:ℝ) (9/16)) (hv : v ∈ Set.Icc (17/25:ℝ) (41/50)) :
    max (p * (e * (1 - v)) - (1/2) * (e * (1 - 19/20))) 0 = p * (e * (1 - v)) - e / 40 ∧
    max (p * (e * v) - (1/2) * (e * (19/20))) 0 = 0 ∧
    max (p * (e * (1 - v)) - (1/2) * (e * (1 - 11/20))) 0 = 0 ∧
    max (p * (e * v) - (1/2) * (e * (11/20))) 0 = p * (e * v) - 11 * e / 40 := by
  obtain ⟨p0, p1⟩ := hp
  obtain ⟨v0, v1⟩ := hv
  have a1 : 1/40 ≤ p * (1 - v) := by nlinarith
  have a2 : p * v ≤ 19/40 := by nlinarith
  have a3 : p * (1 - v) ≤ 9/40 := by nlinarith
  have a4 : 11/40 ≤ p * v := by nlinarith
  have c1 := mul_le_mul_of_nonneg_left a1 e0
  have c2 := mul_le_mul_of_nonneg_left a2 e0
  have c3 := mul_le_mul_of_nonneg_left a3 e0
  have c4 := mul_le_mul_of_nonneg_left a4 e0
  refine ⟨?_, max_eq_right ?_, max_eq_right ?_, ?_⟩
  · rw [max_eq_left (by linarith)]; ring
  · linarith
  · linarith
  · rw [max_eq_left (by linarith)]; ring

theorem world_tv {s δ b : ℝ} (hs : Sgn s) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1/10) (b0 : 0 ≤ b) (b1 : b ≤ 1/8) :
    ftv (mass (obsS (wP s b) (wV s δ b)) (actS (wE s b))) (mass (obsS (1/2) qV) (actS (wE s b)))
      = 1/5 + b ^ 2 * (4 - b ^ 2) / 32 - s ^ 2 * b ^ 2 / 16 - (1 - s ^ 2) * δ * b ^ 2 := by
  have hP := wP_mem hs b0 b1
  have hP' : 1 - wP s b ∈ Set.Icc (7/16:ℝ) (9/16) := ⟨by linarith [hP.2], by linarith [hP.1]⟩
  have hE := wE_mem hs b0 b1
  have hV := wV_mem hs δ0 δ1 b0 b1
  have E0 : ∀ o, 0 ≤ wE s b o := fun o => by linarith [(hE o).1]
  have E1 : ∀ o, 0 ≤ 1 - wE s b o := fun o => by linarith [(hE o).2]
  unfold ftv
  rw [sum_single]
  simp only [Fin.sum_univ_two, mass_gl, bn_zero, bn_one]
  have k0 : ∀ o, qV o 0 = 19/20 := fun _ => rfl
  have k1 : ∀ o, qV o 1 = 11/20 := fun _ => rfl
  simp only [k0, k1]
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
  rw [(pick0 (E1 0) hP' (hV 0 0)).1, (pick0 (E1 0) hP' (hV 0 0)).2.1, (pick0 (E0 0) hP' (hV 0 1)).2.2.1, (pick0 (E0 0) hP' (hV 0 1)).2.2.2,
    (pick0 (E1 1) hP (hV 1 0)).1, (pick0 (E1 1) hP (hV 1 0)).2.1, (pick0 (E0 1) hP (hV 1 1)).2.2.1, (pick0 (E0 1) hP (hV 1 1)).2.2.2]
  unfold wP wE wV so
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hs with rfl | rfl | rfl <;> ring

theorem world_loss {s δ b : ℝ} (hs : Sgn s) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1/10) (b0 : 0 ≤ b) (b1 : b ≤ 1/8) :
    lossAt (S := Report) (K := fun _ => 0) (fun _ => 0) (obsS (wP s b) (wV s δ b)) (actS (wE s b))
      = (1 - s ^ 2) * (b ^ 2 * (4 - b ^ 2) / 16 - 2 * δ * b ^ 2) := by
  have q : b ^ 2 ≤ 1/64 := by nlinarith
  have q0 := sq_nonneg b
  have le : ∀ o, wV s δ b o 0 ≤ wV s δ b o 1 := fun o => by
    unfold wV
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : 0 ≤ 1 - s ^ 2 := by rcases hs with rfl | rfl | rfl <;> norm_num
    have h2 : -b ^ 2 / 4 + b ^ 4 / 32 + δ * b ^ 2 ≤ -b ^ 4 / 32 - δ * b ^ 2 := by
      have : b ^ 4 = b ^ 2 * b ^ 2 := by ring
      nlinarith [mul_nonneg q0 (sub_nonneg.2 δ1), mul_nonneg q0 (sub_nonneg.2 q)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h2 h1) _
  rw [loss_gl]
  simp only [Fin.sum_univ_two, max_eq_right (le _), bn_zero, bn_one]
  unfold wP wV so
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem world_avg (b : ℝ) (w : Path Single) :
    (mass (obsS (wP 1 b) (wV 1 0 b)) (actS (wE 1 b)) w + mass (obsS (wP (-1) b) (wV (-1) 0 b)) (actS (wE (-1) b)) w) / 2
      = mass (obsS (wP 0 b) (wV 0 0 b)) (actS (wE 0 b)) w := by
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  simp only [mass_gl]
  unfold wP wE wV so
  fin_cases o <;> fin_cases a <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, bn_zero, bn_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> ring

theorem world_pos {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1/8) (w : Path Single) :
    1/25 ≤ mass (obsS (wP 0 b) (wV 0 0 b)) (actS (wE 0 b)) w := by
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  have hV := wV_mem (s := 0) (δ := 0) (Or.inl rfl) le_rfl (by norm_num) b0 b1 o a
  rw [mass_gl]
  have h1 : bn (wP 0 b) o = 1/2 := by unfold wP; fin_cases o <;> simp <;> norm_num
  have h2 : bn (wE 0 b o) a = 1/2 := by unfold wE; fin_cases a <;> simp <;> norm_num
  have h3 : 9/50 ≤ bn (wV 0 0 b o a) y := by
    fin_cases y
    · change 9/50 ≤ 1 - wV 0 0 b o a; linarith [hV.2]
    · change 9/50 ≤ wV 0 0 b o a; linarith [hV.1]
  rw [h1, h2]; linarith

theorem world_close {δ b : ℝ} (δ0 : 0 ≤ δ) (b0 : 0 ≤ b) (b1 : b ≤ 1/8) (w : Path Single) :
    |mass (obsS (wP 0 b) (wV 0 δ b)) (actS (wE 0 b)) w - mass (obsS (wP 0 b) (wV 0 0 b)) (actS (wE 0 b)) w|
      ≤ δ * mass (obsS (wP 0 b) (wV 0 0 b)) (actS (wE 0 b)) w := by
  have h0 := world_pos b0 b1 w
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  have h1 : bn (wP 0 b) o = 1/2 := by unfold wP; fin_cases o <;> simp <;> norm_num
  have h2 : bn (wE 0 b o) a = 1/2 := by unfold wE; fin_cases a <;> simp <;> norm_num
  have q : b ^ 2 ≤ 1/64 := by nlinarith
  have q0 := sq_nonneg b
  have h3 : |bn (wV 0 δ b o a) y - bn (wV 0 0 b o a) y| = δ * b ^ 2 := by
    have d0 : 0 ≤ δ * b ^ 2 := mul_nonneg δ0 q0
    unfold wV
    fin_cases a <;> fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, bn_zero, bn_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    · rw [← abs_neg, ← abs_of_nonneg d0]; congr 1; ring_nf; rw [abs_of_nonneg (by linarith)]
    · rw [← abs_of_nonneg d0]; congr 1; ring_nf; rw [abs_of_nonneg (by linarith)]
    · rw [← abs_of_nonneg d0]; congr 1; ring_nf; rw [abs_of_nonneg (by linarith)]
    · rw [← abs_neg, ← abs_of_nonneg d0]; congr 1; ring_nf; rw [abs_of_nonneg (by linarith)]
  rw [mass_gl] at h0
  rw [h1, h2] at h0
  rw [mass_gl, mass_gl, h1, h2]
  have e : (1/2:ℝ) * (1/2 * bn (wV 0 δ b o a) y) - 1/2 * (1/2 * bn (wV 0 0 b o a) y) = 1/4 * (bn (wV 0 δ b o a) y - bn (wV 0 0 b o a) y) := by ring
  rw [e, abs_mul, h3, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  have t1 : 1/4 * (δ * b ^ 2) ≤ δ * (1/25) := by nlinarith
  exact t1.trans (mul_le_mul_of_nonneg_left h0 δ0)

end Full
