import Full.SmoothSys
import Full.Appendix.Procedures

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

set_option linter.unusedSectionVars false
noncomputable section
namespace Full

def sw_v (_o a : Fin 2) : ℝ := if a = 0 then 5/8 else 1/8

def sw_qT : Tab Single := obsS (1/2) sw_v

def sw_pT (u : ℝ) : Tab Single := obsS u fun _ _ => 7/8

def sw_πT (θ : ℝ) : Tab Single := actS ![1/2, 1 - θ]

theorem sw_qT_rows : Rows false Single sw_qT := obsS_rows (by constructor <;> norm_num) fun o a => by
  unfold sw_v; split_ifs <;> constructor <;> norm_num
theorem sw_pT_rows {u : ℝ} (hu : u ∈ Set.Icc (2/5:ℝ) (3/5)) : Rows false Single (sw_pT u) :=
  obsS_rows ⟨by linarith [hu.1], by linarith [hu.2]⟩ fun _ _ => by constructor <;> norm_num
theorem sw_πT_rows {θ : ℝ} (hθ : θ ∈ Set.Icc (1/4:ℝ) (3/4)) : Rows true Single (sw_πT θ) := actS_rows fun o => by
  fin_cases o
  · constructor <;> norm_num
  · exact ⟨by change 0 ≤ 1 - θ; linarith [hθ.2], by change 1 - θ ≤ 1; linarith [hθ.1]⟩

theorem sw_err {u θ : ℝ} (hu : u ∈ Set.Icc (2/5:ℝ) (3/5)) (hθ : θ ∈ Set.Icc (1/4:ℝ) (3/4)) :
    ftv (mass (sw_pT u) (sw_πT θ)) (mass sw_qT (sw_πT θ)) = 5/8 - θ / 4 := by
  obtain ⟨u1, u2⟩ := hu
  obtain ⟨t1, t2⟩ := hθ
  unfold ftv
  rw [sum_single]
  simp only [Fin.sum_univ_two, sw_pT, sw_qT, sw_πT, mass_gl, bn_zero, bn_one, sw_v, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_ne_zero, ite_true, ite_false]
  have p0 : ∀ {a : ℝ}, a ≤ 0 → max a 0 = 0 := fun h => max_eq_right h
  have p1 : ∀ {a : ℝ}, 0 ≤ a → max a 0 = a := fun h => max_eq_left h
  rw [p0 (by nlinarith), p1 (by nlinarith), p0 (by nlinarith), p1 (by nlinarith), p0 (by nlinarith), p1 (by nlinarith),
    p0 (by nlinarith), p1 (by nlinarith)]
  ring

theorem sw_mass_pos {u θ : ℝ} (hu : u ∈ Set.Icc (2/5:ℝ) (3/5)) (hθ : θ ∈ Set.Icc (1/4:ℝ) (3/4)) (w : Path Single) :
    0 < mass (sw_pT u) (sw_πT θ) w := by
  obtain ⟨u1, u2⟩ := hu
  obtain ⟨t1, t2⟩ := hθ
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  unfold sw_pT sw_πT
  rw [mass_gl]
  fin_cases o <;> fin_cases a <;> fin_cases y <;> simp [bn] <;> first | positivity | linarith | nlinarith

theorem sw_mass_pos_q {θ : ℝ} (hθ : θ ∈ Set.Icc (1/4:ℝ) (3/4)) (w : Path Single) : 0 < mass sw_qT (sw_πT θ) w := by
  obtain ⟨t1, t2⟩ := hθ
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  unfold sw_qT sw_πT
  rw [mass_gl]
  fin_cases o <;> fin_cases a <;> fin_cases y <;> simp [bn, sw_v] <;> linarith

theorem sw_no_tie {θ : ℝ} (hθ : θ ∈ Set.Icc (1/4:ℝ) (3/4)) (w : Path Single) : mass (sw_pT (1/2)) (sw_πT θ) w ≠ mass sw_qT (sw_πT θ) w := by
  obtain ⟨t1, t2⟩ := hθ
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  unfold sw_qT sw_πT sw_pT
  rw [mass_gl, mass_gl]
  intro h
  have hB : bn (1/2) o ≠ 0 := by
    fin_cases o
    · change (1:ℝ) - 1/2 ≠ 0; norm_num
    · change (1:ℝ)/2 ≠ 0; norm_num
  have hA : bn ((![1/2, 1 - θ] : Fin 2 → ℝ) o) a ≠ 0 := by
    fin_cases o <;> fin_cases a
    · change (1:ℝ) - 1/2 ≠ 0; norm_num
    · change (1:ℝ)/2 ≠ 0; norm_num
    · change 1 - (1 - θ) ≠ 0; linarith
    · change 1 - θ ≠ 0; linarith
  have h' := mul_left_cancel₀ hA (mul_left_cancel₀ hB h)
  have hv : sw_v o a = 5/8 ∨ sw_v o a = 1/8 := by unfold sw_v; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
  fin_cases y
  · change 1 - 7/8 = 1 - sw_v o a at h'; rcases hv with e | e <;> rw [e] at h' <;> norm_num at h'
  · change 7/8 = sw_v o a at h'; rcases hv with e | e <;> rw [e] at h' <;> norm_num at h'

theorem sw_avg {b r θ θm θp u v : ℝ} (hu : b * u = r / 2) (hv : (1 - b) * v = (1 - r) / 2) (hθ : r * θp + (1 - r) * θm = θ) (w : Path Single) :
    b * mass (sw_pT u) (sw_πT θp) w + (1 - b) * mass (sw_pT v) (sw_πT θm) w = mass (sw_pT (1/2)) (sw_πT θ) w := by
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  unfold sw_πT sw_pT
  rw [mass_gl, mass_gl, mass_gl]
  generalize bn (7/8) y = c
  subst hθ
  fin_cases o <;> fin_cases a <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, bn_zero, bn_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination (-(1 - 1/2) * c) * hu + (-(1 - 1/2) * c) * hv
  · linear_combination (-(1/2) * c) * hu + (-(1/2) * c) * hv
  · linear_combination (θp * c) * hu + (θm * c) * hv
  · linear_combination ((1 - θp) * c) * hu + ((1 - θm) * c) * hv

theorem sw_weights {r : ℝ} (r0 : 0 < r) (r1 : r < 1) : ∃ b η u v : ℝ, 0 < η ∧ b = r + η ∧ 0 ≤ b ∧ b ≤ 1 ∧
    u ∈ Set.Icc (2/5:ℝ) (3/5) ∧ v ∈ Set.Icc (2/5:ℝ) (3/5) ∧ b * u = r / 2 ∧ (1 - b) * v = (1 - r) / 2 := by
  let η := min r (1 - r) / 8
  have e0 : 0 < η := by have := lt_min r0 (sub_pos.2 r1); positivity
  have e1 : η ≤ r / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have e2 : η ≤ (1 - r) / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have b0 : 0 < r + η := by linarith
  have b1 : 0 < 1 - (r + η) := by linarith
  refine ⟨r + η, η, r / 2 / (r + η), (1 - r) / 2 / (1 - (r + η)), e0, rfl, b0.le, by linarith, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [le_div_iff₀ b0]; linarith
  · rw [div_le_iff₀ b0]; linarith
  · rw [le_div_iff₀ b1]; linarith
  · rw [div_le_iff₀ b1]; linarith
  · field_simp
  · field_simp

end Full
