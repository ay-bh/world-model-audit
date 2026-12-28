import Full.Appendix.IntervalPower
import Full.FitLoss

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def flBil (P₁ P₂ N₁ N₂ : ℝ) (t : Fin 3 → ℝ) : ℝ :=
  t 2 * (t 0 * P₁ + (1 - t 0) * P₂ - (t 1 * N₁ + (1 - t 1) * N₂))

theorem flBil_le {P₁ P₂ N₁ N₂ : ℝ} {t : Fin 3 → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) :
    flBil P₁ P₂ N₁ N₂ t ≤ max (max P₁ P₂ - min N₁ N₂) 0 := by
  have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
  have a : t 0 * P₁ + (1 - t 0) * P₂ ≤ max P₁ P₂ := by
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left P₁ P₂) h0.1,
      mul_le_mul_of_nonneg_left (le_max_right P₁ P₂) (sub_nonneg.2 h0.2)]
  have b : min N₁ N₂ ≤ t 1 * N₁ + (1 - t 1) * N₂ := by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left N₁ N₂) h1.1,
      mul_le_mul_of_nonneg_left (min_le_right N₁ N₂) (sub_nonneg.2 h1.2)]
  have c := le_max_left (max P₁ P₂ - min N₁ N₂) 0
  have c0 := le_max_right (max P₁ P₂ - min N₁ N₂) 0
  unfold flBil
  calc _ ≤ t 2 * max (max P₁ P₂ - min N₁ N₂) 0 := mul_le_mul_of_nonneg_left (by linarith) h2.1
    _ ≤ _ := mul_le_of_le_one_left c0 h2.2

def flPick (P₁ P₂ N₁ N₂ : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then (if P₂ ≤ P₁ then 1 else 0) else if j = 1 then (if N₁ ≤ N₂ then 1 else 0)
    else if 0 ≤ max P₁ P₂ - min N₁ N₂ then 1 else 0

theorem flPick_mem (P₁ P₂ N₁ N₂ : ℝ) (j : Fin 3) : flPick P₁ P₂ N₁ N₂ j ∈ Set.Icc (0:ℝ) 1 := by
  unfold flPick; split_ifs <;> norm_num

theorem flPick_eq (P₁ P₂ N₁ N₂ : ℝ) :
    flBil P₁ P₂ N₁ N₂ (flPick P₁ P₂ N₁ N₂) = max (max P₁ P₂ - min N₁ N₂) 0 := by
  have e0 : flPick P₁ P₂ N₁ N₂ 0 = if P₂ ≤ P₁ then 1 else 0 := rfl
  have e1 : flPick P₁ P₂ N₁ N₂ 1 = if N₁ ≤ N₂ then 1 else 0 := rfl
  have e2 : flPick P₁ P₂ N₁ N₂ 2 = if 0 ≤ max P₁ P₂ - min N₁ N₂ then 1 else 0 := rfl
  have a : (if P₂ ≤ P₁ then (1:ℝ) else 0) * P₁ + (1 - if P₂ ≤ P₁ then (1:ℝ) else 0) * P₂ = max P₁ P₂ := by
    split_ifs with h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right (not_le.1 h).le]; ring
  have b : (if N₁ ≤ N₂ then (1:ℝ) else 0) * N₁ + (1 - if N₁ ≤ N₂ then (1:ℝ) else 0) * N₂ = min N₁ N₂ := by
    split_ifs with h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right (not_le.1 h).le]; ring
  unfold flBil
  rw [e0, e1, e2, a, b]
  split_ifs with h
  · rw [max_eq_left h, one_mul]
  · rw [max_eq_right (not_le.1 h).le, zero_mul]

theorem flBil_abs {P₁ P₂ N₁ N₂ K : ℝ} (hP₁ : |P₁| ≤ K) (hP₂ : |P₂| ≤ K) (hN₁ : |N₁| ≤ K) (hN₂ : |N₂| ≤ K)
    {t : Fin 3 → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) : |flBil P₁ P₂ N₁ N₂ t| ≤ 2 * K := by
  have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
  have K0 : 0 ≤ K := (abs_nonneg _).trans hP₁
  rw [abs_le] at hP₁ hP₂ hN₁ hN₂
  have mix : ∀ {s a b : ℝ}, s ∈ Set.Icc (0:ℝ) 1 → -K ≤ a ∧ a ≤ K → -K ≤ b ∧ b ≤ K →
      -K ≤ s * a + (1 - s) * b ∧ s * a + (1 - s) * b ≤ K := fun {s a b} hs ha hb => by
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left ha.1 hs.1, mul_le_mul_of_nonneg_left hb.1 (sub_nonneg.2 hs.2)]
    · nlinarith [mul_le_mul_of_nonneg_left ha.2 hs.1, mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.2 hs.2)]
  have a := mix h0 hP₁ hP₂
  have b := mix h1 hN₁ hN₂
  unfold flBil
  rw [abs_mul, abs_of_nonneg h2.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) h2.2).trans (abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩)

theorem flBil_lip {P₁ P₂ N₁ N₂ K : ℝ} (hP₁ : |P₁| ≤ K) (hP₂ : |P₂| ≤ K) (hN₁ : |N₁| ≤ K) (hN₂ : |N₂| ≤ K)
    {t t' : Fin 3 → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) (ht' : ∀ j, t' j ∈ Set.Icc (0:ℝ) 1) :
    flBil P₁ P₂ N₁ N₂ t' - 2 * K * ∑ j, |t j - t' j| ≤ flBil P₁ P₂ N₁ N₂ t := by
  have h2 := ht 2
  have K0 : 0 ≤ K := (abs_nonneg _).trans hP₁

  have br : |t' 0 * P₁ + (1 - t' 0) * P₂ - (t' 1 * N₁ + (1 - t' 1) * N₂)| ≤ 2 * K := by
    have := flBil_abs hP₁ hP₂ hN₁ hN₂ (t := Function.update t' 2 1) fun j => by
      by_cases h : j = 2
      · subst h; simp
      · rw [Function.update_of_ne h]; exact ht' j
    simpa [flBil, Function.update] using this
  have dP : |P₁ - P₂| ≤ 2 * K := (abs_sub _ _).trans (by linarith)
  have dN : |N₁ - N₂| ≤ 2 * K := (abs_sub _ _).trans (by linarith)
  have e : flBil P₁ P₂ N₁ N₂ t' - flBil P₁ P₂ N₁ N₂ t =
      -((t 2 - t' 2) * (t' 0 * P₁ + (1 - t' 0) * P₂ - (t' 1 * N₁ + (1 - t' 1) * N₂)))
        + t 2 * (-((t 0 - t' 0) * (P₁ - P₂)) + (t 1 - t' 1) * (N₁ - N₂)) := by
    unfold flBil; ring
  have m1 := neg_abs_le ((t 2 - t' 2) * (t' 0 * P₁ + (1 - t' 0) * P₂ - (t' 1 * N₁ + (1 - t' 1) * N₂)))
  have m2 := neg_abs_le ((t 0 - t' 0) * (P₁ - P₂))
  have m3 := le_abs_self ((t 1 - t' 1) * (N₁ - N₂))
  rw [abs_mul] at m1 m2 m3
  have n1 := mul_le_mul_of_nonneg_left br (abs_nonneg (t 2 - t' 2))
  have n2 := mul_le_mul_of_nonneg_left dP (abs_nonneg (t 0 - t' 0))
  have n3 := mul_le_mul_of_nonneg_left dN (abs_nonneg (t 1 - t' 1))
  have q0 := mul_nonneg (abs_nonneg (t 0 - t' 0)) (by linarith : 0 ≤ 2 * K)
  have q1 := mul_nonneg (abs_nonneg (t 1 - t' 1)) (by linarith : 0 ≤ 2 * K)
  have last : t 2 * (-((t 0 - t' 0) * (P₁ - P₂)) + (t 1 - t' 1) * (N₁ - N₂))
      ≤ |t 0 - t' 0| * (2 * K) + |t 1 - t' 1| * (2 * K) :=
    (mul_le_mul_of_nonneg_left (by linarith) h2.1).trans (mul_le_of_le_one_left (by linarith) h2.2)
  rw [Fin.sum_univ_three]
  linarith

def flSc (l u : ℝ) (c : Fin 2) (t : Fin 3 → ℝ) (a o : Fin 2) : ℝ :=
  flBil ((if a = 1 - c ∧ o = 1 then 1 else 0) / u) (1 - (if a = 1 - c ∧ o = 0 then 1 else 0) / l)
    ((if a = c ∧ o = 1 then 1 else 0) / (1 - u)) (1 - (if a = c ∧ o = 0 then 1 else 0) / (1 - l)) t

def flK (l u : ℝ) : ℝ := 1 / l + 1 / (1 - u) + 1

theorem fl_unit_abs {l u x : ℝ} (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |x / u| ≤ flK l u ∧ |1 - x / l| ≤ flK l u ∧ |x / (1 - u)| ≤ flK l u ∧ |1 - x / (1 - l)| ≤ flK l u := by
  have u0 : 0 < u := l0.trans_le lu
  have a1 : 0 < 1 / l := by positivity
  have a2 : 0 < 1 / (1 - u) := one_div_pos.2 (by linarith)
  have b1 : x / u ≤ 1 / l := div_le_div₀ zero_le_one hx.2 l0 lu
  have b2 : x / l ≤ 1 / l := div_le_div_of_nonneg_right hx.2 l0.le
  have b3 : x / (1 - u) ≤ 1 / (1 - u) := div_le_div_of_nonneg_right hx.2 (by linarith)
  have b4 : x / (1 - l) ≤ 1 / (1 - u) := div_le_div₀ zero_le_one hx.2 (by linarith) (by linarith)
  have c1 : 0 ≤ x / u := div_nonneg hx.1 u0.le
  have c2 : 0 ≤ x / l := div_nonneg hx.1 l0.le
  have c3 : 0 ≤ x / (1 - u) := div_nonneg hx.1 (by linarith)
  have c4 : 0 ≤ x / (1 - l) := div_nonneg hx.1 (by linarith)
  unfold flK
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

theorem flK_pos {l u : ℝ} (l0 : 0 < l) (u1 : u < 1) : 0 < flK l u := by
  have a1 : 0 < 1 / l := by positivity
  have a2 : 0 < 1 / (1 - u) := one_div_pos.2 (by linarith)
  unfold flK; linarith

theorem flSc_abs {l u : ℝ} (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (c : Fin 2) {t : Fin 3 → ℝ}
    (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) (a o : Fin 2) : |flSc l u c t a o| ≤ 2 * flK l u := by
  have i : ∀ (q : Prop) [Decidable q], (if q then (1:ℝ) else 0) ∈ Set.Icc (0:ℝ) 1 := fun q _ => by
    split_ifs <;> norm_num
  exact flBil_abs (fl_unit_abs l0 lu u1 (i _)).1 (fl_unit_abs l0 lu u1 (i _)).2.1 (fl_unit_abs l0 lu u1 (i _)).2.2.1
    (fl_unit_abs l0 lu u1 (i _)).2.2.2 ht

def flVal (l u A v v' : ℝ) (t : Fin 3 → ℝ) : ℝ :=
  flBil (A * v / u) (1 - A * (1 - v) / l) ((1 - A) * v' / (1 - u)) (1 - (1 - A) * (1 - v') / (1 - l)) t

theorem flSc_mean (l u A v v' : ℝ) (c : Fin 2) (t : Fin 3 → ℝ) :
    ∑ a, ∑ o, flRow (1 - c) A a * flRow 1 (if a = 1 - c then v else v') o * flSc l u c t a o = flVal l u A v v' t := by
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl <;>
    simp only [Fin.sum_univ_two, flRow, flSc, flVal, flBil] <;> simp <;> ring

theorem flVal_le {l u A v v' : ℝ} {t : Fin 3 → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) : flVal l u A v v' t ≤ flB l u A v v' :=
  flBil_le ht

theorem flVal_lip {l u A v v' : ℝ} (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (hA : A ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hv' : v' ∈ Set.Icc (0:ℝ) 1) {t t' : Fin 3 → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1)
    (ht' : ∀ j, t' j ∈ Set.Icc (0:ℝ) 1) :
    flVal l u A v v' t' - 2 * flK l u * ∑ j, |t j - t' j| ≤ flVal l u A v v' t := by
  have pr : ∀ {a b : ℝ}, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 → a * b ∈ Set.Icc (0:ℝ) 1 := fun ha hb =>
    ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans (one_mul 1).le⟩
  have co : ∀ {a : ℝ}, a ∈ Set.Icc (0:ℝ) 1 → 1 - a ∈ Set.Icc (0:ℝ) 1 := fun ha => ⟨by linarith [ha.2], by linarith [ha.1]⟩
  exact flBil_lip (fl_unit_abs l0 lu u1 (pr hA hv)).1 (fl_unit_abs l0 lu u1 (pr hA (co hv))).2.1
    (fl_unit_abs l0 lu u1 (pr (co hA) hv')).2.2.1 (fl_unit_abs l0 lu u1 (pr (co hA) (co hv'))).2.2.2 ht ht'

end Full
