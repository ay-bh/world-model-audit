import Full.Appendix.Defs
import Full.Decision
import Full.Attain

noncomputable section
namespace Full

def flX (u w a : ℝ) : ℝ := min w (a / u)

def flY (l u w a : ℝ) : ℝ := (a - u * flX u w a) / l

theorem fl_split {l u A v w : ℝ} (l0 : 0 < l) (lu : l ≤ u) (w0 : 0 ≤ w) (w1 : w ≤ 1) (hA : w * u + (1 - w) * l = A)
    (A0 : 0 ≤ A) (v0 : 0 ≤ v) (v1 : v ≤ 1) :
    0 ≤ flX u w (A * v) ∧ flX u w (A * v) ≤ w ∧ 0 ≤ flY l u w (A * v) ∧ flY l u w (A * v) ≤ 1 - w ∧
      u * flX u w (A * v) + l * flY l u w (A * v) = A * v ∧
      flX u w (A * v) + flY l u w (A * v) = max (A * v / u) (1 - A * (1 - v) / l) ∧
      (0 < flY l u w (A * v) → flX u w (A * v) = w) := by
  have u0 : 0 < u := l0.trans_le lu
  have av : 0 ≤ A * v := mul_nonneg A0 v0
  have e1 : 1 - A * (1 - v) / l = (A * v - w * (u - l)) / l := by
    rw [← hA]; field_simp; ring
  rcases le_total w (A * v / u) with h | h
  · have ex : flX u w (A * v) = w := min_eq_left h
    have h' : u * w ≤ A * v := by rw [le_div_iff₀ u0] at h; linarith
    have ey : flY l u w (A * v) = (A * v - u * w) / l := by unfold flY; rw [ex]
    rw [ex, ey]
    refine ⟨w0, le_rfl, div_nonneg (by linarith) l0.le, ?_, by field_simp; ring, ?_, fun _ => rfl⟩
    · rw [div_le_iff₀ l0]; nlinarith
    · rw [e1, max_eq_right]
      · field_simp; ring
      · rw [div_le_div_iff₀ u0 l0]
        nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 lu)]
  · have ex : flX u w (A * v) = A * v / u := min_eq_right h
    have h' : A * v ≤ u * w := by rw [div_le_iff₀ u0] at h; linarith
    have ey : flY l u w (A * v) = 0 := by unfold flY; rw [ex]; field_simp; ring
    rw [ex, ey]
    refine ⟨div_nonneg av u0.le, h, le_rfl, ?_, by field_simp; ring, ?_, fun h => absurd h (lt_irrefl _)⟩
    · linarith
    · rw [e1, add_zero, max_eq_left]
      rw [div_le_div_iff₀ l0 u0]
      nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 lu)]

theorem fl_min (c d : ℝ) : min c d = 1 - max (1 - d) (1 - c) := by
  rcases le_total c d with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem fl_pos {xH xL yH yL w : ℝ} (h1 : xH ≤ w) (h2 : 0 ≤ xL) (h3 : 0 ≤ yH) (h4 : yL ≤ 1 - w)
    (h5 : 0 < xL → xH = w) (h6 : 0 < yH → yL = 1 - w) :
    max (xH + yH - w) 0 + max (xL + yL - (1 - w)) 0 = max (xH + xL + (yH + yL) - 1) 0 := by
  rcases le_or_gt (xH + yH - w) 0 with a | a <;> rcases le_or_gt (xL + yL - (1 - w)) 0 with b | b
  · rw [max_eq_right a, max_eq_right b, max_eq_right (by linarith)]; ring
  · have := h5 (by linarith)
    rw [max_eq_right a, max_eq_left b.le, max_eq_left (by linarith)]; linarith
  · have := h6 (by linarith)
    rw [max_eq_left a.le, max_eq_right b, max_eq_left (by linarith)]; linarith
  · rw [max_eq_left a.le, max_eq_left b.le, max_eq_left (by linarith)]; ring

def flW (l u A : ℝ) : ℝ := (A - l) / (u - l)

theorem flW_spec {l u A : ℝ} (hA : A ∈ Set.Icc l u) :
    0 ≤ flW l u A ∧ flW l u A ≤ 1 ∧ flW l u A * u + (1 - flW l u A) * l = A := by
  obtain ⟨h1, h2⟩ := hA
  unfold flW
  rcases (h1.trans h2).eq_or_lt with rfl | h
  · have : A = l := le_antisymm h2 h1
    subst this; simp
  · have h0 : 0 < u - l := by linarith
    refine ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith), ?_⟩
    field_simp; ring

def flB (l u A v v' : ℝ) : ℝ :=
  max (max (A * v / u) (1 - A * (1 - v) / l) - min ((1 - A) * v' / (1 - u)) (1 - (1 - A) * (1 - v') / (1 - l))) 0

def flS (l u A v : ℝ) (j : Fin 2) : ℝ :=
  if j = 1 then flX u (flW l u A) (A * v) / flW l u A else flY l u (flW l u A) (A * v) / (1 - flW l u A)

def flF (l u A v' : ℝ) (j : Fin 2) : ℝ :=
  if j = 1 then flY (1 - u) (1 - l) (1 - flW l u A) ((1 - A) * (1 - v')) / flW l u A
  else flX (1 - l) (1 - flW l u A) ((1 - A) * (1 - v')) / (1 - flW l u A)

def flQ (l u : ℝ) (j : Fin 2) : ℝ := if j = 1 then u else l

def flP (l u A : ℝ) (j : Fin 2) : ℝ := if j = 1 then flW l u A else 1 - flW l u A

theorem fl_div {x w : ℝ} (x0 : 0 ≤ x) (h : x ≤ w) : 0 ≤ x / w ∧ x / w ≤ 1 ∧ w * (x / w) = x := by
  have w0 := x0.trans h
  refine ⟨div_nonneg x0 w0, div_le_one_of_le₀ h w0, ?_⟩
  rcases w0.eq_or_lt with rfl | hw
  · rw [zero_mul]; linarith
  · field_simp

theorem fl_group {l u A v v' : ℝ} (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (hA : A ∈ Set.Icc l u)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hv' : v' ∈ Set.Icc (0:ℝ) 1) :
    (∀ j, flS l u A v j ∈ Set.Icc (0:ℝ) 1) ∧ (∀ j, flF l u A v' j ∈ Set.Icc (0:ℝ) 1) ∧
      ∑ j, flP l u A j * (flQ l u j * flS l u A v j) = A * v ∧
      ∑ j, flP l u A j * ((1 - flQ l u j) * flF l u A v' j) = (1 - A) * (1 - v') ∧
      ∑ j, flP l u A j * max (flS l u A v j - (1 - flF l u A v' j)) 0 = flB l u A v v' := by
  obtain ⟨w0, w1, hw⟩ := flW_spec hA
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := fl_split l0 lu w0 w1 hw (l0.le.trans hA.1) hv.1 hv.2
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fl_split (l := 1 - u) (u := 1 - l) (A := 1 - A) (v := 1 - v') (w := 1 - flW l u A)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [hA.2]) (by linarith [hv'.2]) (by linarith [hv'.1])
  rw [sub_sub_cancel] at b4 b6
  set w := flW l u A with ew
  set xH := flX u w (A * v)
  set xL := flY l u w (A * v)
  set yL := flX (1 - l) (1 - w) ((1 - A) * (1 - v'))
  set yH := flY (1 - u) (1 - l) (1 - w) ((1 - A) * (1 - v'))
  have c1 := fl_div a1 a2
  have c2 := fl_div a3 a4
  have c3 := fl_div b3 b4
  have c4 := fl_div b1 b2
  have s1 : flS l u A v 1 = xH / w := rfl
  have s0 : flS l u A v 0 = xL / (1 - w) := rfl
  have f1 : flF l u A v' 1 = yH / w := rfl
  have f0 : flF l u A v' 0 = yL / (1 - w) := rfl
  have q1 : flQ l u 1 = u := rfl
  have q0 : flQ l u 0 = l := rfl
  have p1 : flP l u A 1 = w := rfl
  have p0 : flP l u A 0 = 1 - w := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two, s0, s1]; exact ⟨⟨c2.1, c2.2.1⟩, ⟨c1.1, c1.2.1⟩⟩
  · rw [Fin.forall_fin_two, f0, f1]; exact ⟨⟨c4.1, c4.2.1⟩, ⟨c3.1, c3.2.1⟩⟩
  · rw [Fin.sum_univ_two, p0, p1, q0, q1, s0, s1]
    linear_combination l * c2.2.2 + u * c1.2.2 + a5
  · rw [Fin.sum_univ_two, p0, p1, q0, q1, f0, f1]
    linear_combination (1 - l) * c4.2.2 + (1 - u) * c3.2.2 + b5
  · rw [Fin.sum_univ_two, p0, p1, s0, s1, f0, f1, mul_max_of_nonneg _ _ w0, mul_max_of_nonneg _ _ (by linarith : 0 ≤ 1 - w)]
    have e1 : w * (xH / w - (1 - yH / w)) = xH + yH - w := by linear_combination c1.2.2 + c3.2.2
    have e2 : (1 - w) * (xL / (1 - w) - (1 - yL / (1 - w))) = xL + yL - (1 - w) := by linear_combination c2.2.2 + c4.2.2
    rw [e1, e2, mul_zero, mul_zero, add_comm, fl_pos a2 a3 b3 b2 a7 b7, a6, add_comm yH yL, b6]
    unfold flB
    congr 1
    rw [fl_min]
    rw [sub_sub_cancel]; ring

theorem flB_le {l u A v v' : ℝ} (l0 : 0 < l) (u1 : u < 1) (hA : A ∈ Set.Icc l u)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hv' : v' ∈ Set.Icc (0:ℝ) 1) : flB l u A v v' ≤ max (v - v') 0 := by
  have u0 : 0 < u := l0.trans_le (hA.1.trans hA.2)
  have h1 : A * v / u ≤ v := by rw [div_le_iff₀ u0]; nlinarith [hv.1, hA.2]
  have h2 : 1 - A * (1 - v) / l ≤ v := by
    have : 1 - v ≤ A * (1 - v) / l := by rw [le_div_iff₀ l0]; nlinarith [hv.2, hA.1]
    linarith
  have h3 : v' ≤ (1 - A) * v' / (1 - u) := by rw [le_div_iff₀ (by linarith)]; nlinarith [hv'.1, hA.2]
  have h4 : v' ≤ 1 - (1 - A) * (1 - v') / (1 - l) := by
    have : (1 - A) * (1 - v') / (1 - l) ≤ 1 - v' := by
      rw [div_le_iff₀ (by linarith [hA.1, hA.2])]; nlinarith [hv'.2, hA.1]
    linarith
  exact max_le_max (sub_le_sub (max_le h1 h2) (le_min h3 h4)) le_rfl

end Full
