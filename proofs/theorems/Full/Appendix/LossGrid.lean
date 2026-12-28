import Full.Appendix.Defs
import Full.Grid

open scoped BigOperators

noncomputable section
namespace Full
namespace Grid
variable {k : ℕ} (g : Grid k)

include g in
theorem lo_pos : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · have h0 := g.zero
    have h1 := g.one
    have e : Fin.last 0 = (0 : Fin 1) := rfl
    rw [e, h0] at h1; norm_num at h1
  · exact h

theorem lo_fin (d : ℝ) : {r | ∃ i, r = g.t i ∧ d ≤ r}.Finite :=
  (Set.finite_range g.t).subset fun _ hr => let ⟨i, h, _⟩ := hr; ⟨i, h.symm⟩

theorem lo_up_mem {d : ℝ} (hd : d ≤ 1) : ∃ i, g.up d = g.t i ∧ d ≤ g.t i := by
  have ne : {r | ∃ i, r = g.t i ∧ d ≤ r}.Nonempty := ⟨g.t (Fin.last k), Fin.last k, rfl, by rw [g.one]; exact hd⟩
  obtain ⟨i, h1, h2⟩ := ne.csInf_mem (g.lo_fin d)
  exact ⟨i, h1, by rw [← h1]; exact h2⟩

theorem lo_up_le {d : ℝ} {i : Fin (k+1)} (h : d ≤ g.t i) : g.up d ≤ g.t i :=
  csInf_le (g.lo_fin d).bddBelow ⟨i, rfl, h⟩

theorem lo_le_up {d : ℝ} (hd : d ≤ 1) : d ≤ g.up d := by
  obtain ⟨i, h1, h2⟩ := g.lo_up_mem hd
  rw [h1]; exact h2

theorem lo_t0 (i : Fin (k+1)) : 0 ≤ g.t i := by
  rw [← g.zero]; exact g.mono.monotone (Fin.zero_le i)

theorem lo_up0 {d : ℝ} (hd : d ≤ 1) : 0 ≤ g.up d := by
  obtain ⟨i, h1, _⟩ := g.lo_up_mem hd
  rw [h1]; exact g.lo_t0 i

theorem lo_up_zero : g.up 0 = 0 :=
  le_antisymm ((g.lo_up_le (i := 0) (by rw [g.zero])).trans_eq g.zero) (g.lo_up0 zero_le_one)

theorem lo_gap_le (i : Fin k) : g.t i.succ - g.t i.castSucc ≤ g.gap :=
  le_ciSup (f := fun i : Fin k => g.t i.succ - g.t i.castSucc) (Set.finite_range _).bddAbove i

theorem lo_gap0 : 0 ≤ g.gap :=
  (sub_nonneg.2 (g.mono.monotone (Fin.castSucc_le_succ ⟨0, g.lo_pos⟩))).trans (g.lo_gap_le ⟨0, g.lo_pos⟩)

theorem lo_up_gap {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) : g.up d - d ≤ g.gap := by
  obtain ⟨i, e, h⟩ := g.lo_up_mem h1
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [e, g.zero]; linarith [g.lo_gap0]
  · have h2 : g.t j.castSucc < d := by
      by_contra hc
      push Not at hc
      have h3 := g.lo_up_le hc
      rw [e] at h3
      exact absurd (g.mono (Fin.castSucc_lt_succ (i := j))) (not_lt.2 h3)
    rw [e]; linarith [g.lo_gap_le j]

theorem lo_tele {G D : ℝ} (hG1 : G ≤ 1) (hD1 : D ≤ 1) :
    ∑ i : Fin k, (if G ≤ g.t i.castSucc ∧ g.t i.castSucc < D then 1 / g.t i.castSucc - 1 / g.t i.succ else 0)
      = 1 / g.up G - 1 / max (g.up D) (g.up G) := by
  obtain ⟨a, ea, ha⟩ := g.lo_up_mem hG1
  obtain ⟨e, ee, he⟩ := g.lo_up_mem hD1
  have cG : ∀ i, G ≤ g.t i ↔ a ≤ i := fun i =>
    ⟨fun h => g.mono.le_iff_le.1 (ea ▸ g.lo_up_le h), fun h => ha.trans (g.mono.monotone h)⟩
  have cD : ∀ i, g.t i < D ↔ i < e := fun i => by
    rw [← not_le, ← not_le]
    exact not_congr ⟨fun h => g.mono.le_iff_le.1 (ee ▸ g.lo_up_le h), fun h => he.trans (g.mono.monotone h)⟩
  let v : ℕ → ℝ := fun n => if h : n < k + 1 then 1 / g.t ⟨n, h⟩ else 0
  have v1 : ∀ i : Fin (k+1), v i = 1 / g.t i := fun i => by simp only [v, i.2, dite_true]
  have s1 : ∑ i : Fin k, (if G ≤ g.t i.castSucc ∧ g.t i.castSucc < D then 1 / g.t i.castSucc - 1 / g.t i.succ else 0)
      = ∑ i : Fin k, (fun n : ℕ => if (a:ℕ) ≤ n ∧ n < (e:ℕ) then v n - v (n+1) else 0) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have c : (G ≤ g.t i.castSucc ∧ g.t i.castSucc < D) ↔ ((a:ℕ) ≤ (i:ℕ) ∧ (i:ℕ) < (e:ℕ)) := by
      rw [cG, cD]; exact Iff.rfl
    simp only [c]
    have e1 : v (i:ℕ) = 1 / g.t i.castSucc := v1 i.castSucc
    have e2 : v ((i:ℕ)+1) = 1 / g.t i.succ := v1 i.succ
    rw [e1, e2]
  have ef : (Finset.range k).filter (fun n : ℕ => (a:ℕ) ≤ n ∧ n < (e:ℕ)) = Finset.Ico (a:ℕ) (e:ℕ) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have := e.2
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  rw [s1, Fin.sum_univ_eq_sum_range (fun n : ℕ => if (a:ℕ) ≤ n ∧ n < (e:ℕ) then v n - v (n+1) else 0) k, ← Finset.sum_filter, ef, ea, ee]
  rcases le_total a e with h | h
  · have h' : (a:ℕ) ≤ (e:ℕ) := h
    rw [tele v h', v1, v1, max_eq_left (g.mono.monotone h)]
  · have h' : (e:ℕ) ≤ (a:ℕ) := h
    rw [Finset.Ico_eq_empty_of_le h', Finset.sum_empty, max_eq_right (g.mono.monotone h), sub_self]

theorem lo_charge_sum {f G D : ℝ} (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (hD1 : D ≤ 1) :
    (∑ i : Fin k, g.charge i f G (decide (g.t i.castSucc < D))) / k
      = f * (G / g.up G) - f * (G / max (g.up D) (g.up G)) := by
  have k0 : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.2 g.lo_pos.ne'
  rcases hG0.eq_or_lt with rfl | hG
  · unfold charge; simp
  have e : ∀ i : Fin k, g.charge i f G (decide (g.t i.castSucc < D))
      = k * f * G * (if G ≤ g.t i.castSucc ∧ g.t i.castSucc < D then 1 / g.t i.castSucc - 1 / g.t i.succ else 0) := fun i => by
    unfold charge
    by_cases h1 : g.t i.castSucc < D <;> by_cases h2 : G ≤ g.t i.castSucc <;> simp [h1, h2, hG]
  simp_rw [e]
  rw [← Finset.mul_sum, g.lo_tele hG1 hD1]
  field_simp

theorem lo_charge0 (i : Fin k) {f G : ℝ} (hf : 0 ≤ f) (χ : Bool) : 0 ≤ g.charge i f G χ := by
  unfold charge
  split_ifs with h
  · refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hf) h.2.1.le) (sub_nonneg.2 ?_)
    exact one_div_le_one_div_of_le (h.2.1.trans_le h.2.2) (g.mono.monotone (Fin.castSucc_le_succ i))
  · exact le_rfl

theorem lo_charge_le (i : Fin k) {f G : ℝ} (hf : 0 ≤ f) (χ : Bool) : g.charge i f G χ ≤ g.charge i f G true := by
  cases χ
  · refine le_trans (le_of_eq ?_) (g.lo_charge0 i hf true)
    unfold charge; simp
  · exact le_rfl

theorem lo_weight {G D : ℝ} (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    0 ≤ min D G - D * G / max (g.up D) (g.up G) ∧ min D G - D * G / max (g.up D) (g.up G) ≤ g.gap := by
  have g0 := g.lo_gap0
  have u1 := g.lo_le_up hD1
  have u2 := g.lo_le_up hG1
  have v1 := g.lo_up_gap hD0 hD1
  have v2 := g.lo_up_gap hG0 hG1
  set u := max (g.up D) (g.up G) with hu
  have w1 : g.up D ≤ u := le_max_left _ _
  have w2 : g.up G ≤ u := le_max_right _ _
  have w3 : u - max D G ≤ g.gap := by
    rcases max_cases (g.up D) (g.up G) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hu, h]
    · linarith [le_max_left D G]
    · linarith [le_max_right D G]
  have w4 : max D G ≤ u := max_le (u1.trans w1) (u2.trans w2)
  have s0 : 0 ≤ min D G := le_min hD0 hG0
  have s1 : min D G ≤ max D G := min_le_max
  rcases (s0.trans (s1.trans w4)).eq_or_lt with h | h
  · rw [← h, div_zero, sub_zero]
    have : min D G = 0 := le_antisymm (by linarith) s0
    rw [this]; exact ⟨le_rfl, g0⟩
  · have e : D * G = min D G * max D G := (min_mul_max D G).symm
    have e2 : min D G - D * G / u = min D G * (u - max D G) / u := by rw [e]; field_simp
    rw [e2]
    refine ⟨div_nonneg (mul_nonneg s0 (by linarith)) h.le, ?_⟩
    rw [div_le_iff₀ h]
    nlinarith [mul_le_mul (s1.trans w4) w3 (by linarith) h.le]

theorem lo_weight_charge {G D : ℝ} (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    D * (G / g.up G - G / max (g.up D) (g.up G)) ≤ max (D - G) 0 + g.gap := by
  obtain ⟨h1, h2⟩ := g.lo_weight hG0 hG1 hD0 hD1
  have h3 : G / g.up G ≤ 1 := div_le_one_of_le₀ (g.lo_le_up hG1) (g.lo_up0 hG1)
  have h4 : D * (G / g.up G) ≤ D := mul_le_of_le_one_right hD0 h3
  have e : D * (G / g.up G - G / max (g.up D) (g.up G)) = D * (G / g.up G) - D * G / max (g.up D) (g.up G) := by ring
  have h5 : D - min D G = max (D - G) 0 := by
    rcases le_total D G with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
  rw [e]; linarith

end Grid
end Full
