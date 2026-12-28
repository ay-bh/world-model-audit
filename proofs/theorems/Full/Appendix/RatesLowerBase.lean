import Full.Appendix.RatesLowerLift

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def rl_l {J : Type*} [DecidableEq J] (i i' j : J) : ℝ := (if j = i then 1 else 0) - if j = i' then 1 else 0

theorem rl_l_sum {J : Type*} [Fintype J] [DecidableEq J] (i i' : J) : ∑ j, rl_l i i' j = 0 := by
  simp [rl_l, Finset.sum_sub_distrib]

theorem rl_l_val {J : Type*} [DecidableEq J] {i i' : J} (h : i ≠ i') : rl_l i i' i = 1 ∧ rl_l i i' i' = -1 ∧
    ∀ j, j ≠ i → j ≠ i' → rl_l i i' j = 0 := by
  refine ⟨?_, ?_, fun j h1 h2 => ?_⟩
  · simp [rl_l, h]
  · simp [rl_l, h.symm]
  · simp [rl_l, h1, h2]

theorem rl_l_mul {J : Type*} [Fintype J] [DecidableEq J] (i i' : J) (F : J → ℝ) : ∑ j, rl_l i i' j * F j = F i - F i' := by
  simp [rl_l, sub_mul, Finset.sum_sub_distrib]

theorem rl_move {J : Type*} [Fintype J] [DecidableEq J] {a : J → ℝ} (ha : a ∈ Simplex J) {i i' : J} (h : i ≠ i') {r : ℝ}
    (h1 : |r| ≤ a i) (h2 : |r| ≤ a i') : (fun j => a j + r * rl_l i i' j) ∈ Simplex J := by
  obtain ⟨v1, v2, v3⟩ := rl_l_val h
  refine ⟨fun j => ?_, ?_⟩
  · change 0 ≤ a j + r * rl_l i i' j
    by_cases e1 : j = i
    · subst e1; rw [v1]; linarith [(abs_le.1 h1).1]
    · by_cases e2 : j = i'
      · subst e2; rw [v2]; linarith [(abs_le.1 h2).2]
      · rw [v3 j e1 e2]; simpa using ha.1 j
  · change ∑ j, (a j + r * rl_l i i' j) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, rl_l_sum, ha.2]; ring

variable {k : ℕ} {f : Fin (k+1) → Tree}

def rl_act {q p π : Tab (.node true k f)} {g : Path (.node true k f) → ℝ} (hq : Rows false _ q) (hp : Rows false _ p)
    (hπ : Rows true _ π) (hπ' : ∀ w, 0 < fac true _ π w) {i i' : Fin (k+1)} (hi : i ≠ i')
    (h : modelMean (f i') (q.2 i') (π.2 i') (fun w => g ⟨i', w⟩) < modelMean (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩) :
    rl_Tilt 0 (.node true k f) q p π g := by
  have s : π.1 ∈ Simplex _ := hπ.1
  have pp := (rl_pos_node hπ hπ').1 rfl
  refine
    { P := fun _ => p
      D := fun r => (show Tab (.node true k f) from (fun j => π.1 j + r * rl_l i i' j, π.2))
      A := fun _ => 1
      U := fun w => rl_l i i' w.1 * fac true (f w.1) (π.2 w.1) w.2
      E := 0
      ρ := 1
      J := ∑ j, rl_l i i' j ^ 2 / π.1 j
      τ := min (π.1 i) (π.1 i')
      τ0 := lt_min (pp i) (pp i')
      ρ0 := zero_le_one
      ρ1 := le_rfl
      J0 := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (pp j).le
      P0 := rfl
      rP := fun _ _ => hp
      rD := fun r hr => ⟨rl_move s hi (hr.trans (min_le_left _ _)) (hr.trans (min_le_right _ _)), hπ.2⟩
      fP := fun u w => by ring
      fD := ?_
      AU := fun w => one_mul _
      gain := ?_
      S := ?_ }
  · rintro r ⟨j, w⟩
    rw [fac_node, fac_node]
    change (π.1 j + r * rl_l i i' j) * fac true (f j) (π.2 j) w = π.1 j * fac true (f j) (π.2 j) w + r * (rl_l i i' j * _)
    ring
  · have e : ∑ w, fac false (.node true k f) q w * (rl_l i i' w.1 * fac true (f w.1) (π.2 w.1) w.2) * g w
        = ∑ j, rl_l i i' j * modelMean (f j) (q.2 j) (π.2 j) fun w => g ⟨j, w⟩ := by
      rw [sum_path]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold modelMean
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [fac_node]
      change 1 * fac false (f j) (q.2 j) w * (rl_l i i' j * fac true (f j) (π.2 j) w) * _ = _
      unfold mass; ring
    refine lt_of_lt_of_eq ?_ e.symm
    rw [rl_l_mul]; linarith
  · intro m u r u' r'
    rw [rl_S_act]
    have o : ∀ j, rl_S m (f j) (q.2 j) (p.2 j) (π.2 j) (p.2 j) (π.2 j) (p.2 j) (π.2 j) = 1 := fun j =>
      rl_S_self (hq.2 j) (hp.2 j) (hπ.2 j)
    have e := rl_row (a := π.1) (l := rl_l i i') (fun j => (pp j).ne') s.2 (rl_l_sum i i') r r'
    change (∑ j, (π.1 j + r * rl_l i i' j) * (π.1 j + r' * rl_l i i' j) / π.1 j *
      rl_S m (f j) (q.2 j) (p.2 j) (π.2 j) (p.2 j) (π.2 j) (p.2 j) (π.2 j)) *
      (∑ j, (π.1 j + r * rl_l i i' j) * (π.1 j + r' * rl_l i i' j) / π.1 j) ^ m = _
    simp_rw [o, mul_one]
    rw [e]; ring

def rl_obs {q p π : Tab (.node false k f)} {g : Path (.node false k f) → ℝ} (hq : Rows false _ q) (hp : Rows false _ p)
    (hπ : Rows true _ π) (hq' : ∀ w, 0 < fac false _ q w) (hp' : ∀ w, 0 < fac false _ p w)
    {i i' : Fin (k+1)} (hi : i ≠ i')
    (X : rl_Tilt 0 (f i) (q.2 i) (p.2 i) (π.2 i) fun w => g ⟨i, w⟩) : rl_Tilt 1 (.node false k f) q p π g := by
  have s : p.1 ∈ Simplex _ := hp.1
  have pp := (rl_pos_node hp hp').1 rfl
  have p1 : ∀ j, p.1 j ≤ 1 := fun j => by rw [← s.2]; exact Finset.single_le_sum (fun j _ => s.1 j) (Finset.mem_univ j)
  let Dj : (j : Fin (k+1)) → ℝ → Tab (f j) := Function.update (fun j _ => π.2 j) i X.D
  let Uj : (j : Fin (k+1)) → Path (f j) → ℝ := Function.update (fun j _ => 0) i X.U
  have Di : Dj i = X.D := Function.update_self ..
  have Ui : Uj i = X.U := Function.update_self ..
  have Dn : ∀ j, j ≠ i → Dj j = fun _ => π.2 j := fun j h => Function.update_of_ne h _ _
  have Un : ∀ j, j ≠ i → Uj j = fun _ => 0 := fun j h => Function.update_of_ne h _ _
  obtain ⟨v1, v2, v3⟩ := rl_l_val hi

  have Xi : ∀ (m : ℕ) (r r' : ℝ), rl_S m (f i) (q.2 i) (p.2 i) (π.2 i) (p.2 i) (X.D r) (p.2 i) (X.D r')
      = 1 + X.ρ * ((1 + r * r' * X.J) ^ (m+1) - 1) := fun m r r' => by
    have h := X.S m 0 r 0 r'
    rw [X.P0] at h
    rw [h]; ring
  refine
    { P := fun u => (show Tab (.node false k f) from (fun j => p.1 j + u * p.1 i * rl_l i i' j, p.2))
      D := fun r => (show Tab (.node false k f) from (π.1, fun j => Dj j r))
      A := fun w => p.1 i * rl_l i i' w.1 / p.1 w.1
      U := fun w => Uj w.1 w.2
      E := ∑ j, (p.1 i * rl_l i i' j) ^ 2 / p.1 j
      ρ := p.1 i * X.ρ
      J := X.J
      τ := min X.τ (p.1 i')
      τ0 := lt_min X.τ0 (pp i')
      ρ0 := mul_nonneg (pp i).le X.ρ0
      ρ1 := mul_le_one_real (p1 i) X.ρ0 X.ρ1
      J0 := X.J0
      P0 := ?_
      rP := fun u hu => ⟨rl_move s hi ?_ ?_, hp.2⟩
      rD := fun r hr => ⟨hπ.1, fun j => ?_⟩
      fP := ?_
      fD := ?_
      AU := ?_
      gain := ?_
      S := ?_ }
  · refine Prod.ext (funext fun j => ?_) rfl
    change p.1 j + 0 * p.1 i * rl_l i i' j = p.1 j
    ring
  · rw [abs_mul, abs_of_pos (pp i)]
    exact mul_le_of_le_one_left (pp i).le ((hu.trans (min_le_right _ _)).trans (p1 i'))
  · rw [abs_mul, abs_of_pos (pp i)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (p1 i)).trans (hu.trans (min_le_right _ _))
  · change Rows true (f j) (Dj j r)
    by_cases h : j = i
    · subst h; rw [Di]; exact X.rD r (hr.trans (min_le_left _ _))
    · rw [Dn j h]; exact hπ.2 j
  · rintro u ⟨j, w⟩
    rw [fac_node, fac_node]
    change (p.1 j + u * p.1 i * rl_l i i' j) * fac false (f j) (p.2 j) w
      = p.1 j * fac false (f j) (p.2 j) w * (1 + 1 * u * (p.1 i * rl_l i i' j / p.1 j))
    have := (pp j).ne'
    field_simp
  · rintro r ⟨j, w⟩
    rw [fac_node, fac_node]
    change 1 * fac true (f j) (Dj j r) w = 1 * fac true (f j) (π.2 j) w + r * Uj j w
    by_cases h : j = i
    · subst h; rw [Di, Ui, X.fD]; ring
    · rw [Dn j h, Un j h]; ring
  · rintro ⟨j, w⟩
    change p.1 i * rl_l i i' j / p.1 j * Uj j w = Uj j w
    by_cases h : j = i
    · subst h; rw [v1, mul_one, div_self (pp j).ne', one_mul]
    · rw [Un j h]; simp
  · have e : ∑ w, fac false (.node false k f) q w * Uj w.1 w.2 * g w
        = q.1 i * ∑ w, fac false (f i) (q.2 i) w * X.U w * g ⟨i, w⟩ := by
      rw [sum_path, Finset.sum_eq_single i]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [fac_node]
        change q.1 i * _ * Uj i w * _ = _
        rw [Ui]; ring
      · intro j _ h
        refine Finset.sum_eq_zero fun w _ => ?_
        change _ * Uj j w * _ = _
        rw [Un j h]; simp
      · intro h; exact absurd (Finset.mem_univ i) h
    exact lt_of_lt_of_eq (mul_pos ((rl_pos_node hq hq').1 rfl i) X.gain) e.symm
  · intro m u r u' r'
    rw [rl_S_obs]
    change ∑ j, (p.1 j + u * p.1 i * rl_l i i' j) * (p.1 j + u' * p.1 i * rl_l i i' j) / p.1 j *
      rl_S m (f j) (q.2 j) (p.2 j) (π.2 j) (p.2 j) (Dj j r) (p.2 j) (Dj j r') = _
    have e : ∀ j, (p.1 j + u * p.1 i * rl_l i i' j) * (p.1 j + u' * p.1 i * rl_l i i' j) / p.1 j *
        rl_S m (f j) (q.2 j) (p.2 j) (π.2 j) (p.2 j) (Dj j r) (p.2 j) (Dj j r')
        = (p.1 j + u * (p.1 i * rl_l i i' j)) * (p.1 j + u' * (p.1 i * rl_l i i' j)) / p.1 j +
          if j = i then p.1 i * X.ρ * (1 + u) * (1 + u') * ((1 + r * r' * X.J) ^ (m+1) - 1) else 0 := fun j => by
      by_cases h : j = i
      · subst h
        rw [Di, Xi, ite_eq_left rfl, v1]
        have := (pp j).ne'
        field_simp
      · rw [Dn j h, rl_S_self (hq.2 j) (hp.2 j) (hπ.2 j), ite_eq_right h]; ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, rl_row (a := p.1) (l := fun j => p.1 i * rl_l i i' j) (fun j => (pp j).ne') s.2
      (by rw [← Finset.mul_sum, rl_l_sum, mul_zero]) u u']
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

theorem rl_tilt_gen : ∀ (T : Tree) (q p π : Tab T) (g : Path T → ℝ), Rows false T q → Rows false T p → Rows true T π →
    (∀ w, 0 < fac false T q w) → (∀ w, 0 < fac true T π w) → Relevant true T q π g → Nonempty (rl_Tilt 0 T q p π g)
  | .leaf, _, _, _, _, _, _, _, _, _, h => (h : False).elim
  | .node true k f, q, p, π, g, hq, hp, hπ, hq', hπ', h => by
    have h' : (true = true ∧ ∃ i j, modelMean (f i) (q.2 i) (π.2 i) (fun w => g ⟨i, w⟩) ≠
      modelMean (f j) (q.2 j) (π.2 j) fun w => g ⟨j, w⟩) ∨
      ∃ i, Relevant true (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩ := h
    rcases h' with ⟨_, i, j, hij⟩ | ⟨i, hi⟩
    · have ne : i ≠ j := by rintro rfl; exact hij rfl
      rcases lt_or_gt_of_ne hij with h1 | h1
      · exact ⟨rl_act hq hp hπ hπ' ne.symm h1⟩
      · exact ⟨rl_act hq hp hπ hπ' ne h1⟩
    · obtain ⟨X⟩ := rl_tilt_gen (f i) (q.2 i) (p.2 i) (π.2 i) _ (hq.2 i) (hp.2 i) (hπ.2 i) ((rl_pos_node hq hq').2 i)
        ((rl_pos_node hπ hπ').2 i) hi
      exact ⟨rl_lift hq hp hπ hq' hπ' i X⟩
  | .node false k f, q, p, π, g, hq, hp, hπ, hq', hπ', h => by
    have h' : ∃ i, Relevant true (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩ := h
    obtain ⟨i, hi⟩ := h'
    obtain ⟨X⟩ := rl_tilt_gen (f i) (q.2 i) (p.2 i) (π.2 i) _ (hq.2 i) (hp.2 i) (hπ.2 i) ((rl_pos_node hq hq').2 i)
        ((rl_pos_node hπ hπ').2 i) hi
    exact ⟨rl_lift hq hp hπ hq' hπ' i X⟩

theorem rl_tilt_rec : ∀ (T : Tree) (q p π : Tab T) (g : Path T → ℝ), Rows false T q → Rows false T p → Rows true T π →
    (∀ w, 0 < fac false T q w) → (∀ w, 0 < fac false T p w) → (∀ w, 0 < fac true T π w) → Relevant false T q π g →
    Nonempty (rl_Tilt 1 T q p π g)
  | .leaf, _, _, _, _, _, _, _, _, _, _, h => (h : False).elim
  | .node true k f, q, p, π, g, hq, hp, hπ, hq', hp', hπ', h => by
    have h' : (false = true ∧ ∃ i j, modelMean (f i) (q.2 i) (π.2 i) (fun w => g ⟨i, w⟩) ≠
      modelMean (f j) (q.2 j) (π.2 j) fun w => g ⟨j, w⟩) ∨
      ∃ i, Relevant false (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩ := h
    rcases h' with ⟨h0, _⟩ | ⟨i, hi⟩
    · exact absurd h0 Bool.false_ne_true
    · obtain ⟨X⟩ := rl_tilt_rec (f i) (q.2 i) (p.2 i) (π.2 i) _ (hq.2 i) (hp.2 i) (hπ.2 i) ((rl_pos_node hq hq').2 i)
        ((rl_pos_node hp hp').2 i) ((rl_pos_node hπ hπ').2 i) hi
      exact ⟨rl_lift hq hp hπ hq' hπ' i X⟩
  | .node false 0 f, q, p, π, g, hq, hp, hπ, hq', hp', hπ', h => by
    have h' : ∃ i, Relevant false (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩ := h
    obtain ⟨i, hi⟩ := h'
    obtain ⟨X⟩ := rl_tilt_rec (f i) (q.2 i) (p.2 i) (π.2 i) _ (hq.2 i) (hp.2 i) (hπ.2 i) ((rl_pos_node hq hq').2 i)
        ((rl_pos_node hp hp').2 i) ((rl_pos_node hπ hπ').2 i) hi
    exact ⟨rl_lift hq hp hπ hq' hπ' i X⟩
  | .node false (k+1) f, q, p, π, g, hq, hp, hπ, hq', hp', hπ', h => by
    have h' : ∃ i, Relevant true (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩ := h
    obtain ⟨i, hi⟩ := h'
    obtain ⟨X⟩ := rl_tilt_gen (f i) (q.2 i) (p.2 i) (π.2 i) _ (hq.2 i) (hp.2 i) (hπ.2 i) ((rl_pos_node hq hq').2 i)
        ((rl_pos_node hπ hπ').2 i) hi
    obtain ⟨i', hi'⟩ := exists_ne i
    exact ⟨rl_obs hq hp hπ hq' hp' hi'.symm X⟩

end Full
