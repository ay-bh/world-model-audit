import Full.Appendix.RatesLowerTilt

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

section lift
variable {c : Bool} {k : ℕ} {f : Fin (k+1) → Tree}

theorem rl_S_child {m : ℕ} {q p π : Tab (.node c k f)} (hp : Rows false _ p) (hπ : Rows true _ π)
    (p₁ π₁ p₂ π₂ : (j : Fin (k+1)) → Tab (f j)) (i : Fin (k+1)) (Φ : ℝ)
    (h1 : rl_S m (f i) (q.2 i) (p.2 i) (π.2 i) (p₁ i) (π₁ i) (p₂ i) (π₂ i) = 1 + Φ)
    (h2 : ∀ j, j ≠ i → rl_S m (f j) (q.2 j) (p.2 j) (π.2 j) (p₁ j) (π₁ j) (p₂ j) (π₂ j) = 1) :
    rl_S m (.node c k f) q p π (show Tab (.node c k f) from (p.1, p₁)) (show Tab (.node c k f) from (π.1, π₁))
      (show Tab (.node c k f) from (p.1, p₂)) (show Tab (.node c k f) from (π.1, π₂)) = 1 + (if c then π.1 i else p.1 i) * Φ := by
  have gen : ∀ a : Fin (k+1) → ℝ, ∑ j, a j = 1 →
      ∑ j, a j * a j / a j * rl_S m (f j) (q.2 j) (p.2 j) (π.2 j) (p₁ j) (π₁ j) (p₂ j) (π₂ j) = 1 + a i * Φ := fun a ha => by
    have e : ∀ j, a j * a j / a j * rl_S m (f j) (q.2 j) (p.2 j) (π.2 j) (p₁ j) (π₁ j) (p₂ j) (π₂ j)
        = a j + if j = i then a i * Φ else 0 := fun j => by
      rw [mul_self_div_self]
      by_cases h : j = i
      · subst h; rw [h1, ite_eq_left rfl]; ring
      · rw [h2 j h, ite_eq_right h]; ring
    simp_rw [e, Finset.sum_add_distrib, ha]; simp
  cases c
  · have s : p.1 ∈ Simplex _ := hp.1
    rw [rl_S_obs]; exact gen p.1 s.2
  · have s : π.1 ∈ Simplex _ := hπ.1
    rw [rl_S_act]
    have one : ∑ j, π.1 j * π.1 j / π.1 j = 1 := by simp_rw [mul_self_div_self]; exact s.2
    change (∑ j, π.1 j * π.1 j / π.1 j * _) * (∑ j, π.1 j * π.1 j / π.1 j) ^ m = _
    rw [one, one_pow, mul_one]; exact gen π.1 s.2

def rl_lift {ε : ℝ} {q p π : Tab (.node c k f)} {g : Path (.node c k f) → ℝ} (hq : Rows false _ q) (hp : Rows false _ p)
    (hπ : Rows true _ π) (hq' : ∀ w, 0 < fac false _ q w) (hπ' : ∀ w, 0 < fac true _ π w) (i : Fin (k+1))
    (X : rl_Tilt ε (f i) (q.2 i) (p.2 i) (π.2 i) fun w => g ⟨i, w⟩) : rl_Tilt ε (.node c k f) q p π g := by
  let Pj : (j : Fin (k+1)) → ℝ → Tab (f j) := Function.update (fun j _ => p.2 j) i X.P
  let Dj : (j : Fin (k+1)) → ℝ → Tab (f j) := Function.update (fun j _ => π.2 j) i X.D
  let Aj : (j : Fin (k+1)) → Path (f j) → ℝ := Function.update (fun j _ => 0) i X.A
  let Uj : (j : Fin (k+1)) → Path (f j) → ℝ := Function.update (fun j _ => 0) i X.U
  have Pi : Pj i = X.P := Function.update_self ..
  have Di : Dj i = X.D := Function.update_self ..
  have Ai : Aj i = X.A := Function.update_self ..
  have Ui : Uj i = X.U := Function.update_self ..
  have Pn : ∀ j, j ≠ i → Pj j = fun _ => p.2 j := fun j h => Function.update_of_ne h _ _
  have Dn : ∀ j, j ≠ i → Dj j = fun _ => π.2 j := fun j h => Function.update_of_ne h _ _
  have An : ∀ j, j ≠ i → Aj j = fun _ => 0 := fun j h => Function.update_of_ne h _ _
  have Un : ∀ j, j ≠ i → Uj j = fun _ => 0 := fun j h => Function.update_of_ne h _ _
  have r01 : 0 ≤ (if c then π.1 i else p.1 i) ∧ (if c then π.1 i else p.1 i) ≤ 1 := by
    cases c
    · have s : p.1 ∈ Simplex _ := hp.1
      exact ⟨s.1 i, by rw [← s.2]; exact Finset.single_le_sum (fun j _ => s.1 j) (Finset.mem_univ i)⟩
    · have s : π.1 ∈ Simplex _ := hπ.1
      exact ⟨s.1 i, by rw [← s.2]; exact Finset.single_le_sum (fun j _ => s.1 j) (Finset.mem_univ i)⟩
  refine
    { P := fun u => (show Tab (.node c k f) from (p.1, fun j => Pj j u))
      D := fun r => (show Tab (.node c k f) from (π.1, fun j => Dj j r))
      A := fun w => Aj w.1 w.2
      U := fun w => (if c then π.1 w.1 else 1) * Uj w.1 w.2
      E := (if c then π.1 i else p.1 i) * X.E
      ρ := (if c then π.1 i else p.1 i) * X.ρ
      J := X.J
      τ := X.τ
      τ0 := X.τ0
      ρ0 := mul_nonneg r01.1 X.ρ0
      ρ1 := mul_le_one_real r01.2 X.ρ0 X.ρ1
      J0 := X.J0
      P0 := ?_
      rP := fun u hu => ⟨hp.1, fun j => ?_⟩
      rD := fun r hr => ⟨hπ.1, fun j => ?_⟩
      fP := ?_
      fD := ?_
      AU := ?_
      gain := ?_
      S := ?_ }
  · refine Prod.ext rfl (funext fun j => ?_)
    change Pj j 0 = p.2 j
    by_cases h : j = i
    · subst h; rw [Pi]; exact X.P0
    · rw [Pn j h]
  · change Rows false (f j) (Pj j u)
    by_cases h : j = i
    · subst h; rw [Pi]; exact X.rP u hu
    · rw [Pn j h]; exact hp.2 j
  · change Rows true (f j) (Dj j r)
    by_cases h : j = i
    · subst h; rw [Di]; exact X.rD r hr
    · rw [Dn j h]; exact hπ.2 j
  · rintro u ⟨j, w⟩
    rw [fac_node, fac_node]
    change (if c = false then p.1 j else 1) * fac false (f j) (Pj j u) w = _ * (1 + ε * u * Aj j w)
    by_cases h : j = i
    · subst h; rw [Pi, Ai, X.fP]; ring
    · rw [Pn j h, An j h]; ring
  · rintro r ⟨j, w⟩
    rw [fac_node, fac_node]
    change _ * fac true (f j) (Dj j r) w = _ + r * ((if c then π.1 j else 1) * Uj j w)
    by_cases h : j = i
    · subst h; rw [Di, Ui, X.fD]; cases c <;> simp <;> ring
    · rw [Dn j h, Un j h]; cases c <;> simp
  · rintro ⟨j, w⟩
    change Aj j w * ((if c then π.1 j else 1) * Uj j w) = (if c then π.1 j else 1) * Uj j w
    by_cases h : j = i
    · subst h; rw [Ai, Ui]
      calc _ = (if c then π.1 j else 1) * (X.A w * X.U w) := by ring
        _ = _ := by rw [X.AU]
    · rw [Un j h]; simp
  · have e : ∑ w, fac false (.node c k f) q w * ((if c then π.1 w.1 else 1) * Uj w.1 w.2) * g w
        = (if c then π.1 i else q.1 i) * ∑ w, fac false (f i) (q.2 i) w * X.U w * g ⟨i, w⟩ := by
      rw [sum_path, Finset.sum_eq_single i]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [fac_node]
        change _ * ((if c then π.1 i else 1) * Uj i w) * _ = _
        rw [Ui]; cases c <;> simp <;> ring
      · intro j _ h
        refine Finset.sum_eq_zero fun w _ => ?_
        change _ * ((if c then π.1 j else 1) * Uj j w) * _ = _
        rw [Un j h]; simp
      · intro h; exact absurd (Finset.mem_univ i) h
    refine lt_of_lt_of_eq (mul_pos ?_ X.gain) e.symm
    cases c
    · exact (rl_pos_node hq hq').1 rfl i
    · exact (rl_pos_node hπ hπ').1 rfl i
  · intro m u r u' r'
    have := rl_S_child (m := m) (q := q) hp hπ (fun j => Pj j u) (fun j => Dj j r) (fun j => Pj j u') (fun j => Dj j r') i
      (ε * (u * u' * X.E) + X.ρ * (1 + ε * u) * (1 + ε * u') * ((1 + r * r' * X.J) ^ (m+1) - 1))
      (by rw [Pi, Di, X.S]; ring) (fun j h => by
        rw [Pn j h, Dn j h]
        have hq2 := hq.2 j
        exact rl_S_self hq2 (hp.2 j) (hπ.2 j))
    refine this.trans ?_
    ring

end lift
end Full
