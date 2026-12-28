import Full.Appendix.FiniteLowerCore

open scoped BigOperators

noncomputable section
namespace Full

theorem tl_sum_blocks {M D : ℕ} (F : ℕ → ℝ) :
    ∑ x : Fin M, F x = ∑ j : Fin (M / D), ∑ i : Fin D, F (i + D * j) + ∑ i : Fin (M % D), F (M / D * D + i) := by
  have hM : M / D * D + M % D = M := Nat.div_add_mod' M D
  have e1 : ∑ x : Fin M, F x = ∑ x : Fin (M / D * D + M % D), F x := by
    rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
    rw [hM]
  rw [e1, Fin.sum_univ_add]
  congr 1
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rfl

def tl_lab {B D k : ℕ} (a : Arrange B D k) (j : Fin B) (i : Fin D) : Option (Fin D) :=
  if j ∈ a.1.1 then some (a.2 j i) else none

theorem tl_typeAt_in {B D k : ℕ} (a : Arrange B D k) (j : Fin B) (i : Fin D) : typeAt a (i + D * j) = tl_lab a j i := by
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) i.2
  have h1 : ((i:ℕ) + D * j) / D = j := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt i.2, zero_add]
  have h2 : ((i:ℕ) + D * j) % D = i := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  unfold typeAt tl_lab
  have h : ((i:ℕ) + D * j) / D < B ∧ ((i:ℕ) + D * j) % D < D := ⟨by rw [h1]; exact j.2, by rw [h2]; exact i.2⟩
  rw [dite_eq_left h]
  have e1 : (⟨((i:ℕ) + D * j) / D, h.1⟩ : Fin B) = j := Fin.ext h1
  have e2 : (⟨((i:ℕ) + D * j) % D, h.2⟩ : Fin D) = i := Fin.ext h2
  rw [e1, e2]

theorem tl_typeAt_out {M D k : ℕ} (a : Arrange (M / D) D k) (i : Fin (M % D)) : typeAt a (M / D * D + i) = none := by
  unfold typeAt
  rw [dite_eq_right]
  rintro ⟨h1, h2⟩
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) h2
  rw [Nat.div_lt_iff_lt_mul hD] at h1
  omega

theorem tl_sum_pair {M D k : ℕ} (hM : 1 ≤ M) (hD : 1 ≤ D) (a a' : Arrange (M / D) D k) (g : Option (Fin D) → Option (Fin D) → ℝ)
    (h0 : g none none = 1) (h1 : ∑ t, g (some t) none = D) (h2 : ∑ t, g none (some t) = D) :
    ∑ x : Fin M, g (typeAt a x) (typeAt a' x) = M * (1 + (D:ℝ) / M * tl_common (fun t t' => g (some t) (some t')) a a') := by
  classical
  have M0 : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have D0 : (D:ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  rw [tl_sum_blocks (D := D) fun x => g (typeAt a x) (typeAt a' x)]
  simp_rw [tl_typeAt_in, tl_typeAt_out, h0]
  have each : ∀ j : Fin (M / D), ∑ i, g (tl_lab a j i) (tl_lab a' j i)
      = D + (if j ∈ a.1.1 ∩ a'.1.1 then D * tl_exc (fun t t' => g (some t) (some t')) (a.2 j) (a'.2 j) else 0) := by
    intro j
    by_cases c1 : j ∈ a.1.1 <;> by_cases c2 : j ∈ a'.1.1
    · simp only [tl_lab, c1, c2, ite_true, Finset.mem_inter, and_self, tl_exc]
      field_simp; ring
    · simp only [tl_lab, c1, c2, ite_true, ite_false, Finset.mem_inter, and_false, add_zero]
      rw [Equiv.sum_comp (a.2 j) fun t => g (some t) none]; exact h1
    · simp only [tl_lab, c1, c2, ite_true, ite_false, Finset.mem_inter, false_and, add_zero]
      rw [Equiv.sum_comp (a'.2 j) fun t => g none (some t)]; exact h2
    · simp [tl_lab, c1, c2, h0]
  simp_rw [each]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hM' : ((M / D : ℕ) : ℝ) * D + (M % D : ℕ) = M := by exact_mod_cast Nat.div_add_mod' M D
  change _ + _ * tl_common _ a a' + _ = _
  field_simp
  linarith

theorem tl_sum_one {M D k : ℕ} (a : Arrange (M / D) D k) (g : Option (Fin D) → ℝ) :
    ∑ x : Fin M, g (typeAt a x) = ((M:ℝ) - k * D) * g none + k * ∑ t, g (some t) := by
  classical
  rw [tl_sum_blocks (D := D) fun x => g (typeAt a x)]
  simp_rw [tl_typeAt_in, tl_typeAt_out]
  have each : ∀ j : Fin (M / D), ∑ i, g (tl_lab a j i)
      = D * g none + (if j ∈ a.1.1 then (∑ t, g (some t)) - D * g none else 0) := by
    intro j
    by_cases c1 : j ∈ a.1.1
    · simp only [tl_lab, c1, ite_true]
      rw [Equiv.sum_comp (a.2 j) fun t => g (some t)]; ring
    · simp [tl_lab, c1]
  simp_rw [each]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const, a.1.2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM' : ((M / D : ℕ) : ℝ) * D + (M % D : ℕ) = M := by exact_mod_cast Nat.div_add_mod' M D
  rw [← hM']; ring

section form
variable {W : Type} [Fintype W] {D : ℕ}

def tl_opt (l : Fin D → W → ℝ) (o : Option (Fin D)) (w : W) : ℝ := o.elim 1 fun t => l t w

def tl_form (u : W → ℝ) (l : Fin D → W → ℝ) (o o' : Option (Fin D)) : ℝ := ∑ w, u w * (tl_opt l o w * tl_opt l o' w)

theorem tl_opt_nonneg {l : Fin D → W → ℝ} (l0 : ∀ t w, 0 ≤ l t w) : ∀ o w, 0 ≤ tl_opt l o w
  | none, _ => zero_le_one
  | some t, w => l0 t w

theorem tl_form_nonneg {u : W → ℝ} {l : Fin D → W → ℝ} (u0 : ∀ w, 0 ≤ u w) (l0 : ∀ t w, 0 ≤ l t w) (o o' : Option (Fin D)) :
    0 ≤ tl_form u l o o' :=
  Finset.sum_nonneg fun w _ => mul_nonneg (u0 w) (mul_nonneg (tl_opt_nonneg l0 o w) (tl_opt_nonneg l0 o' w))

variable {u : W → ℝ} {l : Fin D → W → ℝ}

theorem tl_form_none (hu : u ∈ Simplex W) : tl_form u l none none = 1 := by
  simp only [tl_form, tl_opt, Option.elim, mul_one]; exact hu.2

theorem tl_form_avg (hD : 1 ≤ D) (hu : u ∈ Simplex W) (h : ∀ w, 0 < u w → (∑ t, l t w) / D = 1) (c : W → ℝ) :
    ∑ t, ∑ w, u w * (l t w * c w) = D * ∑ w, u w * c w := by
  have D0 : (D:ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases (hu.1 w).eq_or_lt with h0 | h0
  · simp [← h0]
  · have h1 := h w h0
    rw [div_eq_one_iff_eq D0] at h1
    rw [← Finset.mul_sum, ← Finset.sum_mul, h1]; ring

theorem tl_form_left (hD : 1 ≤ D) (hu : u ∈ Simplex W) (h : ∀ w, 0 < u w → (∑ t, l t w) / D = 1) :
    ∑ t, tl_form u l (some t) none = D := by
  have := tl_form_avg hD hu h fun _ => 1
  simp only [mul_one, hu.2] at this
  simpa [tl_form, tl_opt] using this

theorem tl_form_right (hD : 1 ≤ D) (hu : u ∈ Simplex W) (h : ∀ w, 0 < u w → (∑ t, l t w) / D = 1) :
    ∑ t, tl_form u l none (some t) = D := by
  rw [← tl_form_left hD hu h]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => by rw [mul_comm (tl_opt l none w)]

theorem tl_form_both (hD : 1 ≤ D) (hu : u ∈ Simplex W) (h : ∀ w, 0 < u w → (∑ t, l t w) / D = 1) :
    ∑ t, ∑ t', tl_form u l (some t) (some t') = (D:ℝ) ^ 2 := by
  have e : ∀ t', ∑ t, tl_form u l (some t) (some t') = D * tl_form u l none (some t') := fun t' => by
    have := tl_form_avg hD hu h (l t')
    simpa [tl_form, tl_opt] using this
  rw [Finset.sum_comm]
  simp_rw [e]
  rw [← Finset.mul_sum, tl_form_right hD hu h]; ring

end form

end Full
