import Full.Appendix.FiniteLowerSum

open scoped BigOperators

noncomputable section
namespace Full

section
variable {W : Type} [Fintype W] {u : W → ℝ} {D : ℕ} {l : Fin D → W → ℝ} {b : Fin D → ℝ}

theorem tl_blockProb {M k n : ℕ} (a : Arrange (M / D) D k) (y : Fin n → Fin M × W × Fin M) :
    blockProb u l b a y = ∏ i, (u (y i).2.1 / M * tl_opt l (typeAt a (y i).1) (y i).2.1) *
      (1 / M * tl_opt (fun t (_ : Unit) => b t) (typeAt a (y i).2.2) ()) := by
  unfold blockProb
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  · cases typeAt a (y i).1 <;> rfl
  · cases typeAt a (y i).2.2 <;> rfl

theorem tl_pair_sum {M k n : ℕ} (hM : 1 ≤ M) (hD : 1 ≤ D) (hu : u ∈ Simplex W)
    (hl : ∀ w, 0 < u w → (∑ t, l t w) / D = 1) (hb : (∑ t, b t) / D = 1) (a a' : Arrange (M / D) D k) :
    ∑ y : Fin n → Fin M × W × Fin M, blockProb u l b a y * blockProb u l b a' y / flatProb u y
      = (1 + (D:ℝ) / M * tl_common (fun t t' => tl_form u l (some t) (some t')) a a') ^ n *
        (1 + (D:ℝ) / M * tl_common (fun t t' => tl_form (fun _ : Unit => 1) (fun t _ => b t) (some t) (some t')) a a') ^ n := by
  classical
  have M0 : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hu' : (fun _ : Unit => (1:ℝ)) ∈ Simplex Unit := ⟨fun _ => zero_le_one, by simp⟩
  let bb : Fin D → Unit → ℝ := fun t _ => b t
  let h : Fin M × W × Fin M → ℝ := fun r =>
    (u r.2.1 / M * (tl_opt l (typeAt a r.1) r.2.1 * tl_opt l (typeAt a' r.1) r.2.1)) *
      (1 / M * (tl_opt bb (typeAt a r.2.2) () * tl_opt bb (typeAt a' r.2.2) ()))
  have e1 : ∀ y : Fin n → Fin M × W × Fin M, blockProb u l b a y * blockProb u l b a' y / flatProb u y = ∏ i, h (y i) := by
    intro y
    rw [tl_blockProb, tl_blockProb, flatProb, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [h]
    by_cases hw : u (y i).2.1 = 0
    · simp [hw]
    · field_simp
      change _ * tl_opt bb _ _ * _ * tl_opt bb _ _ = _
      ring
  simp_rw [e1]
  rw [sum_pi_prod (S := fun _ : Fin n => Fin M × W × Fin M) fun _ => h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
  congr 1
  have e2 : ∑ r, h r = (∑ x : Fin M, tl_form u l (typeAt a x) (typeAt a' x) / M) *
      ∑ x : Fin M, tl_form (fun _ : Unit => 1) bb (typeAt a x) (typeAt a' x) / M := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [h, tl_form, Finset.univ_unique, Finset.sum_singleton]
    rw [← Finset.sum_mul, Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun w _ => by ring
    · change _ = 1 * _ / _; ring
  rw [e2, ← Finset.sum_div, ← Finset.sum_div]
  rw [tl_sum_pair hM hD a a' (tl_form u l) (tl_form_none hu) (tl_form_left hD hu hl) (tl_form_right hD hu hl),
    tl_sum_pair hM hD a a' (tl_form (fun _ : Unit => 1) bb) (tl_form_none hu') (tl_form_left hD hu' fun _ _ => hb)
      (tl_form_right hD hu' fun _ _ => hb)]
  rw [mul_div_cancel_left₀ _ M0, mul_div_cancel_left₀ _ M0]

end

theorem lemma5 : Lemma5 := by
  classical
  intro W _ u hu D hD l b l0 b0 hl hb
  have hu' : (fun _ : Unit => (1:ℝ)) ∈ Simplex Unit := ⟨fun _ => zero_le_one, by simp⟩
  obtain ⟨K, hK, key⟩ := tl_core hD
    (G := fun t t' => tl_form u l (some t) (some t'))
    (G' := fun t t' => tl_form (fun _ : Unit => 1) (fun t _ => b t) (some t) (some t'))
    (fun t t' => tl_form_nonneg hu.1 l0 _ _) (fun t t' => tl_form_nonneg hu'.1 (fun t _ => b0 t) _ _)
    (tl_form_both hD hu hl) (tl_form_both hD hu' fun _ _ => hb)
  refine ⟨K, hK, fun M n k hM hk => ⟨fun y hy => ?_, ?_⟩⟩
  · have M0 : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.1 hy
    have hw : u (y i).2.1 = 0 := by
      rcases mul_eq_zero.1 hi with h | h
      · exact (div_eq_zero_iff.1 h).resolve_right M0
      · exact absurd h (by positivity)
    unfold mixProb
    rw [Finset.sum_eq_zero, zero_div]
    intro a _
    rw [tl_blockProb]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hw])
  · set N : ℝ := (Fintype.card (Arrange (M / D) D k) : ℝ) with hN
    have ne : Nonempty (Arrange (M / D) D k) := by
      obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (M / D)))) (n := k) (by simpa using hk)
      exact ⟨⟨⟨s, hs⟩, fun _ => 1⟩⟩
    have N0 : 0 < N := by
      have : 0 < Fintype.card (Arrange (M / D) D k) := Fintype.card_pos
      rw [hN]; exact_mod_cast this
    have e : ∑ y : Fin n → Fin M × W × Fin M, mixProb (D := D) (k := k) u l b y ^ 2 / flatProb u y
        = (∑ a : Arrange (M / D) D k, ∑ a' : Arrange (M / D) D k,
            ∑ y : Fin n → Fin M × W × Fin M, blockProb u l b a y * blockProb u l b a' y / flatProb u y) / N ^ 2 := by
      have : ∀ y : Fin n → Fin M × W × Fin M, mixProb (D := D) (k := k) u l b y ^ 2 / flatProb u y
          = (∑ a : Arrange (M / D) D k, ∑ a' : Arrange (M / D) D k, blockProb u l b a y * blockProb u l b a' y / flatProb u y) / N ^ 2 := by
        intro y
        unfold mixProb
        rw [div_pow, sq (∑ a : Arrange (M / D) D k, blockProb u l b a y), Finset.sum_mul_sum]
        simp_rw [← Finset.sum_div]
        rw [div_right_comm]
      simp_rw [this]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [e]
    simp_rw [tl_pair_sum hM hD hu hl hb]
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact key M n k hM hk

end Full
