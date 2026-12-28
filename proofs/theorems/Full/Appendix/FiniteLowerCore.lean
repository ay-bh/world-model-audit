import Full.Appendix.Defs
import Full.Strat
import Full.Appendix.FiniteLowerCount

open scoped BigOperators

noncomputable section
namespace Full

def tl_exc {D : ℕ} (G : Fin D → Fin D → ℝ) (σ σ' : Equiv.Perm (Fin D)) : ℝ := (∑ i, G (σ i) (σ' i)) / D - 1

theorem tl_exc_mean {D : ℕ} (hD : 1 ≤ D) {G : Fin D → Fin D → ℝ} (hG : ∑ t, ∑ t', G t t' = (D:ℝ) ^ 2) :
    ∑ a : Equiv.Perm (Fin D) × Equiv.Perm (Fin D), tl_exc G a.1 a.2 = 0 := by
  have D0 : (D:ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  set P : ℝ := (Fintype.card (Equiv.Perm (Fin D)) : ℝ) with hP
  have h1 : ∀ i : Fin D, (D:ℝ) ^ 2 * ∑ σ : Equiv.Perm (Fin D), ∑ σ' : Equiv.Perm (Fin D), G (σ i) (σ' i) = P ^ 2 * (D:ℝ) ^ 2 := by
    intro i
    have a1 : (D:ℝ) * ∑ σ : Equiv.Perm (Fin D), ∑ σ' : Equiv.Perm (Fin D), G (σ i) (σ' i)
        = P * ∑ σ : Equiv.Perm (Fin D), ∑ t', G (σ i) t' := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => tl_perm_sum (fun t' => G (σ i) t') i
    have a2 := tl_perm_sum (fun t => ∑ t', G t t') i
    rw [hG] at a2
    calc _ = (D:ℝ) * ((D:ℝ) * ∑ σ : Equiv.Perm (Fin D), ∑ σ' : Equiv.Perm (Fin D), G (σ i) (σ' i)) := by ring
      _ = P * ((D:ℝ) * ∑ σ : Equiv.Perm (Fin D), ∑ t', G (σ i) t') := by rw [a1]; ring
      _ = _ := by rw [a2]; ring
  have h2 : ∀ i : Fin D, ∑ σ : Equiv.Perm (Fin D), ∑ σ' : Equiv.Perm (Fin D), G (σ i) (σ' i) = P ^ 2 := fun i => by
    have := h1 i
    rw [mul_comm (P ^ 2)] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 D0) this
  rw [Fintype.sum_prod_type]
  simp only [tl_exc]
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  have h3 : ∑ σ : Equiv.Perm (Fin D), ∑ σ' : Equiv.Perm (Fin D), ∑ i, G (σ i) (σ' i) = D * P ^ 2 := by
    calc _ = ∑ σ : Equiv.Perm (Fin D), ∑ i, ∑ σ' : Equiv.Perm (Fin D), G (σ i) (σ' i) :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      _ = ∑ i, ∑ σ : Equiv.Perm (Fin D), ∑ σ' : Equiv.Perm (Fin D), G (σ i) (σ' i) := Finset.sum_comm
      _ = _ := by simp_rw [h2]; simp
  rw [h3]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hP]
  field_simp; ring

theorem tl_block_prod {B : ℕ} {A : Type} [Fintype A] (J : Finset (Fin B)) (h : A × A → ℝ) :
    ∑ f : Fin B → A, ∑ f' : Fin B → A, ∏ j ∈ J, h (f j, f' j)
      = (∑ a, h a) ^ J.card * ((Fintype.card A : ℝ) ^ 2) ^ (B - J.card) := by
  classical
  have e1 : ∑ f : Fin B → A, ∑ f' : Fin B → A, ∏ j ∈ J, h (f j, f' j)
      = ∑ g : Fin B → A × A, ∏ j, (if j ∈ J then h (g j) else 1) := by
    rw [← Fintype.sum_prod_type' (f := fun (f f' : Fin B → A) => ∏ j ∈ J, h (f j, f' j))]
    refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin B) (fun _ => A) fun _ => A) _ _ fun g => ?_).symm
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr (by simp) fun j _ => rfl
  rw [e1, sum_pi_prod (S := fun _ : Fin B => A × A) fun j a => if j ∈ J then h a else 1]
  have e2 : ∀ j : Fin B, ∑ a : A × A, (if j ∈ J then h a else 1) = if j ∈ J then ∑ a, h a else (Fintype.card A : ℝ) ^ 2 := by
    intro j; by_cases hj : j ∈ J
    · simp [hj]
    · simp [hj, sq]
  simp_rw [e2]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · simp
  · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; simp

def tl_common {B D k : ℕ} (G : Fin D → Fin D → ℝ) (a a' : Arrange B D k) : ℝ :=
  ∑ j ∈ a.1.1 ∩ a'.1.1, tl_exc G (a.2 j) (a'.2 j)

theorem tl_common_ge {M D k : ℕ} (hM : 1 ≤ M) {G : Fin D → Fin D → ℝ} (G0 : ∀ t t', 0 ≤ G t t') (a a' : Arrange (M / D) D k) :
    0 ≤ 1 + (D:ℝ) / M * tl_common G a a' := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have h1 : -((a.1.1 ∩ a'.1.1).card : ℝ) ≤ tl_common G a a' := by
    have : ∑ _j ∈ a.1.1 ∩ a'.1.1, (-1:ℝ) ≤ tl_common G a a' := Finset.sum_le_sum fun j _ => by
      unfold tl_exc
      have : 0 ≤ (∑ i, G ((a.2 j) i) ((a'.2 j) i)) / D := div_nonneg (Finset.sum_nonneg fun i _ => G0 _ _) (Nat.cast_nonneg _)
      linarith
    simpa using this
  have h2 : ((a.1.1 ∩ a'.1.1).card : ℝ) * D ≤ M := by
    have h3 : (a.1.1 ∩ a'.1.1).card ≤ M / D := (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast (Nat.mul_le_mul_right D h3).trans (Nat.div_mul_le_self M D)
  have h4 : (D:ℝ) / M * -((a.1.1 ∩ a'.1.1).card : ℝ) ≤ (D:ℝ) / M * tl_common G a a' :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : (D:ℝ) / M * ((a.1.1 ∩ a'.1.1).card : ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one M0]; linarith
  linarith

theorem tl_core {D : ℕ} (hD : 1 ≤ D) {G G' : Fin D → Fin D → ℝ} (G0 : ∀ t t', 0 ≤ G t t') (G0' : ∀ t t', 0 ≤ G' t t')
    (hG : ∑ t, ∑ t', G t t' = (D:ℝ) ^ 2) (hG' : ∑ t, ∑ t', G' t t' = (D:ℝ) ^ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ M n k : ℕ, 1 ≤ M → k ≤ M / D →
      ∑ a : Arrange (M / D) D k, ∑ a' : Arrange (M / D) D k,
          (1 + (D:ℝ) / M * tl_common G a a') ^ n * (1 + (D:ℝ) / M * tl_common G' a a') ^ n
        ≤ (Fintype.card (Arrange (M / D) D k) : ℝ) ^ 2 *
          Real.exp ((k:ℝ) ^ 2 / ((M / D : ℕ) : ℝ) * (Real.exp (K * (n:ℝ) ^ 2 * (D:ℝ) ^ 2 / (M:ℝ) ^ 2) - 1)) := by
  classical
  let Q := Equiv.Perm (Fin D)
  let Y : Q × Q → ℝ := fun a => tl_exc G a.1 a.2 + tl_exc G' a.1 a.2
  obtain ⟨c, hc, bc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ a, |Y a| ≤ c := by
    refine ⟨1 + ∑ a, |Y a|, by positivity, fun a => ?_⟩
    have := Finset.single_le_sum (fun b _ => abs_nonneg (Y b)) (Finset.mem_univ a)
    linarith
  have Y0 : ∑ a, Y a = 0 := by
    simp only [Y]; rw [Finset.sum_add_distrib, tl_exc_mean hD hG, tl_exc_mean hD hG', add_zero]
  refine ⟨c ^ 2 / 2, by positivity, fun M n k hM hk => ?_⟩
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  set B := M / D with hB
  set t : ℝ := n * ((D:ℝ) / M) with ht
  set P : ℝ := (Fintype.card Q : ℝ) with hP
  have P0 : 0 < P := by
    have : 0 < Fintype.card Q := Fintype.card_pos
    rw [hP]; exact_mod_cast this
  set r : ℝ := Real.exp (c ^ 2 * t ^ 2 / 2) - 1 with hr
  have r0 : 0 ≤ r := by have := Real.one_le_exp (x := c ^ 2 * t ^ 2 / 2) (by positivity); linarith
  have er : Real.exp (c ^ 2 / 2 * (n:ℝ) ^ 2 * (D:ℝ) ^ 2 / (M:ℝ) ^ 2) - 1 = r := by
    rw [hr, ht]; congr 2; field_simp
  rw [er]
  have mgf : ∑ a, Real.exp (t * Y a) ≤ P ^ 2 * (1 + r) := by
    have := tl_hoeff hc bc Y0 t
    have e : (Fintype.card (Q × Q) : ℝ) = P ^ 2 := by rw [Fintype.card_prod]; push_cast; ring
    rw [e] at this
    rw [hr]; linarith
  have mgf0 : 0 ≤ ∑ a, Real.exp (t * Y a) := Finset.sum_nonneg fun a _ => (Real.exp_pos _).le
  have each : ∀ a a' : Arrange B D k, (1 + (D:ℝ) / M * tl_common G a a') ^ n * (1 + (D:ℝ) / M * tl_common G' a a') ^ n
      ≤ ∏ j ∈ a.1.1 ∩ a'.1.1, Real.exp (t * Y (a.2 j, a'.2 j)) := by
    intro a a'
    have g1 := tl_common_ge hM G0 a a'
    have g2 := tl_common_ge hM G0' a a'
    have b1 : ∀ x : ℝ, 0 ≤ 1 + x → (1 + x) ^ n ≤ Real.exp (n * x) := fun x hx => by
      rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x]) n
    refine (mul_le_mul (b1 _ g1) (b1 _ g2) (pow_nonneg g2 _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_sum]
    congr 1
    simp only [Y, tl_common]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ht]; ring
  calc _ ≤ ∑ a : Arrange B D k, ∑ a' : Arrange B D k, ∏ j ∈ a.1.1 ∩ a'.1.1, Real.exp (t * Y (a.2 j, a'.2 j)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => each a a'
    _ = ∑ s : {s : Finset (Fin B) // s.card = k}, ∑ s' : {s : Finset (Fin B) // s.card = k},
          ∑ f : Fin B → Q, ∑ f' : Fin B → Q, ∏ j ∈ s.1 ∩ s'.1, Real.exp (t * Y (f j, f' j)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ s : {s : Finset (Fin B) // s.card = k}, ∑ s' : {s : Finset (Fin B) // s.card = k},
          (P ^ 2) ^ B * (1 + r) ^ (s.1 ∩ s'.1).card := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => ?_
        rw [tl_block_prod (s.1 ∩ s'.1) fun a => Real.exp (t * Y a)]
        have hJ : (s.1 ∩ s'.1).card ≤ B := (Finset.card_le_univ _).trans (by simp)
        calc _ ≤ (P ^ 2 * (1 + r)) ^ (s.1 ∩ s'.1).card * (P ^ 2) ^ (B - (s.1 ∩ s'.1).card) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ mgf0 mgf _) (by positivity)
          _ = _ := by
              rw [mul_pow]
              have : (P ^ 2) ^ B = (P ^ 2) ^ (s.1 ∩ s'.1).card * (P ^ 2) ^ (B - (s.1 ∩ s'.1).card) := by
                rw [← pow_add]; congr 1; omega
              rw [this]; ring
    _ ≤ ∑ _s : {s : Finset (Fin B) // s.card = k}, (P ^ 2) ^ B * ((Fintype.card {s : Finset (Fin B) // s.card = k}) *
          Real.exp ((k:ℝ) ^ 2 / B * r)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (tl_subset_moment hk s.1 s.2 r0) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        push_cast; ring

end Full
