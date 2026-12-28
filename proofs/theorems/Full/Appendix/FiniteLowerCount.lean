import Mathlib

open scoped BigOperators

noncomputable section
namespace Full

theorem tl_choose {B k : ℕ} (hk : k ≤ B) : ∀ a, a ≤ k → (B - a).choose (k - a) * B ^ a ≤ B.choose k * k ^ a
  | 0, _ => by simp
  | a+1, ha => by
    have ih := tl_choose hk a (by omega)
    obtain ⟨B', hB⟩ : ∃ B', B - a = B' + 1 := ⟨B - a - 1, by omega⟩
    obtain ⟨k', hk'⟩ : ∃ k', k - a = k' + 1 := ⟨k - a - 1, by omega⟩
    have e1 : B - (a+1) = B' := by omega
    have e2 : k - (a+1) = k' := by omega
    rw [e1, e2]
    rw [hB, hk'] at ih
    have h1 := Nat.add_one_mul_choose_eq B' k'
    have h2 : B'.choose k' * B ≤ (B'+1).choose (k'+1) * k := by
      have h3 : (k'+1) * B ≤ k * (B'+1) := by
        have e3 : k = k' + 1 + a := by omega
        have e4 : B = B' + 1 + a := by omega
        have e5 : k' ≤ B' := by omega
        subst e3; subst e4; nlinarith
      refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < B' + 1)
      calc (B'+1) * (B'.choose k' * B) = ((B'+1) * B'.choose k') * B := by ring
        _ = (B'+1).choose (k'+1) * ((k'+1) * B) := by rw [h1]; ring
        _ ≤ (B'+1).choose (k'+1) * (k * (B'+1)) := Nat.mul_le_mul_left _ h3
        _ = _ := by ring
    calc B'.choose k' * B ^ (a+1) = (B'.choose k' * B) * B ^ a := by ring
      _ ≤ ((B'+1).choose (k'+1) * k) * B ^ a := Nat.mul_le_mul_right _ h2
      _ = ((B'+1).choose (k'+1) * B ^ a) * k := by ring
      _ ≤ (B.choose k * k ^ a) * k := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem tl_subset_moment {B k : ℕ} (hk : k ≤ B) (s : Finset (Fin B)) (hs : s.card = k) {r : ℝ} (hr : 0 ≤ r) :
    ∑ s' : {s : Finset (Fin B) // s.card = k}, (1 + r) ^ (s ∩ s'.1).card
      ≤ (Fintype.card {s : Finset (Fin B) // s.card = k}) * Real.exp ((k:ℝ) ^ 2 / B * r) := by
  classical
  have e0 : ∑ s' : {s : Finset (Fin B) // s.card = k}, (1 + r) ^ (s ∩ s'.1).card
      = ∑ s' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin B)), (1 + r) ^ (s ∩ s').card := by
    refine (Finset.sum_subtype _ (fun x => ?_) (fun s' : Finset (Fin B) => (1 + r) ^ (s ∩ s').card)).symm
    simp [Finset.mem_powersetCard]
  have e1 : ∀ s' : Finset (Fin B), (1 + r) ^ (s ∩ s').card
      = ∑ A ∈ s.powerset, if A ⊆ s' then r ^ A.card else 0 := by
    intro s'
    rw [← Finset.sum_filter]
    have : s.powerset.filter (· ⊆ s') = (s ∩ s').powerset := by
      ext A; simp [Finset.subset_inter_iff]
    rw [this, add_comm, ← Finset.sum_pow_mul_eq_add_pow]
    simp
  have cB : Fintype.card {s : Finset (Fin B) // s.card = k} = B.choose k := by
    simpa using Fintype.card_finset_len (α := Fin B) k
  rw [e0]
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ A ∈ s.powerset, (∑ s' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin B)), if A ⊆ s' then r ^ A.card else 0)
      ≤ (B.choose k : ℝ) * ((r * (k / B)) ^ A.card * 1 ^ (s.card - A.card)) := by
    intro A hA
    have hAk : A.card ≤ k := hs ▸ Finset.card_le_card (Finset.mem_powerset.1 hA)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Finset.card_filter_powersetCard_subset A Finset.univ k (Finset.subset_univ _) hAk, Finset.card_univ, Fintype.card_fin,
      one_pow, mul_one, mul_pow, div_pow]
    have h := tl_choose hk A.card hAk
    have h' : ((B - A.card).choose (k - A.card) : ℝ) * (B:ℝ) ^ A.card ≤ (B.choose k : ℝ) * (k:ℝ) ^ A.card := by exact_mod_cast h
    rcases Nat.eq_zero_or_pos B with hB | hB
    · have : A.card = 0 := by omega
      simp only [this, Nat.sub_zero, pow_zero, mul_one, div_one]; exact le_rfl
    · have hp : (0:ℝ) < (B:ℝ) ^ A.card := by positivity
      have : ((B - A.card).choose (k - A.card) : ℝ) ≤ (B.choose k : ℝ) * ((k:ℝ) ^ A.card / (B:ℝ) ^ A.card) := by
        rw [mul_div_assoc', le_div_iff₀ hp]; exact h'
      calc _ ≤ ((B.choose k : ℝ) * ((k:ℝ) ^ A.card / (B:ℝ) ^ A.card)) * r ^ A.card :=
            mul_le_mul_of_nonneg_right this (pow_nonneg hr _)
        _ = _ := by ring
  refine (Finset.sum_le_sum e2).trans ?_
  rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow, hs, cB]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have n0 : 0 ≤ r * ((k:ℝ) / B) := by positivity
  calc (r * ((k:ℝ) / B) + 1) ^ k ≤ Real.exp (r * ((k:ℝ) / B)) ^ k :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) k
    _ = Real.exp ((k:ℝ) ^ 2 / B * r) := by rw [← Real.exp_natCast_mul]; congr 1; ring

theorem tl_perm_sum {D : ℕ} (f : Fin D → ℝ) (i : Fin D) :
    (D:ℝ) * ∑ σ : Equiv.Perm (Fin D), f (σ i) = (Fintype.card (Equiv.Perm (Fin D))) * ∑ t, f t := by
  have h : ∀ j : Fin D, ∑ σ : Equiv.Perm (Fin D), f (σ i) = ∑ σ : Equiv.Perm (Fin D), f (σ j) := fun j =>
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun σ => by simp
  calc (D:ℝ) * ∑ σ : Equiv.Perm (Fin D), f (σ i) = ∑ j : Fin D, ∑ σ : Equiv.Perm (Fin D), f (σ i) := by simp
    _ = ∑ j : Fin D, ∑ σ : Equiv.Perm (Fin D), f (σ j) := Finset.sum_congr rfl fun j _ => h j
    _ = ∑ σ : Equiv.Perm (Fin D), ∑ j, f (σ j) := Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin D), ∑ j, f j := Finset.sum_congr rfl fun σ _ => Equiv.sum_comp σ f
    _ = _ := by simp

theorem tl_hoeff {A : Type*} [Fintype A] {Y : A → ℝ} {c : ℝ} (hc : 0 < c) (b : ∀ a, |Y a| ≤ c) (h0 : ∑ a, Y a = 0) (t : ℝ) :
    ∑ a, Real.exp (t * Y a) ≤ Fintype.card A * Real.exp (c ^ 2 * t ^ 2 / 2) := by
  have h : ∀ a, Real.exp (t * Y a) ≤ Real.cosh (t * c) + Y a / c * Real.sinh (t * c) := by
    intro a
    have ha := abs_le.1 (b a)
    have w1 : 0 ≤ (1 + Y a / c) / 2 := by
      have : -1 ≤ Y a / c := by rw [le_div_iff₀ hc]; linarith
      linarith
    have w2 : 0 ≤ (1 - Y a / c) / 2 := by
      have : Y a / c ≤ 1 := by rw [div_le_iff₀ hc]; linarith
      linarith
    have key := convexOn_exp.2 (Set.mem_univ (t * c)) (Set.mem_univ (-(t * c))) w1 w2 (by ring)
    simp only [smul_eq_mul] at key
    have e : (1 + Y a / c) / 2 * (t * c) + (1 - Y a / c) / 2 * -(t * c) = t * Y a := by field_simp; ring
    rw [e] at key
    refine key.trans (le_of_eq ?_)
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  calc ∑ a, Real.exp (t * Y a) ≤ ∑ a, (Real.cosh (t * c) + Y a / c * Real.sinh (t * c)) := Finset.sum_le_sum fun a _ => h a
    _ = Fintype.card A * Real.cosh (t * c) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, h0]; simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ((Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
        congr 1; ring

end Full
