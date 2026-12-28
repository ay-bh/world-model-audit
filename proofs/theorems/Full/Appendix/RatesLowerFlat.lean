import Full.Appendix.Procedures

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem rl_mean_node {c : Bool} {k : ℕ} (f : Fin (k+1) → Tree) (q π : Tab (.node c k f)) (g : Path (.node c k f) → ℝ) :
    modelMean (.node c k f) q π g
      = ∑ i, (if c then π.1 i else q.1 i) * modelMean (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩ := by
  unfold modelMean
  rw [sum_path]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [mass_node, mul_assoc]

theorem rl_flat_gen : ∀ (T : Tree) (q π ρ : Tab T) (g : Path T → ℝ), Rows true T π → Rows true T ρ →
    ¬ Relevant true T q π g → modelMean T q ρ g = modelMean T q π g
  | .leaf, _, _, _, _, _, _, _ => rfl
  | .node true k f, q, π, ρ, g, hπ, hρ, h => by
    have h' : ¬ ((true = true ∧ ∃ i j, modelMean (f i) (q.2 i) (π.2 i) (fun w => g ⟨i, w⟩) ≠
      modelMean (f j) (q.2 j) (π.2 j) fun w => g ⟨j, w⟩) ∨
      ∃ i, Relevant true (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩) := h
    push Not at h'
    obtain ⟨h1, h2⟩ := h'
    have h1' := h1 rfl
    have s1 : π.1 ∈ Simplex _ := hπ.1
    have s2 : ρ.1 ∈ Simplex _ := hρ.1
    rw [rl_mean_node, rl_mean_node]
    have e1 : ∀ i, modelMean (f i) (q.2 i) (ρ.2 i) (fun w => g ⟨i, w⟩) = modelMean (f 0) (q.2 0) (π.2 0) fun w => g ⟨0, w⟩ := fun i => by
      rw [rl_flat_gen (f i) (q.2 i) (π.2 i) (ρ.2 i) _ (hπ.2 i) (hρ.2 i) (h2 i)]; exact h1' i 0
    have e2 : ∀ i, modelMean (f i) (q.2 i) (π.2 i) (fun w => g ⟨i, w⟩) = modelMean (f 0) (q.2 0) (π.2 0) fun w => g ⟨0, w⟩ := fun i =>
      h1' i 0
    simp_rw [e1, e2, ite_true, ← Finset.sum_mul]
    rw [s1.2, s2.2]
  | .node false k f, q, π, ρ, g, hπ, hρ, h => by
    have h' : ¬ ∃ i, Relevant true (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩ := h
    push Not at h'
    rw [rl_mean_node, rl_mean_node]
    exact Finset.sum_congr rfl fun i _ => by
      rw [rl_flat_gen (f i) (q.2 i) (π.2 i) (ρ.2 i) _ (hπ.2 i) (hρ.2 i) (h' i)]; rfl

theorem rl_flat_rec {J : Type*} [Fintype J] : ∀ (T : Tree) (q p π : Tab T) (g : Path T → ℝ) (l : J → ℝ) (p' π' : J → Tab T) (C : ℝ),
    Rows false T q → Rows false T p → Rows true T π → (∀ j, Rows false T (p' j)) → (∀ j, Rows true T (π' j)) →
    (∀ w, ∑ j, l j * mass (p' j) (π' j) w = C * mass p π w) → ¬ Relevant false T q π g →
    ∑ j, l j * modelMean T q (π' j) g = C * modelMean T q π g
  | .leaf, q, p, π, g, l, p', π', C, _, _, _, _, _, hs, _ => by
    have h1 := hs ()
    have h2 : ∑ j, l j * ((1:ℝ) * 1) = C * (1 * 1) := h1
    have h3 : ∀ ρ : Tab .leaf, modelMean .leaf q ρ g = g () := fun ρ => by
      change ∑ _w : Unit, (1 * 1 : ℝ) * g () = _
      simp
    simp_rw [h3, ← Finset.sum_mul]
    simp only [mul_one] at h2
    rw [h2]
  | .node true k f, q, p, π, g, l, p', π', C, hq, hp, hπ, hp', hπ', hs, h => by
    have h' : ¬ ((false = true ∧ ∃ i j, modelMean (f i) (q.2 i) (π.2 i) (fun w => g ⟨i, w⟩) ≠
      modelMean (f j) (q.2 j) (π.2 j) fun w => g ⟨j, w⟩) ∨
      ∃ i, Relevant false (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩) := h
    push Not at h'
    simp_rw [rl_mean_node, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ih := rl_flat_rec (f i) (q.2 i) (p.2 i) (π.2 i) (fun w => g ⟨i, w⟩) (fun j => l j * (π' j).1 i) (fun j => (p' j).2 i)
      (fun j => (π' j).2 i) (C * π.1 i) (hq.2 i) (hp.2 i) (hπ.2 i) (fun j => (hp' j).2 i) (fun j => (hπ' j).2 i) (fun w => by
        have := hs ⟨i, w⟩
        simp_rw [mass_node, ite_true] at this
        rw [mul_assoc, ← this]
        exact Finset.sum_congr rfl fun j _ => by ring) (h'.2 i)
    simp only [ite_true]
    rw [← mul_assoc, ← ih]
    exact Finset.sum_congr rfl fun j _ => by ring
  | .node false 0 f, q, p, π, g, l, p', π', C, hq, hp, hπ, hp', hπ', hs, h => by
    have h' : ¬ ∃ i, Relevant false (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩ := h
    push Not at h'
    have one : ∀ {t : Tab (.node false 0 f)}, Rows false (.node false 0 f) t → t.1 (0 : Fin 1) = 1 := fun {t} ht => by
      have h1 : t.1 ∈ Simplex (Fin 1) := ht.1
      have := h1.2
      simpa using this
    have ih := rl_flat_rec (f 0) (q.2 0) (p.2 0) (π.2 0) (fun w => g ⟨0, w⟩) l (fun j => (p' j).2 0)
      (fun j => (π' j).2 0) C (hq.2 0) (hp.2 0) (hπ.2 0) (fun j => (hp' j).2 0) (fun j => (hπ' j).2 0) (fun w => by
        have := hs ⟨(0 : Fin 1), w⟩
        simp_rw [mass_node, Bool.false_eq_true, ite_false] at this
        have e : ∀ j, (p' j).1 (0 : Fin 1) = 1 := fun j => one (hp' j)
        rw [one hp] at this
        simp_rw [e, one_mul] at this
        exact this) (h' 0)
    simp_rw [rl_mean_node]
    simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [one hq]
    simp only [one_mul]
    exact ih
  | .node false (k+1) f, q, p, π, g, l, p', π', C, hq, hp, hπ, hp', hπ', hs, h => by
    have h' : ¬ ∃ i, Relevant true (f i) (q.2 i) (π.2 i) fun w => g ⟨i, w⟩ := h
    push Not at h'
    have lC : ∑ j, l j = C := by
      have h1 : ∑ w, ∑ j, l j * mass (p' j) (π' j) w = ∑ w, C * mass p π w := Finset.sum_congr rfl fun w _ => hs w
      rw [Finset.sum_comm, ← Finset.mul_sum, mass_sum _ p π hp hπ, mul_one] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, mass_sum _ _ _ (hp' j) (hπ' j), mul_one]
    have e : ∀ j, modelMean (.node false (k+1) f) q (π' j) g = modelMean (.node false (k+1) f) q π g := fun j => by
      rw [rl_mean_node, rl_mean_node]
      exact Finset.sum_congr rfl fun i _ => by
        rw [rl_flat_gen (f i) (q.2 i) (π.2 i) ((π' j).2 i) _ (hπ.2 i) ((hπ' j).2 i) (h' i)]; rfl
    simp_rw [e, ← Finset.sum_mul, lC]

def rl_ev {Ω : Type*} (z w : Ω → ℝ) (y : Ω) : ℝ := if w y < z y then 1 else 0

theorem rl_ev_cube {Ω : Type*} (z w : Ω → ℝ) : rl_ev z w ∈ Cube Ω := by
  simp only [Cube, Set.mem_pi, Set.mem_univ, true_implies]
  intro y
  unfold rl_ev
  split_ifs <;> constructor <;> norm_num

theorem rl_ev_ftv {Ω : Type*} [Fintype Ω] (z w : Ω → ℝ) : ftv z w = ∑ y, (z y - w y) * rl_ev z w y := by
  unfold ftv rl_ev
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rw [mul_one, max_eq_left (by linarith)]
  · rw [mul_zero, max_eq_right (by linarith)]

variable {T : Tree}

theorem rl_flat_projv {q p π : Tab T} (hπ : Rows true T π)
    (h : ¬ Relevant true T q π (rl_ev (mass p π) (mass q π))) :
    ftv (mass p π) (mass q π) ≤ projv (mass p π) (fac false T q) := by
  refine le_projv _ _ fun t ht => ?_
  refine le_trans (le_of_eq ?_) (test_le_ftv (mass p π) (fun w => fac false T q w * fac true T t w) (rl_ev_cube (mass p π) (mass q π)))
  rw [rl_ev_ftv]
  have e := rl_flat_gen T q π t _ hπ ht h
  unfold modelMean mass at e
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  unfold mass
  rw [e]

theorem rl_flat_env {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
    (h : ¬ Relevant false T q π (rl_ev (mass p π) (mass q π))) :
    ftv (mass p π) (mass q π) ≤ envelope q (mass p π) := by
  refine le_csInf ⟨_, splits_self q hp hπ⟩ ?_
  rintro c ⟨m, l, p', π', hl, hp', hπ', hs, rfl⟩
  have e := rl_flat_rec T q p π _ l p' π' 1 hq hp hπ hp' hπ' (fun w => by rw [hs w, one_mul]) h
  rw [one_mul] at e
  have a : ∑ j, l j * ∑ w, (mass (p' j) (π' j) w - mass q (π' j) w) * rl_ev (mass p π) (mass q π) w = ftv (mass p π) (mass q π) := by
    rw [rl_ev_ftv]
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    unfold modelMean at e
    rw [e]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← hs w, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← a]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (test_le_ftv _ _ (rl_ev_cube _ _)) (hl.1 j)

end Full
