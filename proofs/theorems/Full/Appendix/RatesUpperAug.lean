import Full.Appendix.RatesUpperTree

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree} {e : Bool → ℕ}

theorem ru_draws {X : Type*} [Fintype X] [DecidableEq X] {r : X → ℝ} (h : ∑ x, r x = 1) (n : ℕ) :
    ∑ s : Fin n → X, ∏ j, r (s j) = 1 := by
  have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset X)) (fun _ i => r i)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]; simp [h]

def ru_s (c : Bool) {k : ℕ} (a b : Fin (k+1) → ℝ) : Fin (k+1) → ℝ := fun i => if c then b i else a i

theorem ru_s_mem {c : Bool} {k : ℕ} {f : Fin (k+1) → Tree} {p π : Tab (.node c k f)} (hp : Rows false _ p) (hπ : Rows true _ π) :
    ru_s c p.1 π.1 ∈ Simplex (Fin (k+1)) := by
  cases c
  · exact hp.1
  · exact hπ.1

theorem ru_aug_node {c : Bool} {k : ℕ} (f : Fin (k+1) → Tree) {p π q : Tab (.node c k f)} (hp : Rows false _ p) (hπ : Rows true _ π)
    (hq : Rows false _ q) (F : Fin (k+1) → (Fin (e c) → Fin (k+1)) → ℝ) (h : (i : Fin (k+1)) → Aug e (f i) → ℝ) :
    ∑ a : Aug e (.node c k f), augMass e _ p π q a * (F a.1 a.2.1 + h a.1 a.2.2) =
      ∑ i, ∑ r : Fin (e c) → Fin (k+1), (ru_s c p.1 π.1 i * ∏ j, ru_s c q.1 π.1 (r j)) * F i r +
        ∑ i, ru_s c p.1 π.1 i * ∑ a, augMass e (f i) (p.2 i) (π.2 i) (q.2 i) a * h i a := by
  rw [sum_aug, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have one := augMass_sum (e := e) (f i) (hp.2 i) (hπ.2 i) (hq.2 i)
  have dr := ru_draws (ru_s_mem hq hπ).2 (e c)
  calc _ = ∑ r : Fin (e c) → Fin (k+1), ((ru_s c p.1 π.1 i * ∏ j, ru_s c q.1 π.1 (r j)) * F i r
        + (∏ j, ru_s c q.1 π.1 (r j)) * (ru_s c p.1 π.1 i * ∑ a, augMass e (f i) (p.2 i) (π.2 i) (q.2 i) a * h i a)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have : ∀ a : Aug e (f i), augMass e (.node c k f) p π q ⟨i, r, a⟩ * (F i r + h i a) =
            (ru_s c p.1 π.1 i * ∏ j, ru_s c q.1 π.1 (r j)) * F i r * augMass e (f i) (p.2 i) (π.2 i) (q.2 i) a
            + (∏ j, ru_s c q.1 π.1 (r j)) * (ru_s c p.1 π.1 i * (augMass e (f i) (p.2 i) (π.2 i) (q.2 i) a * h i a)) := fun a => by
          change (ru_s c p.1 π.1 i) * (∏ j, ru_s c q.1 π.1 (r j)) * augMass e (f i) _ _ _ a * _ = _
          ring
        refine (Finset.sum_congr rfl fun a _ => this a).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, one, mul_one, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, dr, one_mul]

end Full
