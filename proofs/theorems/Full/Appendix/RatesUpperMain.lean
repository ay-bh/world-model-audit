import Full.Appendix.RatesUpperLemma1
import Full.Appendix.RatesUpperProp2
import Full.Appendix.RatesUpperEasy
import Full.Appendix.RatesUpperActs
import Full.Appendix.RatesUpperPair

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem ru_all : ∀ (T : Tree) (s : Start unitInterval) (_ : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (_ : Homog q) (_ : Homog p) (_ : Homog π)
    (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (_ : 0 < α) (_ : α ≤ 1/4) (_ : 0 < β) (_ : β ≤ 1/4),
    let v := fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2
    let d : World unitInterval T := (⟨unif, inferInstance⟩, p, π)
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → short (fun θ => law θ.1.1 θ.2.1 θ.2.2) v d α β n ≤ C * 1) ∧
    (∀ H : ℕ, 1 ≤ H → (∀ w, visits true T w ≤ H) → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      short (fun θ => agreeLaw H θ.1.1 θ.2.1 θ.2.2) v d α β n ≤ C * quart n) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      short (fun θ => augLaw (acts m) θ.1.1 θ.2.1 θ.2.2 θ.2.1) v d α β n ≤ C * (1 / Real.sqrt n + 1 / Real.sqrt m * quart n)) ∧
    (∀ b : ℕ, 2 ≤ b → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      short (fun θ => runsLaw b θ.1.1 θ.2.1 θ.2.2) v d α β n ≤
        C * (match s with | .recorded => 1 / Real.sqrt n | .generated _ => quart n)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → short (fun θ => propLaw θ.1.1 θ.2.1 θ.2.2) v d α β n ≤ C * (1 / Real.sqrt n)) ∧
    (V s q unif p π = B₀ s q unif p π → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      short (fun θ => law θ.1.1 θ.2.1 θ.2.2) v d α β n ≤ C * (1 / Real.sqrt n)) := by
  intro T s hs q p π hq hp hπ pq pp tie α β hα hα' hβ hβ' v d
  exact ⟨ru_run T s hs q p π hq hp hπ pq pp tie α β hα hα' hβ hβ', ru_agree T s hs q p π hq hp hπ pq pp tie α β hα hα' hβ hβ',
    ru_acts T s hs q p π hq hp hπ pq pp tie α β hα hα' hβ hβ', ru_pair T s hs q p π hq hp hπ pq pp tie α β hα hα' hβ hβ',
    ru_prop T s hs q p π hq hp hπ pq pp tie α β hα hα' hβ hβ', ru_tie T s hs q p π hq hp hπ pq pp tie α β hα hα' hβ hβ'⟩

end Full
