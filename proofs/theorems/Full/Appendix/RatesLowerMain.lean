import Full.Appendix.RatesLowerReal
import Full.Appendix.RatesLowerMix
import Full.Appendix.RatesLowerFlat
import Full.Appendix.RatesLowerTilt
import Full.Appendix.RatesLowerLift
import Full.Appendix.RatesLowerBase
import Full.Appendix.RatesLowerTypes
import Full.Appendix.RatesLowerMoments
import Full.Appendix.RatesLowerGap
import Full.Appendix.RatesLowerWorld
import Full.Appendix.RatesLowerMaster
import Full.Appendix.RatesLowerTiltRates
import Full.Appendix.RatesLowerAgree
import Full.Appendix.RatesLowerParam
import Full.Appendix.RatesLowerRates
import Full.Appendix.RatesLowerLower

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem rl_lower : ∀ (T : Tree) (s : Start unitInterval) (_ : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (_ : Homog q) (_ : Homog p) (_ : Homog π)
    (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (_ : 0 < α) (_ : α ≤ 1/4) (_ : 0 < β) (_ : β ≤ 1/4),
    let v := fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2
    let d : World unitInterval T := (⟨unif, inferInstance⟩, p, π)
    (B₀ s q unif p π < V s q unif p π →
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * 1 ≤ short (fun θ => law θ.1.1 θ.2.1 θ.2.2) v d α β n) ∧
      (∀ H : ℕ, 1 ≤ H → (∀ w, visits true T w ≤ H) → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c * quart n ≤ short (fun θ => agreeLaw H θ.1.1 θ.2.1 θ.2.2) v d α β n) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        c * (1 / Real.sqrt n + 1 / Real.sqrt m * quart n)
          ≤ short (fun θ => augLaw (acts m) θ.1.1 θ.2.1 θ.2.2 θ.2.1) v d α β n) ∧
      (∀ b : ℕ, 2 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c * (match s with | .recorded => 1 / Real.sqrt n | .generated _ => quart n)
          ≤ short (fun θ => runsLaw b θ.1.1 θ.2.1 θ.2.2) v d α β n) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c * (1 / Real.sqrt n) ≤ short (fun θ => propLaw θ.1.1 θ.2.1 θ.2.2) v d α β n)) ∧
    (V s q unif p π = B₀ s q unif p π → 0 < V s q unif p π → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (1 / Real.sqrt n) ≤ short (fun θ => law θ.1.1 θ.2.1 θ.2.2) v d α β n) := by
  intro T s hs q p π hq hp hπ posq posp nt α β hα hα' hβ hβ' v d
  exact ⟨fun gap => ⟨rl_run T s hs q p π hq hp hπ posq posp nt α β hα hα' hβ hβ' gap,
    rl_agree T s hs q p π hq hp hπ posq posp nt α β hα hα' hβ hβ' gap,
    rl_acts T s hs q p π hq hp hπ posq posp nt α β hα hα' hβ hβ' gap,
    rl_pair T s hs q p π hq hp hπ posq posp nt α β hα hα' hβ hβ' gap,
    rl_prop T s hs q p π hq hp hπ posq posp nt α β hα hα' hβ hβ' gap⟩,
    rl_tie T s hs q p π hq hp hπ posq posp nt α β hα hα' hβ hβ'⟩

end Full
