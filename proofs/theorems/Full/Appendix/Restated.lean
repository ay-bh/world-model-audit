import Full.Appendix.Defs
import Full.Main

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Full

theorem proposition1 : Proposition1 :=
  ⟨fun 𝒳 _ _ T q μ _ p π => (limitOrder 𝒳 T q μ p π).2.2, quadraticSharp⟩

theorem theorem9 : Theorem9 := by
  obtain ⟨σ, h, _⟩ := scheduledBits
  exact ⟨mainRates, σ, h⟩

theorem theorem10 : Theorem10 := by
  intro 𝒳 _ _ T s q μ _ hs p π α n k 𝒜 hon
  refine ⟨fun r r0 r1 => ?_, fun hk => ?_⟩
  · have key := budgetPower 𝒳 T s q μ hs p π α n k 𝒜 hon r r0 r1
    have rk : 0 < r ^ k := pow_pos r0 k
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    haveI := 𝒜.prob
    refine le_min prob_le_one ?_
    rw [← div_eq_mul_inv, ENNReal.ofReal_div_of_pos rk, ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 rk).ne')
      (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact key
  · subst hk
    exact ordinaryLimit 𝒳 T s q μ hs p π α n 𝒜 hon

end Full
