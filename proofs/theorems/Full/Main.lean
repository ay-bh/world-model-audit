import Full.AttainAll
import Full.Pairs
import Full.Gap2
import Full.SmoothMain
import Full.MainRates

/-! The main theorems, in the order used in the paper and in Statements.lean. -/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Full

theorem advice_eq {S : Tree} {K : Path S → ℕ} (t : Tab (Dec S K)) : best' t = pick (succ S K t) := rfl

theorem advice_meas {𝒳 : Type} [MeasurableSpace 𝒳] {S : Tree} {K : Path S → ℕ} (q : Dyn 𝒳 (Dec S K)) (h : Path S) :
    Measurable fun x => advice q x h := by
  have m : Measurable fun x => succ S K (q.tab x) := Measurable.of_eval fun h => Measurable.of_eval fun a => (succ_meas h a).comp q.meas
  exact (pick_meas h).comp m

theorem theorem1 (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (S : Tree) (K : Path S → ℕ) (q : Dyn 𝒳 (Dec S K))
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 (Dec S K)) (π : Pol 𝒳 (Dec S K)) :
    0 ≤ Loss (advice q) μ p π ∧ ((∀ x, μ {x} = 0) → ∀ (α : ℝ) (n : ℕ) (𝒜 : RunAudit 𝒳 (Dec S K) n 0),
      HonestOn .all (Loss (advice q)) α 𝒜 → 𝒜.pr μ p π {l | 0 < l} ≤ ENNReal.ofReal α) := by
  exact decisionOrdinary 𝒳 S K (advice q) (advice_meas q) μ p π

theorem theorem2 (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (hν : ∀ x, ν {x} = 0) (q : Dyn 𝒳 T) :
    (∀ (α : ℝ) (n : ℕ) (𝒜 : RunAudit 𝒳 T n 0), Honest (.generated ν) q α 𝒜 → ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T)
      (π : Pol 𝒳 T), 𝒜.pr μ p π {l | R (.generated ν) q μ p π < l} ≤ ENNReal.ofReal α) ∧
    ∀ α : ℝ, 0 < α → Attains α law (V (.generated ν) q) (R (.generated ν) q) := by
  constructor
  · intro α n 𝒜 h μ _ p π
    exact ordinaryLimit 𝒳 T (.generated ν) q μ ⟨inferInstance, hν⟩ p π α n 𝒜 h
  · intro α hα
    exact ordinaryAttained 𝒳 T (.generated ν) (fun ν' h => by injection h with h; rw [← h]; infer_instance) q α hα

theorem theorem3 (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (T : Tree) (q : Dyn 𝒳 T) :
    (∀ (α : ℝ) (n : ℕ) (𝒜 : RunAudit 𝒳 T n 0), Honest .recorded q α 𝒜 → ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ], (∀ x, μ {x} = 0) →
      ∀ (p : Dyn 𝒳 T) (π : Pol 𝒳 T), 𝒜.pr μ p π {l | C q μ p π < l} ≤ ENNReal.ofReal α) ∧
    (∀ α : ℝ, 0 < α → Attains α law (V .recorded q) (C q)) ∧
    (∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T), R .recorded q μ p π ≤ C q μ p π ∧
      C q μ p π ≤ min (V .recorded q μ p π) (2 * R .recorded q μ p π - R .recorded q μ p π ^ 2)) ∧
    QuadraticSharp ∧
    (∀ s : Start 𝒳, (∀ ν, s = .generated ν → IsProbabilityMeasure ν) → ∀ α : ℝ, 0 < α → Attains α pairLaw (V s q) (V s q)) := by
  refine ⟨fun α n 𝒜 h μ _ hμ p π => ordinaryLimit 𝒳 T .recorded q μ hμ p π α n 𝒜 h, fun α hα => ?_, fun μ _ p π => ?_, quadraticSharp,
    fun s hs α hα => pairsAttained 𝒳 T s hs q α hα⟩
  · exact ordinaryAttained 𝒳 T .recorded (fun ν h => by cases h) q α hα
  · obtain ⟨h1, h2, h3⟩ := limitOrder 𝒳 T q μ p π
    exact ⟨h1, le_min h2 h3⟩

theorem theorem4 : GapBound := gapBound

theorem theorem5 : BudgetPower ∧ BudgetCount ∧
    ∀ (𝒳 : Type) [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (S : Tree) (K : Path S → ℕ) (q : Dyn 𝒳 (Dec S K)) (α : ℝ) (n k : ℕ)
      (𝒜 : RunAudit 𝒳 (Dec S K) n k), HonestOn .all (Loss (advice q)) α 𝒜 → ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ], (∀ x, μ {x} = 0) →
      ∀ (p : Dyn 𝒳 (Dec S K)) (π : Pol 𝒳 (Dec S K)),
        (∀ r : ℝ, 0 < r → r < 1 → ENNReal.ofReal (r ^ k) * 𝒜.pr μ p π {l | r * Loss (advice q) μ p π < l} ≤ ENNReal.ofReal α) ∧
        ∀ β D₀ : ℝ, 0 < D₀ → D₀ < Loss (advice q) μ p π → 0 < α → α < 1 - β → ENNReal.ofReal (1 - β) ≤ 𝒜.pr μ p π {l | D₀ < l} →
          Real.log ((1 - β) / α) / Real.log (Loss (advice q) μ p π / D₀) ≤ k := by
  refine ⟨budgetPower, budgetCount, fun 𝒳 _ _ S K q α n k 𝒜 hon μ _ hμ p π => ⟨fun r r0 r1 => ?_, fun β D₀ h0 h1 hα hαβ h => ?_⟩⟩
  · exact decisionPower 𝒳 S K (advice q) (advice_meas q) μ hμ p π α n k 𝒜 hon r r0 r1
  · exact decisionCount 𝒳 S K (advice q) (advice_meas q) μ hμ p π α β n k 𝒜 hon D₀ h0 h1 hα hαβ h

theorem theorem6 : MainRates ∧
    (∀ (S : Tree) (K : Path S → ℕ) (q p : Dyn unitInterval (Dec S K)) (π : Pol unitInterval (Dec S K)), Homog q → Homog p → Homog π → Pos p π →
      ∀ α β : ℝ, 0 < α → α ≤ 1/4 → 0 < β → β ≤ 1/4 → 0 < Loss (advice q) unif p π → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
        c * rate n k ≤ shortfall .all (Loss (advice q)) α β n k unif p π ∧ shortfall .all (Loss (advice q)) α β n k unif p π ≤ C * rate n k) ∧
    ScheduledBits := by
  refine ⟨mainRates, fun S K q p π hq hp hπ pos α β hα hα' hβ hβ' h => ?_, scheduledBits⟩
  obtain ⟨q₀, hq⟩ := hq
  have e : advice q = fun _ => best' q₀ := by funext x; unfold advice; rw [hq]
  rw [e] at h ⊢
  exact decisionRates S K (best' q₀) p π hp hπ pos α β hα hα' hβ hβ' h

theorem theorem7 : SmoothRates := smoothRates

end Full
