import Full.Appendix.Defs

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Full

theorem base_exists {𝒳 : Type} [MeasurableSpace 𝒳] (s : Start 𝒳) (hs : s.Prob) (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    Nonempty (Base s μ) := by
  have h2 : IsProbabilityMeasure (s.law μ) := by
    cases s with
    | generated ν => exact hs ν rfl
    | recorded => assumption
  have key : ∀ ρ : Measure 𝒳, IsProbabilityMeasure ρ → ρ ≪ μ + s.law μ →
      ρ = (μ + s.law μ).withDensity fun x => ENNReal.ofReal ((ρ.rnDeriv (μ + s.law μ) x).toReal) := by
    intro ρ _ hac
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ρ _ hac]
    apply withDensity_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top ρ (μ + s.law μ)] with x hx
    rw [ENNReal.ofReal_toReal hx.ne]
  exact ⟨⟨μ + s.law μ, inferInstance, _, _, (Measure.measurable_rnDeriv μ _).ennreal_toReal,
    (Measure.measurable_rnDeriv (s.law μ) _).ennreal_toReal, fun _ => ENNReal.toReal_nonneg,
    fun _ => ENNReal.toReal_nonneg, key μ inferInstance (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)),
    key (s.law μ) h2 (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))⟩⟩

end Full
