import Full.Appendix.FiniteUpperUpper

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem tu_aug_prob {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree} (e : Bool → ℕ) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T)
    (π : Pol 𝒳 T) (q : Dyn 𝒳 T) : IsProbabilityMeasure (augLaw e μ p π q) :=
  dens_prob μ (p.augMass_meas π q) (fun x a => augMass_nonneg T _ _ _ (p.rows x) (π.rows x) (q.rows x) a)
    fun x => augMass_sum T (p.rows x) (π.rows x) (q.rows x)

theorem lemma4 : Lemma4 := by
  intro T q p π hq hp hπ α β hα hβ _
  obtain ⟨C, C0, h⟩ := tu_upper hq hp hπ hα hβ
  refine ⟨C, C0, fun M hM ε ε0 ε1 => ?_⟩
  have hu : IsProbabilityMeasure (uni M) := uni_prob hM
  have a1 : ∀ θ : {ν : Measure (Fin M) // IsProbabilityMeasure ν} × Dyn (Fin M) T × World (Fin M) T,
      IsProbabilityMeasure (augLaw (reps 1) θ.2.2.1.1 θ.2.2.2.1 θ.2.2.2.2 θ.2.1) := fun θ => by
    have := θ.2.2.1.2; exact tu_aug_prob _ _ _ _ _
  unfold genSampled
  exact h M hM ε ε0 ε1 (S := (Fin M × Run1 T) × Fin M) (Θ := {ν : Measure (Fin M) // IsProbabilityMeasure ν} × Dyn (Fin M) T × World (Fin M) T)
    (fun θ => (augLaw (reps 1) θ.2.2.1.1 θ.2.2.2.1 θ.2.2.2.2 θ.2.1).prod θ.1.1)
    (fun θ => V (.generated θ.1.1) θ.2.1 θ.2.2.1.1 θ.2.2.2.1 θ.2.2.2.2)
    (⟨uni M, uni_prob hM⟩, .const _ q hq, finDesign hM hp hπ) Prod.snd Prod.fst
    (fun θ => θ.1.1) (fun θ => θ.2.2.1.1) (fun θ => θ.2.1) (fun θ => θ.2.2.2.1) (fun θ => θ.2.2.2.2)
    (fun θ => by have := θ.1.2; have := a1 θ; infer_instance) (fun θ => θ.1.2) (fun θ => θ.2.2.1.2) measurable_snd measurable_fst
    (fun θ => by have := θ.1.2; have := a1 θ; exact measurePreserving_snd.map_eq)
    (fun θ => by have := θ.1.2; have := a1 θ; exact measurePreserving_fst.map_eq)
    (fun θ => rfl) rfl rfl rfl rfl rfl

theorem tu_rec_upper {T : Tree} {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (_ : α + β < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ n ∈ recSampled false M (.const _ q hq, ⟨finDesign hM hp hπ, fun _ => rfl⟩) α β ε,
        (n:ℝ) ≤ C * (1 / ε ^ 2 + Real.sqrt M / ε) := by
  obtain ⟨C, C0, h⟩ := tu_upper hq hp hπ hα hβ
  refine ⟨C, C0, fun M hM ε ε0 ε1 => ?_⟩
  unfold recSampled
  exact h M hM ε ε0 ε1 (S := Fin M × Run1 T) (Θ := Dyn (Fin M) T × {θ : World (Fin M) T // false = true → θ.1.1 = uni M})
    (fun θ => augLaw (reps 1) θ.2.1.1.1 θ.2.1.2.1 θ.2.1.2.2 θ.1)
    (fun θ => V .recorded θ.1 θ.2.1.1.1 θ.2.1.2.1 θ.2.1.2.2)
    (.const _ q hq, ⟨finDesign hM hp hπ, fun _ => rfl⟩) Prod.fst (fun y => y)
    (fun θ => θ.2.1.1.1) (fun θ => θ.2.1.1.1) (fun θ => θ.1) (fun θ => θ.2.1.2.1) (fun θ => θ.2.1.2.2)
    (fun θ => by have := θ.2.1.1.2; exact tu_aug_prob _ _ _ _ _) (fun θ => θ.2.1.1.2) (fun θ => θ.2.1.1.2) measurable_fst measurable_id
    (fun θ => by
      have := θ.2.1.1.2
      have := tu_aug_prob (reps 1) θ.2.1.1.1 θ.2.1.2.1 θ.2.1.2.2 θ.1
      refine Measure.ext_of_singleton fun x => ?_
      rw [Measure.map_apply measurable_fst (measurableSet_singleton _), ← ofReal_measureReal, ← ofReal_measureReal]
      congr 1
      have e : (Prod.fst ⁻¹' {x} : Set (Fin M × Run1 T)) = ((Finset.univ.image fun a : Run1 T => (x, a) : Finset (Fin M × Run1 T)) : Set (Fin M × Run1 T)) := by
        ext y; obtain ⟨y1, y2⟩ := y; simp [eq_comm]
      rw [e, ← sum_measureReal_singleton, Finset.sum_image fun a _ b _ h => congrArg Prod.snd h]
      simp_rw [tu_aug_real]
      rw [← Finset.mul_sum, augMass_sum T (θ.2.1.2.1.rows x) (θ.2.1.2.2.rows x) (θ.1.rows x), mul_one])
    (fun θ => Measure.map_id')
    (fun θ => rfl) rfl rfl rfl rfl rfl

end Full
