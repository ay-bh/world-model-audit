import Full.Appendix.Procedures
import Full.Appendix.Runs

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

section transfer
variable {S S' : Type} [MeasurableSpace S] [MeasurableSpace S'] {Θ Θ' : Type} {n : ℕ} {α β e : ℝ}

theorem tu_reindex {P : Θ → Measure S} {v : Θ → ℝ} {P' : Θ' → Measure S} {v' : Θ' → ℝ} (φ : Θ' → Θ)
    (hP : ∀ θ, P' θ = P (φ θ)) (hv : ∀ θ, v' θ = v (φ θ)) {d' : Θ'} (h : n ∈ Enough P v (φ d') α β e) :
    n ∈ Enough P' v' d' α β e := by
  obtain ⟨𝒜, h1, h2⟩ := h
  refine ⟨𝒜, fun θ => ?_, ?_⟩
  · rw [hP, hv]; exact h1 _
  · rw [hP, hv]; exact h2

theorem tu_enough_map {U : Type} [MeasurableSpace U] (τ : Measure U) [IsProbabilityMeasure τ]
    {P : Θ → Measure S} {v : Θ → ℝ} {P' : Θ' → Measure S'} {v' : Θ' → ℝ} (φ : Θ → Θ') {f : S × U → S'}
    (mf : Measurable f) (hP : ∀ θ, IsProbabilityMeasure (P θ)) (hf : ∀ θ, ((P θ).prod τ).map f = P' (φ θ))
    (hv : ∀ θ, v θ = v' (φ θ)) {d : Θ} (h : n ∈ Enough P' v' (φ d) α β e) : n ∈ Enough P v d α β e := by
  obtain ⟨𝒜, h1, h2⟩ := h
  let r : (𝒜.Seed × (Fin n → U)) × (Fin n → S) → 𝒜.Seed × (Fin n → S') := fun y => (y.1.1, fun i => f (y.2 i, y.1.2 i))
  have mp : ∀ θ, MeasurePreserving r ((𝒜.ζ.prod (Measure.pi fun _ : Fin n => τ)).prod (Measure.pi fun _ : Fin n => P θ))
      (𝒜.ζ.prod (Measure.pi fun _ : Fin n => P' (φ θ))) := fun θ => by
    have := hP θ
    have : IsProbabilityMeasure (P' (φ θ)) := by rw [← hf θ]; infer_instance
    have a1 : MeasurePreserving f ((P θ).prod τ) (P' (φ θ)) := ⟨mf, hf θ⟩
    have a2 := measurePreserving_pi (fun _ : Fin n => (P θ).prod τ) (fun _ : Fin n => P' (φ θ)) (fun _ => a1)
    have a3 := (measurePreserving_arrowProdEquivProdArrow S U (Fin n) (fun _ => P θ) (fun _ => τ)).symm
    have a4 := a2.comp a3
    have a5 : MeasurePreserving Prod.swap ((Measure.pi fun _ : Fin n => τ).prod (Measure.pi fun _ : Fin n => P θ))
      ((Measure.pi fun _ : Fin n => P θ).prod (Measure.pi fun _ : Fin n => τ)) := Measure.measurePreserving_swap
    have a6 := (MeasurePreserving.id 𝒜.ζ).prod (a4.comp a5)
    exact a6.comp (measurePreserving_prodAssoc _ _ _)
  have mr : Measurable r := (mp d).measurable
  refine ⟨seedProc (𝒜.ζ.prod (Measure.pi fun _ : Fin n => τ)) (L := fun y => 𝒜.rep (r y)) (𝒜.rep_meas.comp mr), fun θ => ?_, ?_⟩
  · rw [seedProc_pr]
    have := (mp θ).measure_preimage (𝒜.rep_meas (measurableSet_Ioi (a := v' (φ θ)))).nullMeasurableSet
    refine le_trans (le_of_eq ?_) (h1 (φ θ))
    rw [𝒜.pr_rep, hv]; exact this
  · rw [seedProc_pr]
    have := (mp d).measure_preimage (𝒜.rep_meas (measurableSet_Ici (a := v' (φ d) - e))).nullMeasurableSet
    refine h2.trans (le_of_eq ?_)
    rw [𝒜.pr_rep, hv]; exact this.symm

theorem tu_sim [Fintype S] [DiscreteMeasurableSpace S] [Fintype S'] [Nonempty S'] [DiscreteMeasurableSpace S']
    {b : S → S' → ℝ} (hb : ∀ s, b s ∈ Simplex S') {P : Θ → Measure S} {v : Θ → ℝ} {P' : Θ' → Measure S'} {v' : Θ' → ℝ}
    (φ : Θ → Θ') (hP : ∀ θ, IsProbabilityMeasure (P θ))
    (hf : ∀ θ s', P' (φ θ) {s'} = ∑ s, P θ {s} * ENNReal.ofReal (b s s'))
    (hv : ∀ θ, v θ = v' (φ θ)) {d : Θ} (h : n ∈ Enough P' v' (φ d) α β e) : n ∈ Enough P v d α β e := by
  classical
  obtain ⟨f, mf, h1⟩ := sampler (𝒳 := S) (b := b) (fun t => Measurable.of_discrete) hb
  refine tu_enough_map (volume : Measure unitInterval) φ (f := Function.uncurry f) mf hP (fun θ => ?_) hv h
  have := hP θ
  refine Measure.ext_of_singleton fun s' => ?_
  rw [Measure.map_apply mf (measurableSet_singleton _), hf, Measure.prod_apply (mf (measurableSet_singleton _)),
    lintegral_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm]
  congr 1
  have h2 := h1 s fun t => if t = s' then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
  have ms : MeasurableSet {u | f s u = s'} := (mf.comp measurable_prodMk_left) (measurableSet_singleton s')
  have h3 : ∫ u, (if f s u = s' then (1:ℝ) else 0) = volume.real {u | f s u = s'} := by
    rw [← integral_indicator_one ms]; rfl
  rw [← h2, h3, ofReal_measureReal]; rfl

end transfer

end Full
