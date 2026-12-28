import Full.Appendix.Procedures
import Full.Cheb

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem tu_compl {Y : Type*} [MeasurableSpace Y] {P : Measure Y} [IsProbabilityMeasure P] {G B : Set Y} {β : ℝ} (hβ : 0 ≤ β)
    (h : Gᶜ ⊆ B) (hB : P B ≤ ENNReal.ofReal β) : ENNReal.ofReal (1 - β) ≤ P G := by
  rw [ENNReal.ofReal_sub _ hβ, ENNReal.ofReal_one, tsub_le_iff_right]
  calc (1:ℝ≥0∞) = P (G ∪ Gᶜ) := by rw [Set.union_compl_self, measure_univ]
    _ ≤ P G + P Gᶜ := measure_union_le _ _
    _ ≤ _ := by gcongr; exact (measure_mono h).trans hB

theorem tu_score_enough {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ {S Θ : Type} [MeasurableSpace S] (P : Θ → Measure S) (v : Θ → ℝ) (d : Θ) (f : S → ℝ), (∀ θ, IsProbabilityMeasure (P θ)) →
      Measurable f → (∀ y, |f y| ≤ c) → (∀ θ, ∫ y, f y ∂(P θ) ≤ v θ) → v d ≤ ∫ y, f y ∂(P d) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ n ∈ Enough P v d α β ε, (n:ℝ) ≤ C / ε ^ 2 := by
  set δ := min α β with hδ
  have δ0 : 0 < δ := lt_min hα hβ
  refine ⟨4 * c ^ 2 / δ + 1, by positivity, fun {S Θ} _ P v d f hP mf hf hv hd ε ε0 ε1 => ?_⟩
  have x0 : 0 < 4 * c ^ 2 / (δ * ε ^ 2) := by positivity
  refine ⟨⌈4 * c ^ 2 / (δ * ε ^ 2)⌉₊, ?_, ?_⟩
  · set n := ⌈4 * c ^ 2 / (δ * ε ^ 2)⌉₊ with hn
    have n0 : 0 < n := Nat.ceil_pos.2 x0
    have n0' : (0:ℝ) < n := Nat.cast_pos.2 n0
    have hle : 4 * c ^ 2 / (δ * ε ^ 2) ≤ n := Nat.le_ceil _
    have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
    have rad : c * Real.sqrt (1 / (δ * n)) ≤ ε / 2 := by
      have : 1 / (δ * n) ≤ (ε / (2 * c)) ^ 2 := by
        rw [div_le_iff₀ (by positivity)] at hle
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc _ ≤ c * Real.sqrt ((ε / (2 * c)) ^ 2) := by gcongr
        _ = _ := by rw [Real.sqrt_sq (by positivity)]; field_simp
    have key : ∀ θ, (Measure.pi fun _ : Fin n => P θ) {w | ε / 2 ≤ |(∑ i, f (w i)) / n - ∫ y, f y ∂(P θ)|} ≤ ENNReal.ofReal δ := fun θ => by
      have := hP θ
      have h := cheb_avg (ι := Fin n) (P θ) mf hc hf δ0
      rw [Fintype.card_fin] at h
      exact (measure_mono fun w hw => rad.trans hw).trans h
    refine enough_det hP (L := fun w => (∑ i, f (w i)) / n - ε / 2)
      (((Finset.measurable_fun_sum _ fun i _ => mf.comp (measurable_pi_apply i)).div_const _).sub_const _) (fun θ => ?_) ?_
    · refine (measure_mono fun w hw => ?_).trans ((key θ).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
      have hw' : v θ < (∑ i, f (w i)) / n - ε / 2 := hw
      change ε / 2 ≤ |(∑ i, f (w i)) / n - ∫ y, f y ∂(P θ)|
      refine le_trans ?_ (le_abs_self _)
      linarith [hv θ]
    · have := hP d
      refine tu_compl hβ.le (fun w hw => ?_) ((key d).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      have hw' : ¬ v d - ε ≤ (∑ i, f (w i)) / n - ε / 2 := hw
      push Not at hw'
      change ε / 2 ≤ |(∑ i, f (w i)) / n - ∫ y, f y ∂(P d)|
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
  · have h1 := (Nat.ceil_lt_add_one x0.le).le
    refine h1.trans ?_
    have : 1 ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ ε0.le ε1
    calc _ ≤ 4 * c ^ 2 / (δ * ε ^ 2) + 1 / ε ^ 2 := by linarith
      _ = _ := by field_simp

theorem tu_supp_enough {α β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) : ∃ C : ℝ, 0 < C ∧
    ∀ {S Θ : Type} [MeasurableSpace S] (P : Θ → Measure S) (v : Θ → ℝ) (d : Θ) (E : Set S) (s : ℝ), (∀ θ, IsProbabilityMeasure (P θ)) →
      MeasurableSet E → (∀ θ, 0 ≤ v θ) → (∀ θ, (P θ).real E - s ≤ v θ) → (P d).real E = 1 → v d = 1 - s →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ n ∈ Enough P v d α β ε, (n:ℝ) ≤ C / ε := by
  classical
  set l := Real.log (1 / α) with hl
  have l0 : 0 < l := Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  refine ⟨l + 1, by positivity, fun {S Θ} _ P v d E s hP mE v0 hv hE hd ε ε0 ε1 => ?_⟩
  have x0 : 0 < l / ε := by positivity
  refine ⟨⌈l / ε⌉₊, ?_, ?_⟩
  · set n := ⌈l / ε⌉₊ with hn
    have n0 : 0 < n := Nat.ceil_pos.2 x0
    have n0' : (0:ℝ) < n := Nat.cast_pos.2 n0
    have hle : l / ε ≤ n := Nat.le_ceil _
    set r := Real.exp (-(l / n)) with hr
    have r1 : 1 - ε ≤ r := by
      have h1 := Real.add_one_le_exp (-(l / n))
      have h2 : l / n ≤ ε := by rw [div_le_iff₀ n0']; rw [div_le_iff₀ ε0] at hle; linarith
      linarith
    have rn : r ^ n = α := by
      rw [hr, ← Real.exp_natCast_mul]
      have : (n:ℝ) * -(l / n) = Real.log α := by
        rw [hl, one_div, Real.log_inv]; field_simp
      rw [this, Real.exp_log hα]
    have mA : MeasurableSet {w : Fin n → S | ∀ i, w i ∈ E} := by
      have : {w : Fin n → S | ∀ i, w i ∈ E} = Set.univ.pi fun _ => E := by ext w; simp
      rw [this]; exact .univ_pi fun _ => mE
    have pA : ∀ θ, (Measure.pi fun _ : Fin n => P θ) {w | ∀ i, w i ∈ E} = P θ E ^ n := fun θ => by
      have := hP θ
      have e : {w : Fin n → S | ∀ i, w i ∈ E} = Set.univ.pi fun _ => E := by ext w; simp
      rw [e, Measure.pi_pi]; simp
    refine enough_det hP (L := fun w => if ∀ i, w i ∈ E then r - s else 0)
      (Measurable.ite mA measurable_const measurable_const) (fun θ => ?_) ?_
    · have := hP θ
      by_cases h : v θ < r - s
      · have h1 : (P θ).real E < r := by linarith [hv θ]
        refine (measure_mono (t := {w | ∀ i, w i ∈ E}) fun w hw => ?_).trans ?_
        · have hw' : v θ < if ∀ i, w i ∈ E then r - s else 0 := hw
          by_contra hc'
          have hc : ¬ ∀ i, w i ∈ E := hc'
          rw [ite_eq_right hc] at hw'
          exact absurd hw' (not_lt.2 (v0 θ))
        · rw [pA, ← rn, ENNReal.ofReal_pow (Real.exp_pos _).le, ← ofReal_measureReal]
          gcongr
      · have : {w : Fin n → S | v θ < if ∀ i, w i ∈ E then r - s else 0} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun w hw => ?_
          have hw' : v θ < if ∀ i, w i ∈ E then r - s else 0 := hw
          split_ifs at hw' with hc
          · exact h hw'
          · exact absurd hw' (not_lt.2 (v0 θ))
        rw [this, measure_empty]; exact zero_le
    · have := hP d
      have e1 : P d E = 1 := by rw [← ofReal_measureReal, hE, ENNReal.ofReal_one]
      calc ENNReal.ofReal (1 - β) ≤ 1 := by rw [ENNReal.ofReal_le_one]; linarith
        _ = (Measure.pi fun _ : Fin n => P d) {w | ∀ i, w i ∈ E} := by rw [pA, e1, one_pow]
        _ ≤ _ := measure_mono fun w hw => by
            have hw' : ∀ i, w i ∈ E := hw
            change v d - ε ≤ if ∀ i, w i ∈ E then r - s else 0
            rw [ite_eq_left hw', hd]; linarith
  · have h1 := (Nat.ceil_lt_add_one x0.le).le
    refine h1.trans ?_
    have : 1 ≤ 1 / ε := by rw [le_div_iff₀ ε0, one_mul]; exact ε1
    calc _ ≤ l / ε + 1 / ε := by linarith
      _ = _ := by field_simp

end Full
