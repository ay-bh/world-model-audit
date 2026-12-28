import Full.Cheb
import Full.Rep

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

section zero
variable {Y : Type*} [MeasurableSpace Y]

theorem sb_zero (P : Measure Y) [IsProbabilityMeasure P] {n k : ℕ} (hk : k ≤ n) {A : Fin k → Set Y}
    (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi fun _ : Fin n => P) {w | ∀ i : Fin k, w (i.castLE hk) ∉ A i}
      ≤ ENNReal.ofReal (Real.exp (-∑ i, P.real (A i))) := by
  have e : {w : Fin n → Y | ∀ i : Fin k, w (i.castLE hk) ∉ A i}
      = Set.univ.pi fun j : Fin n => if hj : j.1 < k then (A ⟨j.1, hj⟩)ᶜ else Set.univ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hw j
      by_cases hj : j.1 < k
      · simpa [hj] using hw ⟨j.1, hj⟩
      · simp [hj]
    · intro hw i
      simpa using hw (i.castLE hk)
  rw [e, Measure.pi_pi]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Fin.prod_univ_add]
  have a1 : ∀ i : Fin k, P (if hj : (Fin.castAdd m i).1 < k then (A ⟨(Fin.castAdd m i).1, hj⟩)ᶜ else Set.univ)
      = P (A i)ᶜ := fun i => by simp
  have a2 : ∀ i : Fin m, P (if hj : (Fin.natAdd k i).1 < k then (A ⟨(Fin.natAdd k i).1, hj⟩)ᶜ else Set.univ)
      = 1 := fun i => by simp
  simp_rw [a1, a2]
  rw [Finset.prod_const_one, mul_one, ← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [prob_compl_eq_one_sub (hA i), ← ofReal_measureReal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (Real.one_sub_le_exp_neg _)

theorem sb_some (P : Measure Y) [IsProbabilityMeasure P] {n k : ℕ} (hk : k ≤ n) {A : Fin k → Set Y}
    (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.pi fun _ : Fin n => P) {w | ∃ i : Fin k, w (i.castLE hk) ∈ A i} ≤ ∑ i, P (A i) := by
  have e : {w : Fin n → Y | ∃ i : Fin k, w (i.castLE hk) ∈ A i} = ⋃ i : Fin k, (fun w : Fin n → Y => w (i.castLE hk)) ⁻¹' A i := by
    ext w; simp
  rw [e]
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ((measurePreserving_eval (fun _ : Fin n => P) (i.castLE hk)).measure_preimage (hA i).nullMeasurableSet).le

end zero

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem sb_law_apply (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) {A : Set (𝒳 × Path T)}
    (hA : MeasurableSet A) :
    law μ p π A = ∫⁻ x, ∑ w, ENNReal.ofReal (mass (p.tab x) (π.tab x) w) * A.indicator 1 (x, w) ∂μ := by
  rw [law_eq, ← lintegral_dens μ (fun w => (p.mass_meas π w).ennreal_ofReal) (measurable_one.indicator hA),
    lintegral_indicator_one hA]

theorem sb_law_null (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) {A : Set (𝒳 × Path T)}
    (hA : MeasurableSet A) :
    law μ p π A = 0 ↔ ∀ᵐ x ∂μ, ∀ w, (x, w) ∈ A → mass (p.tab x) (π.tab x) w = 0 := by
  have mi : ∀ w, Measurable fun x => A.indicator (1 : 𝒳 × Path T → ℝ≥0∞) (x, w) := fun w =>
    (measurable_one.indicator hA).comp (measurable_id.prodMk measurable_const)
  have mt : Measurable fun x => ∑ w, ENNReal.ofReal (mass (p.tab x) (π.tab x) w) * A.indicator (1 : 𝒳 × Path T → ℝ≥0∞) (x, w) :=
    Finset.measurable_fun_sum _ fun w _ => (p.mass_meas π w).ennreal_ofReal.mul (mi w)
  rw [sb_law_apply μ p π hA, lintegral_eq_zero_iff mt]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h] with x hx w hw
    have h1 : ∑ w, ENNReal.ofReal (mass (p.tab x) (π.tab x) w) * A.indicator 1 (x, w) = 0 := hx
    have h2 := (Finset.sum_eq_zero_iff.1 h1) w (Finset.mem_univ _)
    rw [Set.indicator_of_mem hw, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at h2
    exact le_antisymm h2 (mass_nonneg (p.rows x) (π.rows x) w)
  · filter_upwards [h] with x hx
    change ∑ w, ENNReal.ofReal (mass (p.tab x) (π.tab x) w) * A.indicator 1 (x, w) = 0
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : (x, w) ∈ A
    · rw [hx w hw, ENNReal.ofReal_zero, zero_mul]
    · rw [Set.indicator_of_notMem hw, mul_zero]

def sbD (π : Pol 𝒳 T) (y : 𝒳 × Path T) : ℝ := fac true T (π.tab y.1) y.2

theorem sbD_meas (π : Pol 𝒳 T) : Measurable (sbD π) :=
  meas_uncurry (f := fun x w => fac true T (π.tab x) w) fun w => (fac_meas true T w).comp π.meas
theorem sbD_nonneg (π : Pol 𝒳 T) (y : 𝒳 × Path T) : 0 ≤ sbD π y := fac_nonneg _ _ _ (π.rows _) _
theorem sbD_le_one (π : Pol 𝒳 T) (y : 𝒳 × Path T) : sbD π y ≤ 1 := fac_le_one _ _ _ (π.rows _) _

def sbR (π γ : Pol 𝒳 T) (y : 𝒳 × Path T) : ℝ := max (sbD π y - sbD γ y) 0 / sbD π y

theorem sbR_meas (π γ : Pol 𝒳 T) : Measurable (sbR π γ) :=
  (((sbD_meas π).sub (sbD_meas γ)).max measurable_const).div (sbD_meas π)

theorem sbR_mem (π γ : Pol 𝒳 T) (y : 𝒳 × Path T) : sbR π γ y ∈ Set.Icc (0:ℝ) 1 := by
  have h1 := sbD_nonneg π y
  have h2 := sbD_nonneg γ y
  refine ⟨div_nonneg (le_max_right _ _) h1, div_le_one_of_le₀ (max_le (by linarith) h1) h1⟩

theorem sbR_cut (π γ : Pol 𝒳 T) (y : 𝒳 × Path T) : sbD π y * (1 - sbR π γ y) = min (sbD π y) (sbD γ y) := by
  have h1 := sbD_nonneg π y
  have h2 := sbD_nonneg γ y
  unfold sbR
  rcases h1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, min_eq_left h2]
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ h0.ne']
    rcases le_total (sbD π y) (sbD γ y) with h | h
    · rw [max_eq_right (by linarith), min_eq_left h, sub_zero]
    · rw [max_eq_left (by linarith), min_eq_right h]; ring

theorem sb_lawprob {s : Start 𝒳} (hs : ∀ ν, s = .generated ν → IsProbabilityMeasure ν) (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (s.law μ) := by
  cases s with
  | generated ν => exact hs ν rfl
  | recorded => change IsProbabilityMeasure μ; infer_instance

theorem sb_small (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) {ε : ℝ} (ε0 : 0 ≤ ε) :
    law μ p π {y | sbD π y < ε} ≤ ENNReal.ofReal (Fintype.card (Path T) * ε) := by
  rw [sb_law_apply μ p π (measurableSet_lt (sbD_meas π) measurable_const)]
  calc _ ≤ ∫⁻ _x, ENNReal.ofReal (Fintype.card (Path T) * ε) ∂μ := by
        refine lintegral_mono fun x => ?_
        calc ∑ w, ENNReal.ofReal (mass (p.tab x) (π.tab x) w) * ({y | sbD π y < ε} : Set (𝒳 × Path T)).indicator 1 (x, w)
            ≤ ∑ _w : Path T, ENNReal.ofReal ε := by
              refine Finset.sum_le_sum fun w _ => ?_
              by_cases h : (x, w) ∈ ({y | sbD π y < ε} : Set (𝒳 × Path T))
              · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
                refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_of_lt h))
                exact mul_le_of_le_one_left (fac_nonneg _ _ _ (π.rows x) w) (fac_le_one _ _ _ (p.rows x) w)
              · rw [Set.indicator_of_notMem h, mul_zero]; exact zero_le
          _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end Full
