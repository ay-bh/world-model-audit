import Full.Rates

/-! Optimal shortfall for trajectory error at positive homogeneous designs. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def ordAudit (𝒳 : Type) [MeasurableSpace 𝒳] (φ : Path T → ℝ) (α : ℝ) (n : ℕ) : RunAudit 𝒳 T n 0 where
  Seed := Unit
  mSeed := inferInstance
  ζ := Measure.dirac ()
  prob := inferInstance
  ask _ h _ := absurd h (Nat.not_lt_zero _)
  ask_meas _ h := absurd h (Nat.not_lt_zero _)
  out q := max 0 ((∑ i, φ (q.2.1 i).2) / n - Real.sqrt (1 / (α * n)))
  out_meas := by
    refine measurable_const.max (Measurable.sub_const (Measurable.div_const (Finset.measurable_fun_sum _ fun i _ => ?_) _) _)
    exact (measurable_of_countable φ).comp (measurable_snd.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))

theorem ordAudit_pr (φ : Path T → ℝ) (α : ℝ) (n : ℕ) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (E : Set ℝ) :
    (ordAudit 𝒳 φ α n).pr μ p π E
      = (Measure.pi fun _ : Fin n => law μ p π) {w | max 0 ((∑ i, φ (w i).2) / n - Real.sqrt (1 / (α * n))) ∈ E} := by
  let 𝒞 := ordAudit 𝒳 φ α n
  have e2 : {y : 𝒞.Seed × (Fin n → 𝒳 × Path T) | 𝒞.run y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i)) ∈ E}
      = Set.univ ×ˢ {w | max 0 ((∑ i, φ (w i).2) / n - Real.sqrt (1 / (α * n))) ∈ E} := by
    ext y; simp only [Set.mem_prod, Set.mem_univ, true_and]; exact Iff.rfl
  change (𝒞.ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) {y | 𝒞.run y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i)) ∈ E} = _
  rw [e2, Measure.prod_prod, measure_univ, one_mul]

theorem ord_upper {W : Target 𝒳 T} (W0 : ∀ μ p π, 0 ≤ W μ p π) {φ : Path T → ℝ} (hφ : ∀ w, |φ w| ≤ 1)
    (valid : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T), ∫ y, φ y.2 ∂(law μ p π) ≤ W μ p π)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {p : Dyn 𝒳 T} {π : Pol 𝒳 T} (tight : W μ p π ≤ ∫ y, φ y.2 ∂(law μ p π))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → shortfall .all W α β n 0 μ p π ≤ C * (1 / Real.sqrt n) := by
  refine ⟨Real.sqrt (1 / α) + Real.sqrt (1 / β), add_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)), fun n hn => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have mφ : Measurable fun y : 𝒳 × Path T => φ y.2 := (measurable_of_countable φ).comp measurable_snd
  have sq : ∀ a : ℝ, 0 < a → Real.sqrt (1 / (a * n)) = Real.sqrt (1 / a) * (1 / Real.sqrt n) := fun a ha => by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, ← Real.sqrt_mul (by positivity), Real.sqrt_one]
    congr 1; field_simp
  have ch : ∀ (μ' : Measure 𝒳) [IsProbabilityMeasure μ'] (p' : Dyn 𝒳 T) (π' : Pol 𝒳 T) (δ : ℝ), 0 < δ →
      (Measure.pi fun _ : Fin n => law μ' p' π') {w | Real.sqrt (1 / (δ * n)) ≤ |(∑ i, φ (w i).2) / n - ∫ y, φ y.2 ∂(law μ' p' π')|}
        ≤ ENNReal.ofReal δ := fun μ' _ p' π' δ hδ => by
    have h := cheb_avg (ι := Fin n) (law μ' p' π') mφ one_pos (fun y => hφ y.2) hδ
    simp only [one_mul, Fintype.card_fin] at h
    exact h
  refine shortfall_le (by positivity) (ordAudit 𝒳 φ α n) (fun μ' _ p' π' _ => ?_) ?_
  · rw [ordAudit_pr]
    refine (measure_mono fun w hw => ?_).trans (ch μ' p' π' α hα)
    have hw' : W μ' p' π' < max 0 ((∑ i, φ (w i).2) / n - Real.sqrt (1 / (α * n))) := hw
    change Real.sqrt (1 / (α * n)) ≤ |(∑ i, φ (w i).2) / n - ∫ y, φ y.2 ∂(law μ' p' π')|
    refine le_trans ?_ (le_abs_self _)
    rcases lt_max_iff.1 hw' with h | h
    · exact absurd h (not_lt.2 (W0 _ _ _))
    · linarith [valid μ' p' π']
  · rw [ordAudit_pr]
    set P := Measure.pi fun _ : Fin n => law μ p π
    let A : (Fin n → 𝒳 × Path T) → ℝ := fun w => (∑ i, φ (w i).2) / n
    have mA : Measurable A := (Finset.measurable_fun_sum _ fun i _ => mφ.comp (measurable_pi_apply i)).div_const _
    have mbad : MeasurableSet {w | Real.sqrt (1 / (β * n)) ≤ |A w - ∫ y, φ y.2 ∂(law μ p π)|} :=
      measurableSet_le measurable_const (measurable_abs.comp (mA.sub_const _))
    have h1 : ENNReal.ofReal (1 - β) ≤ P {w | Real.sqrt (1 / (β * n)) ≤ |A w - ∫ y, φ y.2 ∂(law μ p π)|}ᶜ := by
      rw [prob_compl_eq_one_sub mbad, ENNReal.ofReal_sub _ hβ.le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left (ch μ p π β hβ) _
    refine h1.trans (measure_mono fun w hw => ?_)
    have hw' : ¬ Real.sqrt (1 / (β * n)) ≤ |A w - ∫ y, φ y.2 ∂(law μ p π)| := hw
    push Not at hw'
    have h2 := (abs_lt.1 hw').1
    change W μ p π - (Real.sqrt (1 / α) + Real.sqrt (1 / β)) * (1 / Real.sqrt n) ≤ max 0 (A w - Real.sqrt (1 / (α * n)))
    refine le_trans ?_ (le_max_right _ _)
    rw [add_mul, ← sq α hα, ← sq β hβ]
    linarith

theorem best_score {s : Start unitInterval} (hs : s = .generated unif ∨ s = .recorded) {q p : Dyn unitInterval T} {π : Pol unitInterval T}
    (hq : Homog q) (hp : Homog p) (hπ : Homog π) (eq : V s q unif p π = B₀ s q unif p π) :
    ∃ φ : Path T → ℝ, (∀ w, |φ w| ≤ 1) ∧ (∀ (μ : Measure unitInterval) [IsProbabilityMeasure μ] (p' : Dyn unitInterval T)
      (π' : Pol unitInterval T), ∫ y, φ y.2 ∂(law μ p' π') ≤ V s q μ p' π') ∧ V s q unif p π ≤ ∫ y, φ y.2 ∂(law unif p π) := by
  obtain ⟨q₀, hq⟩ := hq
  obtain ⟨p₀, hp⟩ := hp
  obtain ⟨π₀, hπ⟩ := hπ
  have rp : Rows false T p₀ := hp 0 ▸ p.rows 0
  have rq : Rows false T q₀ := hq 0 ▸ q.rows 0
  have rπ : Rows true T π₀ := hπ 0 ▸ π.rows 0
  have z0 := mass_nonneg rp rπ
  have z1 := mass_sum T p₀ π₀ rp rπ
  rcases hs with rfl | rfl
  · obtain ⟨v, hv, dv⟩ := projv_dual (mass p₀ π₀) (fac false T q₀)
    have pm := price_mem rq fun w => mem_cube hv w
    have fb : ∀ w, |v w - price (fac false T q₀) v| ≤ 1 := fun w => by
      have := mem_cube hv w
      exact abs_le.2 ⟨by linarith [this.1, pm.2], by linarith [this.2, pm.1]⟩
    have mv : Measurable fun y : unitInterval × Path T => v y.2 := (measurable_of_countable v).comp measurable_snd
    have v01 : ∀ y : unitInterval × Path T, v y.2 ∈ Set.Icc (0:ℝ) 1 := fun y => mem_cube hv y.2
    refine ⟨fun w => v w - price (fac false T q₀) v, fb, fun μ _ p' π' => ?_, ?_⟩
    · have k1 := test_le_tv (law μ p' π') (law unif q π') mv v01
      have k2 : ∫ y, v y.2 ∂(law unif q π') ≤ price (fac false T q₀) v := by
        rw [int_law unif q π' mv fun y => unit_abs (v01 y)]
        have pt : ∀ x, ∑ w, mass (q.tab x) (π'.tab x) w * v w ≤ price (fac false T q₀) v := fun x => by
          rw [hq]; exact price_ctrl _ _ (π'.rows x)
        have := integral_mono_of_nonneg (μ := unif) (.of_forall fun x => Finset.sum_nonneg fun w _ =>
          mul_nonneg (mass_nonneg (q.rows x) (π'.rows x) w) (mem_cube hv w).1) (integrable_const (price (fac false T q₀) v)) (.of_forall pt)
        simpa using this
      have k3 : ∫ y, (v y.2 - price (fac false T q₀) v) ∂(law μ p' π') = ∫ y, v y.2 ∂(law μ p' π') - price (fac false T q₀) v := by
        rw [integral_sub (unit_int mv v01 _) (integrable_const _)]; simp
      rw [k3]
      exact (sub_le_sub_left k2 _).trans k1
    · rw [design_mean hp hπ fun w => v w - price (fac false T q₀) v]
      have k4 : V (.generated unif) q unif p π = projv (mass p₀ π₀) (fac false T q₀) := by
        rw [eq]
        change R .recorded q unif p π = _
        rw [R_recorded]
        simp_rw [hq, hp, hπ]; simp
      rw [k4, ← dv]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, z1, one_mul]
  · obtain ⟨v, hv, dv⟩ := envelope_dual (q := q₀) z0 z1
    have v01 : ∀ y, v y ∈ Set.Icc (0:ℝ) 1 := fun y => mem_cube hv y
    have fb : ∀ w, |score (fac false T q₀) v w| ≤ 1 := fun w => score_abs rq v01 w
    have mφ : Measurable fun y : unitInterval × Path T => score (fac false T q₀) v y.2 :=
      (measurable_of_countable (score (fac false T q₀) v)).comp measurable_snd
    refine ⟨score (fac false T q₀) v, fb, fun μ _ p' π' => ?_, ?_⟩
    · rw [int_law μ p' π' mφ fun y => fb y.2]
      refine le_trans ?_ (limitOrder unitInterval T q μ p' π').2.1
      have ie : Integrable (fun x => envelope (q.tab x) (mass (p'.tab x) (π'.tab x))) μ :=
        Integrable.of_bound (envelope_meas q p' π').aestronglyMeasurable 1 (.of_forall fun x => by
          rw [Real.norm_of_nonneg (envelope_nonneg _ _)]
          exact (envelope_le_ftv _ (p'.rows x) (π'.rows x)).trans (ftv_le_one _ (q.rows x) (p'.rows x) (π'.rows x)))
      refine integral_mono (Integrable.of_bound (Finset.measurable_fun_sum _ fun w _ => (p'.mass_meas π' w).mul_const _).aestronglyMeasurable 1
        (.of_forall fun x => ?_)) ie fun x => ?_
      · rw [Real.norm_eq_abs, ← mass_sum T _ _ (p'.rows x) (π'.rows x)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
        have m0 := mass_nonneg (p'.rows x) (π'.rows x) w
        rw [abs_mul, abs_of_nonneg m0]; exact mul_le_of_le_one_right m0 (fb w)
      · have := score_valid (q := q₀) (mass_nonneg (p'.rows x) (π'.rows x)) (mass_sum T _ _ (p'.rows x) (π'.rows x)) hv
        change _ ≤ envelope (q.tab x) _
        rw [hq]; exact this
    · rw [design_mean hp hπ (score (fac false T q₀) v), eq]
      change C q unif p π ≤ _
      unfold C
      simp_rw [hq, hp, hπ]
      simpa using dv

theorem mainRates : MainRates := by
  intro T s hs q p π hq hp hπ _ pos _ α β hα hα' hβ hβ'
  have hl : s.law unif = unif := by rcases hs with rfl | rfl <;> rfl
  have at' : s.Atomless unif := by
    rcases hs with rfl | rfl
    · exact ⟨inferInstance, unif_atomless⟩
    · exact unif_atomless
  have hν : ∀ ν, s = .generated ν → IsProbabilityMeasure ν := by
    rintro ν rfl
    rcases hs with h | h
    · injection h with h; rw [h]; infer_instance
    · cases h
  have B0 : 0 ≤ B₀ s q unif p π := by
    rcases hs with rfl | rfl
    · exact Real.iInf_nonneg fun ρ => tv_nonneg _ _
    · exact integral_nonneg fun x => envelope_nonneg _ _
  constructor
  · intro gap
    obtain ⟨c, c0, hc⟩ := tv_sample hl hq hp hπ pos hα hα' hβ.le hβ' (lt_of_le_of_lt B0 gap)
    obtain ⟨σ, h1, _⟩ := scheduledBits
    obtain ⟨C, C0, hC⟩ := bits_shortfall (h1 unitInterval T s hν q hq α hα) (μ := unif) (p := p) (π := π) ⟨hl, hp, hπ, pos⟩ hβ
    have g0 : 0 < V s q unif p π - B₀ s q unif p π := sub_pos.2 gap
    refine ⟨min c ((V s q unif p π - B₀ s q unif p π) / 2) / 2, C, by positivity, C0, fun n k hk hkn =>
      ⟨combine (hc n k (hk.trans hkn) hkn) ?_, hC n k hk hkn⟩⟩
    refine le_shortfall (fun μ p π => tv_nonneg _ _) hβ.le hkn fun e _ 𝒜 hon h => ?_
    exact inspect_lower (W := V s q) (𝒜 := 𝒜) hk (fun r r0 r1 =>
      budgetPower unitInterval T s q unif at' p π α n k 𝒜 (fun μ _ p π => hon μ p π trivial) r r0 r1) hα hα' hβ' h
  · intro eq V0
    obtain ⟨c, c0, hc⟩ := tv_sample hl hq hp hπ pos hα hα' hβ.le hβ' V0
    obtain ⟨φ, f1, f2, f3⟩ := best_score hs hq hp hπ eq
    obtain ⟨C, C0, hC⟩ := ord_upper (fun μ p π => tv_nonneg _ _) f1 f2 f3 hα hβ (by linarith)
    exact ⟨c, C, c0, C0, fun n hn => ⟨hc n 0 hn (Nat.zero_le _), hC n hn⟩⟩

end Full
