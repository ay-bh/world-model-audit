import Full.Appendix.SupportLow

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem sb_trunc {s : Start 𝒳} (hs : s.Prob) {q : Dyn 𝒳 T} {μ : Measure 𝒳} [IsProbabilityMeasure μ] {p : Dyn 𝒳 T} {γ : Pol 𝒳 T} {v : ℝ}
    (h : Hγ s q μ p γ < v) : ∃ (a : 𝒳 → ℝ) (p' : Dyn 𝒳 T) (K : ℝ), Measurable a ∧ (∀ x, 0 ≤ a x) ∧ 0 ≤ K ∧
      IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (a x)) ∧
      (∀ x w, a x * mass (p'.tab x) (γ.tab x) w ≤ K * mass (p.tab x) (γ.tab x) w) ∧
      V s q (μ.withDensity fun x => ENNReal.ofReal (a x)) p' γ < v := by
  obtain ⟨μ', _, p', hd, hv⟩ := sb_H_lt h
  obtain ⟨h1, h2⟩ := sb_ac_inv hd
  let r : 𝒳 → ℝ := fun x => (μ'.rnDeriv μ x).toReal
  have mr : Measurable r := (Measure.measurable_rnDeriv μ' μ).ennreal_toReal
  have r0 : ∀ x, 0 ≤ r x := fun x => ENNReal.toReal_nonneg
  have er : μ' = μ.withDensity fun x => ENNReal.ofReal (r x) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ' μ h1]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ' μ] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  let A : ℕ → Set 𝒳 := fun j => {x | r x ≤ j ∧ ∀ w, mass (p'.tab x) (γ.tab x) w ≤ j * mass (p.tab x) (γ.tab x) w}
  have mA : ∀ j, MeasurableSet (A j) := fun j => by
    have m1 : MeasurableSet {x | r x ≤ (j:ℝ)} := measurableSet_le mr measurable_const
    have m2 : MeasurableSet {x | ∀ w, mass (p'.tab x) (γ.tab x) w ≤ j * mass (p.tab x) (γ.tab x) w} := by
      have : {x | ∀ w, mass (p'.tab x) (γ.tab x) w ≤ j * mass (p.tab x) (γ.tab x) w}
          = ⋂ w, {x | mass (p'.tab x) (γ.tab x) w ≤ j * mass (p.tab x) (γ.tab x) w} := by ext x; simp
      rw [this]
      exact .iInter fun w => measurableSet_le (p'.mass_meas γ w) ((p.mass_meas γ w).const_mul _)
    exact m1.inter m2
  have mono : Monotone A := fun i j hij x hx => by
    have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact ⟨hx.1.trans hij', fun w => (hx.2 w).trans (mul_le_mul_of_nonneg_right hij' (mass_nonneg (p.rows x) (γ.rows x) w))⟩
  have full : μ' (⋃ j, A j) = 1 := by
    refine (prob_compl_eq_zero_iff (.iUnion mA)).1 (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [h2] with x hx
    have z0 := mass_nonneg (p.rows x) (γ.rows x)
    have z1 := mass_nonneg (p'.rows x) (γ.rows x)
    have t0 : ∀ w, 0 ≤ mass (p'.tab x) (γ.tab x) w / mass (p.tab x) (γ.tab x) w := fun w => div_nonneg (z1 w) (z0 w)
    obtain ⟨j, hj⟩ := exists_nat_ge (r x + ∑ w, mass (p'.tab x) (γ.tab x) w / mass (p.tab x) (γ.tab x) w)
    have s0 := Finset.sum_nonneg (s := Finset.univ) fun w _ => t0 w
    refine not_not.2 (Set.mem_iUnion.2 ⟨j, by linarith, fun w => ?_⟩)
    rcases (z0 w).eq_or_lt with h0 | h0
    · rw [hx w h0.symm, ← h0, mul_zero]
    · rw [← div_le_iff₀ h0]
      have := Finset.single_le_sum (f := fun w => mass (p'.tab x) (γ.tab x) w / mass (p.tab x) (γ.tab x) w) (fun w _ => t0 w) (Finset.mem_univ w)
      linarith [r0 x]
  have lim : Filter.Tendsto (fun j => μ'.real (A j)) Filter.atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := μ') mono
    rw [full] at this
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp this
  obtain ⟨j, hj⟩ := (lim.eventually (lt_mem_nhds (show 1 - min ((v - V s q μ' p' γ) / 3) (1/2) < 1 by
    have : 0 < min ((v - V s q μ' p' γ) / 3) (1/2) := lt_min (by linarith) (by norm_num)
    linarith))).exists
  have j1 : 1 - μ'.real (A j) < (v - V s q μ' p' γ) / 3 := by
    have := min_le_left ((v - V s q μ' p' γ) / 3) (1/2); linarith
  have j2 : 0 < μ'.real (A j) := by
    have := min_le_right ((v - V s q μ' p' γ) / 3) (1/2); linarith
  have j3 : μ' (A j) ≠ 0 := fun h0 => by rw [measureReal_def, h0] at j2; simp at j2
  obtain ⟨c, hc⟩ : ∃ c, c = μ'.real (A j) := ⟨_, rfl⟩
  rw [← hc] at j1 j2
  let a : 𝒳 → ℝ := fun x => c⁻¹ * (A j).indicator r x
  have ma : Measurable a := (mr.indicator (mA j)).const_mul _
  have a0 : ∀ x, 0 ≤ a x := fun x => mul_nonneg (by positivity) (Set.indicator_nonneg (fun x _ => r0 x) x)
  have ea : μ'[|A j] = μ.withDensity fun x => ENNReal.ofReal (a x) := by
    have e1 : (μ' (A j))⁻¹ = ENNReal.ofReal c⁻¹ := by
      rw [hc, measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos j3 (measure_ne_top _ _)), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have e2 : μ'.restrict (A j) = μ.withDensity ((A j).indicator fun x => ENNReal.ofReal (r x)) := by
      rw [withDensity_indicator (mA j)]
      conv_lhs => rw [er]
      exact restrict_withDensity (mA j) _
    rw [ProbabilityTheory.cond, e1, e2, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext x
    change ENNReal.ofReal c⁻¹ * (A j).indicator (fun x => ENNReal.ofReal (r x)) x = ENNReal.ofReal (c⁻¹ * (A j).indicator r x)
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    by_cases hx : x ∈ A j
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  have hp : IsProbabilityMeasure (μ'[|A j]) := cond_isProbabilityMeasure j3
  refine ⟨a, p', c⁻¹ * j * j, ma, a0, by positivity, ea ▸ hp, fun x w => ?_, ?_⟩
  · have m0 := mass_nonneg (p.rows x) (γ.rows x) w
    by_cases hx : x ∈ A j
    · simp only [a]
      rw [Set.indicator_of_mem hx]
      have h3 : r x * mass (p'.tab x) (γ.tab x) w ≤ j * (j * mass (p.tab x) (γ.tab x) w) :=
        mul_le_mul hx.1 (hx.2 w) (mass_nonneg (p'.rows x) (γ.rows x) w) (Nat.cast_nonneg _)
      calc _ = c⁻¹ * (r x * mass (p'.tab x) (γ.tab x) w) := by ring
        _ ≤ c⁻¹ * (j * (j * mass (p.tab x) (γ.tab x) w)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    · simp only [a]
      rw [Set.indicator_of_notMem hx, mul_zero, zero_mul]; positivity
  · rw [← ea]
    refine lt_of_le_of_lt (b := V s q μ' p' γ + 2 * (1 - c)) ?_ (by linarith)
    haveI := sb_lawprob hs μ'
    refine sb_tv_le _ _ fun E hE => ?_
    have k1 := sb_cond μ' p' γ (mA j) j3 hE
    have k2 := sb_abs_tv (law μ' p' γ) (law (s.law μ') q γ) hE
    have k3 : |(law (s.law (μ'[|A j])) q γ).real E - (law (s.law μ') q γ).real E| ≤ 1 - c := by
      cases s with
      | generated ν =>
        change |(law ν q γ).real E - (law ν q γ).real E| ≤ 1 - c
        rw [sub_self, abs_zero, hc]; linarith [measureReal_le_one (μ := μ') (s := A j)]
      | recorded => rw [hc]; exact sb_cond μ' q γ (mA j) j3 hE
    rw [← hc] at k1
    change |(law μ' p' γ).real E - (law (s.law μ') q γ).real E| ≤ V s q μ' p' γ at k2
    rw [abs_le] at k1 k2 k3 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

end Full
