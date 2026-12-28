import Full.Appendix.SupportRule

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem sb_V_le_one {s : Start 𝒳} (hs : s.Prob) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    V s q μ p π ≤ 1 := by
  haveI := sb_lawprob hs μ
  exact tv_le_one _ _

theorem sb_zero_rule {s : Start 𝒳} (hs : s.Prob) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (γ : Pol 𝒳 T)
    {α β e : ℝ} (hβ : 0 ≤ β) (he : 1 ≤ e) {n k : ℕ} (hk : k ≤ n) : CodeRule sbQ s q α β e n k hk μ p γ := by
  refine ⟨fun _ => 0, measurable_const, fun μ' _ p' π' => ?_, ?_⟩
  · have : {w : Fin n → 𝒳 × Path T | V s q μ' p' π' < 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => absurd hw (not_lt.2 (tv_nonneg _ _))
    exact ((congrArg _ this).trans measure_empty).le.trans zero_le
  · have : {w : Fin n → 𝒳 × Path T | V s q μ p γ - e ≤ 0} = Set.univ := Set.eq_univ_of_forall fun w => by
      change V s q μ p γ - e ≤ 0; linarith [sb_V_le_one hs q μ p γ]
    refine le_trans ?_ ((congrArg _ this).trans measure_univ).ge
    rw [ENNReal.ofReal_le_one]; linarith

theorem sb_rule {s : Start 𝒳} (hs : s.Prob) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (γ : Pol 𝒳 T)
    {S : Set (𝒳 × Path T)} (hS : MeasurableSet S) {φ : 𝒳 × Path T → ℝ} (mφ : Measurable φ)
    (val : ∀ (μ' : Measure 𝒳) [IsProbabilityMeasure μ'] (p' : Dyn 𝒳 T) (π' : Pol 𝒳 T),
      ∫ y, φ y ∂(law μ' p' π') - ∫ y, sbX S π' γ y ∂(law μ' p' π') ≤ V s q μ' p' π')
    (tight : V s q μ p γ ≤ ∫ y, φ y ∂(law μ p γ)) (full : law μ p γ Sᶜ = 0)
    {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) {dev dev' : ℕ → ℝ}
    (up : ∀ n, 1 ≤ n → ∀ (P : Measure (𝒳 × Path T)) [IsProbabilityMeasure P],
      (Measure.pi fun _ : Fin n => P) {w | ∫ y, φ y ∂P + dev n < sbAvg φ w} ≤ ENNReal.ofReal (α / 2))
    (lo : ∀ n, 1 ≤ n → ∀ (P : Measure (𝒳 × Path T)) [IsProbabilityMeasure P],
      (Measure.pi fun _ : Fin n => P) {w | sbAvg φ w < ∫ y, φ y ∂P - dev' n} ≤ ENNReal.ofReal (β / 2))
    (dev0 : ∀ n, 1 ≤ n → 0 ≤ dev n + dev' n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → ∀ hk : k ≤ n,
      CodeRule sbQ s q α β (dev n + dev' n + C * (1 / k)) n k hk μ p γ := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, K = 13 * Real.log (2 / α) + 12 := ⟨_, rfl⟩
  have lg : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith)
  have K0 : 0 < K := by linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * Fintype.card (Path T) / β)
  let M : ℕ := max N 144
  refine ⟨K + M, by positivity, fun n k k1 hk => ?_⟩
  have kp : (0:ℝ) < k := by exact_mod_cast k1
  have n1 := k1.trans hk
  rcases lt_or_ge k M with hM | hM
  · refine sb_zero_rule hs q μ p γ hβ.le ?_ hk
    have h1 : (k:ℝ) ≤ M := by exact_mod_cast hM.le
    have h2 : 1 ≤ (K + M) * (1 / k) := by rw [mul_one_div, le_div_iff₀ kp]; linarith
    linarith [dev0 n n1]
  have k144 : 144 ≤ k := (le_max_right _ _).trans hM
  have kN : 2 * Fintype.card (Path T) / β ≤ (k:ℝ) := hN.trans (by exact_mod_cast (le_max_left _ _).trans hM)
  refine ⟨sbL S γ φ (dev n) K hk, sbL_meas hS γ mφ _ _ hk, fun μ' _ p' π' => ?_, ?_⟩
  ·
    let P := law μ' p' π'
    let Λ := ∑ i, P.real (sbA S γ π' k i)
    let E1 : Set (Fin n → 𝒳 × Path T) := {w | ∫ y, φ y ∂P + dev n < sbAvg φ w}
    let E2 : Set (Fin n → 𝒳 × Path T) := {w | Real.log (2 / α) < Λ ∧ ∀ i : Fin k, w (i.castLE hk) ∉ sbA S γ π' k i}
    have h2 : (Measure.pi fun _ : Fin n => P) E2 ≤ ENNReal.ofReal (α / 2) := by
      by_cases hΛ : Real.log (2 / α) < Λ
      · have : E2 ⊆ {w | ∀ i : Fin k, w (i.castLE hk) ∉ sbA S γ π' k i} := fun w hw => hw.2
        refine (measure_mono this).trans ((sb_zero P hk (sbA_meas hS γ π' k)).trans (ENNReal.ofReal_le_ofReal ?_))
        calc Real.exp (-Λ) ≤ Real.exp (-Real.log (2 / α)) := Real.exp_le_exp.2 (by linarith)
          _ = α / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      · have : E2 = ∅ := Set.eq_empty_of_forall_notMem fun w hw => hΛ hw.1
        rw [this, measure_empty]; exact zero_le
    have cover : {w | V s q μ' p' π' < sbL S γ φ (dev n) K hk (w, fun i => sbQ k i (sbD π' (w (i.castLE hk))))} ⊆ E1 ∪ E2 := by
      intro w hw
      by_contra hc
      rw [Set.mem_union, not_or] at hc
      have c1 : ¬ (∫ y, φ y ∂P + dev n < sbAvg φ w) := hc.1
      have c2 : ¬ (Real.log (2 / α) < Λ ∧ ∀ i : Fin k, w (i.castLE hk) ∉ sbA S γ π' k i) := hc.2
      have hw' : V s q μ' p' π' < sbL S γ φ (dev n) K hk (w, fun i => sbQ k i (sbD π' (w (i.castLE hk)))) := hw
      have v0 : 0 ≤ V s q μ' p' π' := tv_nonneg _ _
      unfold sbL at hw'
      split_ifs at hw' with hF
      · exact absurd hw' (not_lt.2 v0)
      · have nf : ∀ i : Fin k, w (i.castLE hk) ∉ sbA S γ π' k i := fun i hi => hF ⟨i, hi⟩
        have hΛ : Λ ≤ Real.log (2 / α) := not_lt.1 fun h => c2 ⟨h, nf⟩
        have b1 := val μ' p' π'
        have b2 := sbX_mean hS π' γ k144 P
        have b3 : (13 * Λ + 12) / k ≤ K / k := div_le_div_of_nonneg_right (by linarith) kp.le
        rcases lt_max_iff.1 hw' with h | h
        · exact absurd h (not_lt.2 v0)
        · have b4 : sbAvg φ w ≤ ∫ y, φ y ∂P + dev n := not_lt.1 c1
          have b5 : ∫ y, sbX S π' γ y ∂P ≤ K / k := b2.trans b3
          change V s q μ' p' π' < sbAvg φ w - dev n - K / k at h
          change ∫ y, φ y ∂P - ∫ y, sbX S π' γ y ∂P ≤ _ at b1
          linarith
    refine (measure_mono cover).trans ((measure_union_le _ _).trans ((add_le_add (up n n1 P) h2).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  ·
    let P := law μ p γ
    let E1 : Set (Fin n → 𝒳 × Path T) := {w | sbAvg φ w < ∫ y, φ y ∂P - dev' n}
    let E2 : Set (Fin n → 𝒳 × Path T) := {w | ∃ i : Fin k, w (i.castLE hk) ∈ sbA S γ γ k i}
    have each : ∀ i, P (sbA S γ γ k i) ≤ ENNReal.ofReal (β / 2 / k) := fun i => by
      have sub : sbA S γ γ k i ⊆ Sᶜ ∪ {y | sbD γ y < 1 / (k:ℝ) ^ 2} := by
        rintro y (h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd rfl h
      refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
      rw [full, zero_add]
      refine (sb_small μ p γ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_iff₀ hβ] at kN
      rw [mul_one_div, div_le_div_iff₀ (by positivity) kp]
      nlinarith
    have h2 : (Measure.pi fun _ : Fin n => P) E2 ≤ ENNReal.ofReal (β / 2) := by
      refine (sb_some P hk (sbA_meas hS γ γ k)).trans ((Finset.sum_le_sum fun i _ => each i).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ kp.ne']
    have mE : MeasurableSet (E1 ∪ E2) := by
      refine (measurableSet_lt (sbAvg_meas mφ) measurable_const).union ?_
      have e : E2 = ⋃ i : Fin k, (fun w : Fin n → 𝒳 × Path T => w (i.castLE hk)) ⁻¹' sbA S γ γ k i := by ext w; simp [E2]
      rw [e]; exact .iUnion fun i => measurable_pi_apply _ (sbA_meas hS γ γ k i)
    have hU : (Measure.pi fun _ : Fin n => P) (E1 ∪ E2) ≤ ENNReal.ofReal β := by
      refine (measure_union_le _ _).trans ((add_le_add (lo n n1 P) h2).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have h1 : ENNReal.ofReal (1 - β) ≤ (Measure.pi fun _ : Fin n => P) (E1 ∪ E2)ᶜ := by
      rw [prob_compl_eq_one_sub mE, ENNReal.ofReal_sub _ hβ.le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left hU _
    refine h1.trans (measure_mono fun w hw => ?_)
    have hw' : ¬ (w ∈ E1 ∨ w ∈ E2) := hw
    rw [not_or] at hw'
    have a1 : ∫ y, φ y ∂P - dev' n ≤ sbAvg φ w := not_lt.1 hw'.1
    have a2 : ¬ ∃ i : Fin k, (w (i.castLE hk), sbQ k i (sbD γ (w (i.castLE hk)))) ∈ sbF S γ k i := hw'.2
    change V s q μ p γ - (dev n + dev' n + (K + M) * (1 / k)) ≤ sbL S γ φ (dev n) K hk (w, fun i => sbQ k i (sbD γ (w (i.castLE hk))))
    unfold sbL
    rw [ite_eq_right a2]
    refine le_trans ?_ (le_max_right _ _)
    have a3 : K / k ≤ (K + M) * (1 / k) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]) kp.le
    change V s q μ p γ - _ ≤ sbAvg φ w - dev n - K / k
    linarith

end Full
