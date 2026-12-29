import Full.Appendix.SupportCertG
import Full.Appendix.SupportLow3
import Full.MainRates

/-! How the support of the trajectory law affects the local rate. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem sb_cert [StandardBorelSpace 𝒳] {s : Start 𝒳} (hs : s.Prob) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (γ : Pol 𝒳 T) :
    ∃ S : Set (𝒳 × Path T), MeasurableSet S ∧ law μ p γ Sᶜ = 0 ∧
      ∀ (μ' : Measure 𝒳) [IsProbabilityMeasure μ'] (p' : Dyn 𝒳 T) (π : Pol 𝒳 T),
        Hγ s q μ p γ - ∫ y, sbX S π γ y ∂(law μ' p' π) ≤ V s q μ' p' π := by
  cases s with
  | generated ν => haveI := hs ν rfl; exact sb_cert_generated ν q μ p γ
  | recorded => exact sb_cert_recorded q μ p γ

theorem sb_fast [StandardBorelSpace 𝒳] {s : Start 𝒳} (hs : s.Prob) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (γ : Pol 𝒳 T)
    (h : V s q μ p γ = Hγ s q μ p γ) {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → ∀ hk : k ≤ n, CodeRule sbQ s q α β (C * (1 / k)) n k hk μ p γ := by
  obtain ⟨S, mS, full, cert⟩ := sb_cert hs q μ p γ
  have av : ∀ n : ℕ, 1 ≤ n → ∀ w : Fin n → 𝒳 × Path T, sbAvg (fun _ => Hγ s q μ p γ) w = Hγ s q μ p γ := fun n hn w => by
    have : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    unfold sbAvg; simp; field_simp
  obtain ⟨C, C0, hC⟩ := sb_rule hs q μ p γ mS (φ := fun _ => Hγ s q μ p γ) measurable_const
    (fun μ' _ p' π' => by simpa using cert μ' p' π') (by simp [h]) full hα hα1 hβ hβ1 (dev := fun _ => 0) (dev' := fun _ => 0)
    (fun n hn P _ => by
      have : {w : Fin n → 𝒳 × Path T | ∫ _y, Hγ s q μ p γ ∂P + 0 < sbAvg (fun _ => Hγ s q μ p γ) w} = ∅ :=
        Set.eq_empty_of_forall_notMem fun w hw => by
          have hw' : ∫ _y, Hγ s q μ p γ ∂P + 0 < sbAvg (fun _ => Hγ s q μ p γ) w := hw
          rw [av n hn w] at hw'; simp at hw'
      exact ((congrArg _ this).trans measure_empty).le.trans zero_le)
    (fun n hn P _ => by
      have : {w : Fin n → 𝒳 × Path T | sbAvg (fun _ => Hγ s q μ p γ) w < ∫ _y, Hγ s q μ p γ ∂P - 0} = ∅ :=
        Set.eq_empty_of_forall_notMem fun w hw => by
          have hw' : sbAvg (fun _ => Hγ s q μ p γ) w < ∫ _y, Hγ s q μ p γ ∂P - 0 := hw
          rw [av n hn w] at hw'; simp at hw'
      exact ((congrArg _ this).trans measure_empty).le.trans zero_le)
    (fun n _ => by simp)
  exact ⟨C, C0, fun n k k1 hk => by simpa using hC n k k1 hk⟩

def sbAudit {Q : (k : ℕ) → Fin k → ℝ → Bool} (hQ : ∀ k i, Measurable (Q k i)) {n k : ℕ} (hk : k ≤ n)
    {L : (Fin n → 𝒳 × Path T) × (Fin k → Bool) → ℝ} (mL : Measurable L) : RunAudit 𝒳 T n k where
  Seed := Unit
  mSeed := inferInstance
  ζ := Measure.dirac ()
  prob := inferInstance
  ask j hj _ := ⟨j, hj.trans_le hk⟩
  ask_meas _ _ := measurable_const
  out q := L (q.2.1, fun i => Q k i (fac true T (q.2.2 i) (q.2.1 (i.castLE hk)).2))
  out_meas := by
    refine mL.comp ((measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun i => (hQ k i).comp ?_))
    have h1 : Measurable fun q : Unit × (Fin n → 𝒳 × Path T) × (Fin k → Tab T) => q.2.2 i :=
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have h2 : Measurable fun q : Unit × (Fin n → 𝒳 × Path T) × (Fin k → Tab T) => (q.2.1 (i.castLE hk)).2 :=
      measurable_snd.comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
    have h3 : Measurable fun y : Tab T × Path T => fac true T y.1 y.2 := meas_uncurry fun w => fac_meas true T w
    exact h3.comp (h1.prodMk h2)

theorem sbAudit_pr {Q : (k : ℕ) → Fin k → ℝ → Bool} (hQ : ∀ k i, Measurable (Q k i)) {n k : ℕ} (hk : k ≤ n)
    {L : (Fin n → 𝒳 × Path T) × (Fin k → Bool) → ℝ} (mL : Measurable L) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (E : Set ℝ) :
    (sbAudit hQ hk mL).pr μ p π E = (Measure.pi fun _ : Fin n => law μ p π)
      {w | L (w, fun i => Q k i (fac true T (π.tab (w (i.castLE hk)).1) (w (i.castLE hk)).2)) ∈ E} := by
  let 𝒞 := sbAudit hQ hk mL
  have e : ∀ y : 𝒞.Seed × (Fin n → 𝒳 × Path T), 𝒞.run y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i))
      = L (y.2, fun i => Q k i (fac true T (π.tab (y.2 (i.castLE hk)).1) (y.2 (i.castLE hk)).2)) := by
    intro y
    refine congrArg L (Prod.ext rfl (funext fun i => ?_))
    have h1 := BitRule.fixed_replies 𝒞 (fun j hj => ⟨j, hj.trans_le hk⟩) (fun _ _ _ => rfl)
      y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i)) k le_rfl i
    change Q k i (fac true T (𝒞.replies y.1 y.2 _ k le_rfl i) (y.2 (i.castLE hk)).2) = _
    rw [h1]; rfl
  change (𝒞.ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) {y | 𝒞.run y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i)) ∈ E} = _
  simp_rw [e]
  have e2 : {y : 𝒞.Seed × (Fin n → 𝒳 × Path T) | L (y.2, fun i => Q k i (fac true T (π.tab (y.2 (i.castLE hk)).1) (y.2 (i.castLE hk)).2)) ∈ E}
      = Set.univ ×ˢ {w | L (w, fun i => Q k i (fac true T (π.tab (w (i.castLE hk)).1) (w (i.castLE hk)).2)) ∈ E} := by
    ext y; simp
  rw [e2, Measure.prod_prod, measure_univ, one_mul]

theorem sb_short {Q : (k : ℕ) → Fin k → ℝ → Bool} (hQ : ∀ k i, Measurable (Q k i)) {s : Start 𝒳} {q : Dyn 𝒳 T} {α β e : ℝ} (e0 : 0 ≤ e)
    {n k : ℕ} {hk : k ≤ n} {μ : Measure 𝒳} [IsProbabilityMeasure μ] {p : Dyn 𝒳 T} {π : Pol 𝒳 T} (h : CodeRule Q s q α β e n k hk μ p π) :
    shortfall .all (V s q) α β n k μ p π ≤ e := by
  obtain ⟨L, mL, h1, h2⟩ := h
  refine shortfall_le e0 (sbAudit hQ hk mL) (fun μ' _ p' π' _ => ?_) ?_
  · rw [sbAudit_pr]; exact h1 μ' p' π'
  · rw [sbAudit_pr]; exact h2

theorem theorem11 : Theorem11 := by
  refine ⟨sbQ, sbQ_meas, fun 𝒳 _ _ T s q μ _ hat p γ gap α β hα hα' hβ hβ' => ?_⟩
  have hs : s.Prob := by
    rintro ν rfl; exact hat.1
  have g0 : 0 < V s q μ p γ - B₀ s q μ p γ := sub_pos.2 gap
  have insp : ∀ n k : ℕ, 1 ≤ k → k ≤ n → (V s q μ p γ - B₀ s q μ p γ) / 2 * (1 / k) ≤ shortfall .all (V s q) α β n k μ p γ := fun n k hk hkn => by
    refine le_shortfall (fun μ p π => tv_nonneg _ _) hβ.le hkn fun e _ 𝒜 hon h => ?_
    exact inspect_lower (W := V s q) (𝒜 := 𝒜) hk (fun r r0 r1 =>
      budgetPower 𝒳 T s q μ hat p γ α n k 𝒜 (fun μ _ p π => hon μ p π trivial) r r0 r1) hα hα' hβ' h
  refine ⟨sb_H_le_V s q μ p γ, fun hlt => ?_, fun heq => ?_⟩
  · obtain ⟨c, c0, hc⟩ := sb_sample hs hlt hα hα' hβ.le hβ'
    obtain ⟨C, C0, hC⟩ := sb_upper hs q μ p γ hα (by linarith) hβ (by linarith)
    refine ⟨min c ((V s q μ p γ - B₀ s q μ p γ) / 2) / 2, C, by positivity, C0, fun n k hk hkn => ⟨⟨?_, ?_⟩, hC n k hk hkn⟩⟩
    · exact combine (hc n k (hk.trans hkn) hkn) (insp n k hk hkn)
    · exact sb_short sbQ_meas (mul_nonneg C0.le (rate_nonneg n k)) (hC n k hk hkn)
  · obtain ⟨C, C0, hC⟩ := sb_fast hs q μ p γ heq hα (by linarith) hβ (by linarith)
    refine ⟨(V s q μ p γ - B₀ s q μ p γ) / 2, C, by positivity, C0, fun n k hk hkn => ⟨⟨insp n k hk hkn, ?_⟩, hC n k hk hkn⟩⟩
    exact sb_short sbQ_meas (by positivity) (hC n k hk hkn)

end Full
