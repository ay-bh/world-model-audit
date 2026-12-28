import Full.Appendix.RatesLowerRates

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def rl_toRun {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree} {n : ℕ} (𝒜 : Audit (𝒳 × Path T) Unit n 0) : RunAudit 𝒳 T n 0 where
  Seed := 𝒜.Seed
  mSeed := inferInstance
  ζ := 𝒜.ζ
  prob := inferInstance
  ask _ h _ := absurd h (Nat.not_lt_zero _)
  ask_meas _ h := absurd h (Nat.not_lt_zero _)
  out q := 𝒜.rep (q.1, q.2.1)
  out_meas := 𝒜.rep_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

theorem rl_toRun_pr {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree} {n : ℕ} (𝒜 : Audit (𝒳 × Path T) Unit n 0) (μ : Measure 𝒳) (p : Dyn 𝒳 T)
    (π : Pol 𝒳 T) (E : Set ℝ) : (rl_toRun 𝒜).pr μ p π E = 𝒜.pr (law μ p π) (fun _ => ()) E := rfl

theorem rl_map_density {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (ν : Measure Y) {φ : Y → Z} (mφ : Measurable φ)
    {g : Z → ℝ≥0∞} (mg : Measurable g) : (ν.withDensity fun y => g (φ y)).map φ = (ν.map φ).withDensity g := by
  ext E hE
  rw [Measure.map_apply mφ hE, withDensity_apply _ (mφ hE), withDensity_apply _ hE, setLIntegral_map hE mg mφ]

theorem rl_prop_map {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree} (π : Pol 𝒳 T) :
    Measurable fun y : 𝒳 × Path T => (y, fac true T (π.tab y.1) y.2) :=
  measurable_id.prodMk (meas_uncurry fun w => (fac_meas true T w).comp π.meas)

theorem rl_prop_param {T : Tree} {s : Start unitInterval} (hs : s = .generated unif ∨ s = .recorded)
    {q p : Dyn unitInterval T} {π : Pol unitInterval T} (hq : Homog q) (hp : Homog p) (hπ : Homog π) (posp : Pos p π)
    {α β : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) (hβ : 0 < β) (hβ' : β ≤ 1/4) (V0 : 0 < V s q unif p π) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (1 / Real.sqrt n) ≤ short (fun θ : World unitInterval T => propLaw θ.1.1 θ.2.1 θ.2.2)
      (fun θ => V s q θ.1.1 θ.2.1 θ.2.2) (⟨unif, inferInstance⟩, p, π) α β n := by
  obtain ⟨q₀, p₀, π₀, eq, ep, eπ, rq, rp, rπ, pp⟩ := rl_const hq hp hπ posp
  let B := ∑ w, (mass q₀ π₀ w - mass p₀ π₀ w) ^ 2 / mass p₀ π₀ w
  have B0 : 0 ≤ B := Finset.sum_nonneg fun w _ => div_nonneg (sq_nonneg _) (pp w).le
  refine ⟨1 / (2 * (B + 1)) * V s q unif p π, by positivity, fun n hn => ?_⟩
  refine rl_param hs eq ep eπ rq rp V0 (fun θ : World unitInterval T => propLaw θ.1.1 θ.2.1 θ.2.2)
    (fun θ => by have := θ.1.2; unfold propLaw; infer_instance) B0
    (fun η h0 h1 p' hp' => ?_) hα.le hα' hβ.le hβ' hn
  obtain ⟨ℓ, mℓ, ℓ0, hd, i2, h2⟩ := rl_param_fin (z₀ := mass p₀ π₀) (z' := mass (rl_alt η p₀ q₀) π₀) (fun w => (pp w).le) (mass_sum T _ _ rp rπ)
    (rl_ratio_nonneg rq rp rπ pp h0.le h1) (fun w => (rl_ratio_mul rq rp rπ pp η w).symm) (rl_ratio_sq rq rp rπ pp h0.le h1).le
  have e1 : law unif p' π = dens unif fun _ y => ENNReal.ofReal (mass (rl_alt η p₀ q₀) π₀ y) := by rw [law_eq]; simp only [hp', eπ]
  have e2 : law unif p π = dens unif fun _ y => ENNReal.ofReal (mass p₀ π₀ y) := by rw [law_eq]; simp only [ep, eπ]
  rw [← e1, ← e2] at hd
  rw [← e2] at i2 h2
  have mφ := rl_prop_map π
  have m2 : Measurable fun y : (unitInterval × Path T) × ℝ => ℓ y.1 ^ 2 := (mℓ.comp measurable_fst).pow_const 2
  refine ⟨fun y => ℓ y.1, mℓ.comp measurable_fst, fun y => ℓ0 _, ?_, ?_, ?_⟩
  · change (law unif p' π).map _ = ((law unif p π).map _).withDensity _
    rw [hd]
    exact rl_map_density (law unif p π) mφ (g := fun y => ENNReal.ofReal (ℓ y.1)) (mℓ.comp measurable_fst).ennreal_ofReal
  · change Integrable _ ((law unif p π).map _)
    rw [integrable_map_measure m2.aestronglyMeasurable mφ.aemeasurable]; exact i2
  · change ∫ y, _ ∂((law unif p π).map _) ≤ _
    rw [integral_map mφ.aemeasurable m2.aestronglyMeasurable]; exact h2

section final
variable (T : Tree) (s : Start unitInterval) (hs : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (hq : Homog q) (hp : Homog p) (hπ : Homog π)
    (posq : Pos q π) (posp : Pos p π)
    (nt : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (hα : 0 < α) (hα' : α ≤ 1/4) (hβ : 0 < β) (hβ' : β ≤ 1/4)

include hs hq hp hπ posq posp nt hα hα' hβ hβ'

set_option linter.unusedSectionVars false in

theorem rl_run (gap : B₀ s q unif p π < V s q unif p π) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * 1 ≤ short (fun θ : World unitInterval T => law θ.1.1 θ.2.1 θ.2.2) (fun θ => V s q θ.1.1 θ.2.1 θ.2.2)
      (⟨unif, inferInstance⟩, p, π) α β n := by
  refine ⟨V s q unif p π - B₀ s q unif p π, sub_pos.2 gap, fun n _ => ?_⟩
  have at' : s.Atomless unif := by
    rcases hs with rfl | rfl
    · exact ⟨inferInstance, unif_atomless⟩
    · exact unif_atomless
  refine le_short (fun θ => by have := θ.1.2; infer_instance) (fun θ => tv_nonneg _ _) hβ.le fun e _ hn => ?_
  obtain ⟨𝒜, h1, h2⟩ := hn
  by_contra hc
  push Not at hc
  have low : B₀ s q unif p π < V s q unif p π - e := by linarith
  have hon : Honest s q α (rl_toRun 𝒜) := fun μ hμ p' π' => h1 (⟨μ, hμ⟩, p', π')
  have h3 := ordinaryLimit unitInterval T s q unif at' p π α n (rl_toRun 𝒜) hon
  have h4 : 𝒜.pr (law unif p π) (fun _ => ()) {l | V s q unif p π - e ≤ l} ≤ (rl_toRun 𝒜).pr unif p π {l | B₀ s q unif p π < l} := by
    rw [rl_toRun_pr]
    refine measure_mono fun y hy => ?_
    have hy' : V s q unif p π - e ≤ _ := hy
    exact low.trans_le hy'
  have h5 := (h2.trans h4).trans h3
  rw [ENNReal.ofReal_le_ofReal_iff hα.le] at h5
  linarith

theorem rl_agree (gap : B₀ s q unif p π < V s q unif p π) (H : ℕ) (hH : 1 ≤ H) (hv : ∀ w, visits true T w ≤ H) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * quart n ≤ short (fun θ : World unitInterval T => agreeLaw H θ.1.1 θ.2.1 θ.2.2) (fun θ => V s q θ.1.1 θ.2.1 θ.2.2)
      (⟨unif, inferInstance⟩, p, π) α β n :=
  rl_agree_tilt hs hq hp hπ posq posp nt hα hα' hβ hβ' gap H hH hv

theorem rl_acts (gap : B₀ s q unif p π < V s q unif p π) : ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    c * (1 / Real.sqrt n + 1 / Real.sqrt m * quart n)
      ≤ short (fun θ : World unitInterval T => augLaw (acts m) θ.1.1 θ.2.1 θ.2.2 θ.2.1) (fun θ => V s q θ.1.1 θ.2.1 θ.2.2)
        (⟨unif, inferInstance⟩, p, π) α β n := by
  obtain ⟨c₁, p1, h1⟩ := rl_acts_param hs hq hp hπ posp hα hα' hβ hβ' (lt_of_le_of_lt (rl_B_nonneg hs q p π) gap)
  obtain ⟨c₂, p2, h2⟩ := rl_acts_tilt hs hq hp hπ posq posp nt hα hα' hβ hβ' gap
  refine ⟨min c₁ c₂ / 2, half_pos (lt_min p1 p2), fun n m hn hm => ?_⟩
  have a1 := h1 n m hn
  have a2 := h2 n m hn hm
  have u0 := (rl_quart hn).1
  have b1 := (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (show 0 ≤ 1 / Real.sqrt n by positivity)).trans a1
  have b2 := (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (show 0 ≤ 1 / Real.sqrt m * quart n by positivity)).trans a2
  linarith

theorem rl_pair : B₀ s q unif p π < V s q unif p π → ∀ b : ℕ, 2 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (match s with | .recorded => 1 / Real.sqrt n | .generated _ => quart n)
      ≤ short (fun θ : World unitInterval T => runsLaw b θ.1.1 θ.2.1 θ.2.2) (fun θ => V s q θ.1.1 θ.2.1 θ.2.2)
        (⟨unif, inferInstance⟩, p, π) α β n := by
  intro gap b hb
  have V0 := lt_of_le_of_lt (rl_B_nonneg hs q p π) gap
  rcases hs with rfl | rfl
  · exact rl_runs_tilt hq hp hπ posq posp nt hα hα' hβ hβ' gap b (by omega)
  · exact rl_runs_param (Or.inr rfl) hq hp hπ posp hα hα' hβ hβ' V0 b

set_option linter.unusedSectionVars false in

theorem rl_prop (gap : B₀ s q unif p π < V s q unif p π) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (1 / Real.sqrt n) ≤ short (fun θ : World unitInterval T => propLaw θ.1.1 θ.2.1 θ.2.2) (fun θ => V s q θ.1.1 θ.2.1 θ.2.2)
      (⟨unif, inferInstance⟩, p, π) α β n :=
  rl_prop_param hs hq hp hπ posp hα hα' hβ hβ' (lt_of_le_of_lt (rl_B_nonneg hs q p π) gap)

set_option linter.unusedSectionVars false in

theorem rl_tie (_ : V s q unif p π = B₀ s q unif p π) (V0 : 0 < V s q unif p π) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (1 / Real.sqrt n) ≤ short (fun θ : World unitInterval T => law θ.1.1 θ.2.1 θ.2.2) (fun θ => V s q θ.1.1 θ.2.1 θ.2.2)
      (⟨unif, inferInstance⟩, p, π) α β n :=
  rl_law_param hs hq hp hπ posp hα hα' hβ hβ' V0

end final
end Full
