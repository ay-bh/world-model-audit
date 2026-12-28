import Full.Appendix.SupportLow2

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem sb_sample {s : Start 𝒳} (hs : s.Prob) {q : Dyn 𝒳 T} {μ : Measure 𝒳} [IsProbabilityMeasure μ] {p : Dyn 𝒳 T} {γ : Pol 𝒳 T}
    (h : Hγ s q μ p γ < V s q μ p γ) {α β : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4) :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 1 ≤ n → k ≤ n → c * (1 / Real.sqrt n) ≤ shortfall .all (V s q) α β n k μ p γ := by
  obtain ⟨a, p', K, ma, a0, K0, hp', bd, hv⟩ := sb_trunc hs h
  obtain ⟨μ', hμ'⟩ : ∃ μ', μ' = μ.withDensity fun x => ENNReal.ofReal (a x) := ⟨_, rfl⟩
  rw [← hμ'] at hp' hv
  obtain ⟨d, hd⟩ : ∃ d, d = V s q μ p γ - V s q μ' p' γ := ⟨_, rfl⟩
  have d0 : 0 < d := by linarith
  refine ⟨1 / (4 * ((K + 1) + 1)) * d, by positivity, fun n k hn hkn => ?_⟩
  obtain ⟨η0, η1, small⟩ := step_small (by linarith : 0 ≤ K + 1) hn
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (4 * ((K + 1) + 1)) * (1 / Real.sqrt n) := ⟨_, rfl⟩
  rw [← hε] at η0 η1 small
  have e1 : 0 ≤ 1 - ε := by linarith
  let b : 𝒳 → ℝ := fun x => ε * a x
  have mb : Measurable b := ma.const_mul _
  have b0 : ∀ x, 0 ≤ b x := fun x => mul_nonneg η0.le (a0 x)
  let u : 𝒳 → ℝ := fun _ => 1 - ε
  have mu : Measurable u := measurable_const
  let pε : Dyn 𝒳 T := sbMix mu mb (fun _ => e1) b0 p p'
  let με : Measure 𝒳 := μ.withDensity fun x => ENNReal.ofReal (u x + b x)
  have hμε : με = ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • μ' := by
    rw [hμ', ← withDensity_one (μ := μ), ← withDensity_smul' _ _ ENNReal.ofReal_ne_top, withDensity_one,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← withDensity_add_left ((measurable_one (α := ℝ≥0∞) (β := 𝒳)).const_smul _)]
    refine congrArg μ.withDensity (funext fun x => ?_)
    change ENNReal.ofReal (1 - ε + ε * a x) = ENNReal.ofReal (1 - ε) * 1 + ENNReal.ofReal ε * ENNReal.ofReal (a x)
    rw [mul_one, ← ENNReal.ofReal_mul η0.le, ← ENNReal.ofReal_add e1 (b0 x)]
  haveI hpε : IsProbabilityMeasure με := by
    constructor
    rw [hμε, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, ← ENNReal.ofReal_add e1 η0.le, sub_add_cancel, ENNReal.ofReal_one]
  have mixlaw : ∀ (r r' : Dyn 𝒳 T), dens μ (fun x w => ENNReal.ofReal ((1 - ε) * mass (r.tab x) (γ.tab x) w + ε * (a x * mass (r'.tab x) (γ.tab x) w)))
      = ENNReal.ofReal (1 - ε) • law μ r γ + ENNReal.ofReal ε • law μ' r' γ := fun r r' => by
    rw [sb_dens_add μ (fun w => r.mass_meas γ w) (fun x w => mass_nonneg (r.rows x) (γ.rows x) w)
      (fun x w => mul_nonneg (a0 x) (mass_nonneg (r'.rows x) (γ.rows x) w)) e1 η0.le, hμ', law_dens μ ma a0, law_eq]
  have elaw : law με pε γ = dens μ (fun x w => ENNReal.ofReal ((1 - ε) * mass (p.tab x) (γ.tab x) w + ε * (a x * mass (p'.tab x) (γ.tab x) w))) := by
    rw [sbMix_law mu mb (fun _ => e1) b0 p p' μ γ]
    simp only [u, b, mul_assoc]
  haveI := sb_lawprob hs μ
  haveI := sb_lawprob hs μ'

  have Vε : V s q με pε γ ≤ V s q μ p γ - ε * d := by
    have hQ : law (s.law με) q γ = ENNReal.ofReal (1 - ε) • law (s.law μ) q γ + ENNReal.ofReal ε • law (s.law μ') q γ := by
      cases s with
      | generated ν =>
        change law ν q γ = ENNReal.ofReal (1 - ε) • law ν q γ + ENNReal.ofReal ε • law ν q γ
        rw [← add_smul, ← ENNReal.ofReal_add e1 η0.le, sub_add_cancel, ENNReal.ofReal_one, one_smul]
      | recorded =>
        change law με q γ = ENNReal.ofReal (1 - ε) • law μ q γ + ENNReal.ofReal ε • law μ' q γ
        rw [← mixlaw q q, law_dens μ (s := fun x => u x + b x) (mu.add mb) fun x => add_nonneg e1 (b0 x)]
        congr 1; funext x w; congr 1; simp only [u, b]; ring
    have := sb_tv_mix η0.le η1 (elaw.trans (mixlaw p p')) hQ
    refine this.trans (le_of_eq ?_)
    change (1 - ε) * V s q μ p γ + ε * V s q μ' p' γ = _
    rw [hd]; ring

  let ℓ : 𝒳 × Path T → ℝ := fun y => (1 - ε) + ε * (a y.1 * mass (p'.tab y.1) (γ.tab y.1) y.2 / mass (p.tab y.1) (γ.tab y.1) y.2)
  have mℓ : Measurable ℓ := meas_uncurry (f := fun x w => (1 - ε) + ε * (a x * mass (p'.tab x) (γ.tab x) w / mass (p.tab x) (γ.tab x) w))
    fun w => measurable_const.add (measurable_const.mul ((ma.mul (p'.mass_meas γ w)).div (p.mass_meas γ w)))
  have z0 := fun x => mass_nonneg (p.rows x) (γ.rows x)
  have z1 := fun x => mass_nonneg (p'.rows x) (γ.rows x)
  have rat : ∀ y : 𝒳 × Path T, a y.1 * mass (p'.tab y.1) (γ.tab y.1) y.2 / mass (p.tab y.1) (γ.tab y.1) y.2 ∈ Set.Icc 0 K := fun y =>
    ⟨div_nonneg (mul_nonneg (a0 _) (z1 _ _)) (z0 _ _), div_le_of_le_mul₀ (z0 _ _) K0 (bd _ _)⟩
  have ℓ0 : ∀ y, 0 ≤ ℓ y := fun y => add_nonneg e1 (mul_nonneg η0.le (rat y).1)
  have hρ : ∀ y, |ℓ y - 1| ≤ ε * (K + 1) := fun y => by
    have : ℓ y - 1 = ε * (a y.1 * mass (p'.tab y.1) (γ.tab y.1) y.2 / mass (p.tab y.1) (γ.tab y.1) y.2 - 1) := by simp only [ℓ]; ring
    rw [this, abs_mul, abs_of_pos η0]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) η0.le
    · linarith [(rat y).1]
    · linarith [(rat y).2]
  have e' : law με pε γ = (law μ p γ).withDensity fun y => ENNReal.ofReal (ℓ y) := by
    rw [elaw]
    have m1 : Measurable fun y : 𝒳 × Path T => ENNReal.ofReal (mass (p.tab y.1) (γ.tab y.1) y.2) :=
      meas_uncurry (f := fun x w => ENNReal.ofReal (mass (p.tab x) (γ.tab x) w)) fun w => (p.mass_meas γ w).ennreal_ofReal
    unfold law dens
    rw [← withDensity_mul _ m1 mℓ.ennreal_ofReal]
    congr 1; funext y
    change ENNReal.ofReal ((1 - ε) * mass (p.tab y.1) (γ.tab y.1) y.2 + ε * (a y.1 * mass (p'.tab y.1) (γ.tab y.1) y.2))
      = ENNReal.ofReal (mass (p.tab y.1) (γ.tab y.1) y.2) * ENNReal.ofReal (ℓ y)
    rw [← ENNReal.ofReal_mul (z0 _ _)]
    congr 1
    rcases (z0 y.1 y.2).eq_or_lt with h0 | h0
    · have : a y.1 * mass (p'.tab y.1) (γ.tab y.1) y.2 = 0 := by
        have := bd y.1 y.2
        rw [← h0, mul_zero] at this
        exact le_antisymm this (mul_nonneg (a0 _) (z1 _ _))
      rw [this, ← h0]; ring
    · simp only [ℓ]; field_simp
  have h1 : ∫ y, ℓ y ∂(law μ p γ) = 1 := by
    have hp : ∫⁻ y, ENNReal.ofReal (ℓ y) ∂(law μ p γ) = 1 := by
      have : law με pε γ Set.univ = 1 := measure_univ
      rwa [e', withDensity_apply _ .univ, setLIntegral_univ] at this
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall ℓ0) mℓ.aestronglyMeasurable, hp, ENNReal.toReal_one]
  have mφ : Measurable fun y : 𝒳 × Path T => γ.tab y.1 := γ.meas.comp measurable_fst
  refine le_shortfall (fun μ p π => tv_nonneg _ _) hβ hkn fun e _ 𝒜 hon hpow => ?_
  have goal : ε * d ≤ e := by
    by_contra hc
    push Not at hc
    have key := audit_close 𝒜 (law μ p γ) mℓ hρ ℓ0 h1 small mφ (E := {l | V s q με pε γ < l}) measurableSet_Ioi
    rw [← e'] at key
    have sub : {l : ℝ | V s q μ p γ - e ≤ l} ⊆ {l | V s q με pε γ < l} := fun l hl => by
      have hl' : V s q μ p γ - e ≤ l := hl
      change V s q με pε γ < l; linarith
    have h2 := (hpow.trans (audit_pr_mono 𝒜 _ _ sub)).trans (key.trans (add_le_add_left (hon με pε γ trivial) _))
    rw [← ENNReal.ofReal_add hα.le (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    linarith
  refine le_trans (le_of_eq ?_) goal
  rw [hε]; ring

end Full
