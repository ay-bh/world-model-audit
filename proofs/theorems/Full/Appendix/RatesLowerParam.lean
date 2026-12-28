import Full.Appendix.RatesLowerTiltRates

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

def rl_alt (η : ℝ) (p₀ q₀ : Tab T) : Tab T := mix T (1 - η) η p₀ q₀

section rows
variable {q₀ p₀ π₀ : Tab T} (rq : Rows false T q₀) (rp : Rows false T p₀) (rπ : Rows true T π₀) (pp : ∀ w, 0 < mass p₀ π₀ w)

include rq rp

theorem rl_alt_rows {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : Rows false T (rl_alt η p₀ q₀) :=
  mix_rows T _ _ _ _ (by linarith) h0 rp rq

theorem rl_alt_mass {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (w : Path T) :
    mass (rl_alt η p₀ q₀) π₀ w = mass p₀ π₀ w + η * (mass q₀ π₀ w - mass p₀ π₀ w) := by
  have h := mix_fac T (1 - η) η p₀ q₀ (by linarith) h0 rp rq w
  rw [sub_add_cancel, one_mul] at h
  unfold mass rl_alt; rw [h]; ring

def rl_ratio (η : ℝ) (p₀ q₀ π₀ : Tab T) (w : Path T) : ℝ := mass (rl_alt η p₀ q₀) π₀ w / mass p₀ π₀ w

include rπ pp

theorem rl_ratio_nonneg {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (w : Path T) : 0 ≤ rl_ratio η p₀ q₀ π₀ w :=
  div_nonneg (mass_nonneg (rl_alt_rows rq rp h0 h1) rπ w) (pp w).le

theorem rl_ratio_mul (η : ℝ) (w : Path T) : mass p₀ π₀ w * rl_ratio η p₀ q₀ π₀ w = mass (rl_alt η p₀ q₀) π₀ w :=
  mul_div_cancel₀ _ (pp w).ne'

theorem rl_ratio_sq {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : ∑ w, mass p₀ π₀ w * rl_ratio η p₀ q₀ π₀ w ^ 2
    = 1 + η ^ 2 * ∑ w, (mass q₀ π₀ w - mass p₀ π₀ w) ^ 2 / mass p₀ π₀ w := by
  have r := rl_row (a := mass p₀ π₀) (l := fun w => mass q₀ π₀ w - mass p₀ π₀ w) (fun w => (pp w).ne') (mass_sum T _ _ rp rπ)
    (by rw [Finset.sum_sub_distrib, mass_sum T _ _ rq rπ, mass_sum T _ _ rp rπ, sub_self]) η η
  rw [sq, ← r]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← rl_alt_mass rq rp h0 h1 w]
  unfold rl_ratio
  have := (pp w).ne'
  field_simp

end rows

theorem rl_param {S : Type} [MeasurableSpace S] {s : Start unitInterval} (hs : s = .generated unif ∨ s = .recorded)
    {q p : Dyn unitInterval T} {π : Pol unitInterval T} {q₀ p₀ π₀ : Tab T} (eq : ∀ x, q.tab x = q₀) (ep : ∀ x, p.tab x = p₀)
    (eπ : ∀ x, π.tab x = π₀) (rq : Rows false T q₀) (rp : Rows false T p₀) (V0 : 0 < V s q unif p π)
    (acc : World unitInterval T → Measure S) (hacc : ∀ θ, IsProbabilityMeasure (acc θ)) {B : ℝ} (B0 : 0 ≤ B)
    (lr : ∀ η, 0 < η → η ≤ 1 → ∀ p' : Dyn unitInterval T, (∀ x, p'.tab x = rl_alt η p₀ q₀) → ∃ ℓ : S → ℝ, Measurable ℓ ∧ (∀ y, 0 ≤ ℓ y) ∧
      acc (⟨unif, inferInstance⟩, p', π) = (acc (⟨unif, inferInstance⟩, p, π)).withDensity (fun y => ENNReal.ofReal (ℓ y)) ∧
      Integrable (fun y => ℓ y ^ 2) (acc (⟨unif, inferInstance⟩, p, π)) ∧ ∫ y, ℓ y ^ 2 ∂(acc (⟨unif, inferInstance⟩, p, π)) ≤ 1 + η ^ 2 * B)
    {α β : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1/4) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4) {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (B + 1)) * V s q unif p π * (1 / Real.sqrt n)
      ≤ short acc (fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2) (⟨unif, inferInstance⟩, p, π) α β n := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have s1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 n1
  have s0 : 0 < Real.sqrt n := by linarith
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / (2 * (B + 1)) * (1 / Real.sqrt n) := ⟨_, rfl⟩
  have c1 : 1 / (2 * (B + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 := by
    rw [hη]; exact mul_le_one_real c1 (by positivity) ((div_le_one s0).2 s1)
  have small : n * (η ^ 2 * B) ≤ 1/4 := by
    have e : (n:ℝ) * (η ^ 2 * B) = B / (4 * (B + 1) ^ 2) := by
      have h : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
      rw [hη, mul_pow, div_pow 1 (Real.sqrt n), h]; field_simp; norm_num; ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine le_short hacc (fun θ => tv_nonneg _ _) hβ fun e _ he => ?_
  by_contra hc
  push Not at hc
  let p' : Dyn unitInterval T := constRule false unitInterval (rl_alt η p₀ q₀) (rl_alt_rows rq rp η0.le η1)
  have hp' : ∀ x, p'.tab x = rl_alt η p₀ q₀ := fun _ => rfl
  obtain ⟨ℓ, mℓ, ℓ0, hd, i2, h2⟩ := lr η η0 η1 p' hp'
  have hl : s.law unif = unif := by rcases hs with rfl | rfl <;> rfl
  have Vp : V s q unif p' π = (1 - η) * V s q unif p π := by
    rw [tv_design hl eq hp' eπ, tv_design hl eq ep eπ]
    unfold ftv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [rl_alt_mass rq rp η0.le η1, mul_max_of_nonneg _ _ (by linarith), mul_zero]
    congr 1; ring
  refine not_enough_one (P := acc) (v := fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2) (d := (⟨unif, inferInstance⟩, p, π))
    (⟨unif, inferInstance⟩, p', π) hacc mℓ ℓ0 hd i2 h2 (δ := 2/5) (by norm_num) ?_ hα (by linarith) ?_ he
  · have h3 := Real.exp_le_exp.2 small
    have h4 := Real.exp_bound' (x := 1/4) (n := 3) (by norm_num) (by norm_num) (by norm_num)
    have h5 : Real.exp (1/4) ≤ 13/10 := h4.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith
  · change V s q unif p' π < V s q unif p π - e
    rw [Vp]
    have : 1 / (2 * (B + 1)) * V s q unif p π * (1 / Real.sqrt n) = η * V s q unif p π := by rw [hη]; ring
    rw [this] at hc; linarith

theorem rl_param_fin {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {z₀ z' ℓ : Ω → ℝ} (z0 : ∀ y, 0 ≤ z₀ y)
    (z1 : ∑ y, z₀ y = 1) (ℓ0 : ∀ y, 0 ≤ ℓ y) (hz : ∀ y, z' y = z₀ y * ℓ y) {r : ℝ} (h2 : ∑ y, z₀ y * ℓ y ^ 2 ≤ r) :
    ∃ ℓ' : unitInterval × Ω → ℝ, Measurable ℓ' ∧ (∀ y, 0 ≤ ℓ' y) ∧ (dens unif fun _ y => ENNReal.ofReal (z' y))
      = (dens unif fun _ y => ENNReal.ofReal (z₀ y)).withDensity (fun y => ENNReal.ofReal (ℓ' y)) ∧
      Integrable (fun y => ℓ' y ^ 2) (dens unif fun _ y => ENNReal.ofReal (z₀ y)) ∧
      ∫ y, ℓ' y ^ 2 ∂(dens unif fun _ y => ENNReal.ofReal (z₀ y)) ≤ r := by
  have m : Measurable fun y : unitInterval × Ω => ℓ y.2 := (measurable_of_countable ℓ).comp measurable_snd
  have bd : ∀ y : unitInterval × Ω, |ℓ y.2 ^ 2| ≤ ∑ y, ℓ y ^ 2 := fun y => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun y => ℓ y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  haveI : IsProbabilityMeasure (dens unif fun _ y => ENNReal.ofReal (z₀ y)) :=
    dens_prob unif (z := fun _ => z₀) (fun _ => measurable_const) (fun _ => z0) fun _ => z1
  refine ⟨fun y => ℓ y.2, m, fun y => ℓ0 _, ?_, ?_, ?_⟩
  · unfold dens
    have m1 : Measurable fun y : unitInterval × Ω => ENNReal.ofReal (z₀ y.2) :=
      ((measurable_of_countable z₀).comp measurable_snd).ennreal_ofReal
    rw [← withDensity_mul _ m1 m.ennreal_ofReal]
    congr 1; funext y
    change ENNReal.ofReal (z' y.2) = ENNReal.ofReal (z₀ y.2) * ENNReal.ofReal (ℓ y.2)
    rw [← ENNReal.ofReal_mul (z0 _), hz]
  · exact Integrable.of_bound (m.pow_const 2).aestronglyMeasurable _ (.of_forall fun y => by rw [Real.norm_eq_abs]; exact bd y)
  · rw [dens_integral (z := fun _ => z₀) (g := fun y => ℓ y.2 ^ 2) unif (fun _ => measurable_const) (fun _ => z0) (fun _ => z1) (m.pow_const 2) bd]
    simpa using h2

end Full
