import Full.Appendix.RatesLowerParam
import Full.Appendix.RatesLowerAgree

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

theorem rl_aug_ratio (m : ℕ) : ∀ (T : Tree) (p π q p' : Tab T) (a : Aug (acts m) T),
    augMass (acts m) T p' π q a * mass p π (Aug.run T a) = augMass (acts m) T p π q a * mass p' π (Aug.run T a)
  | .leaf, _, _, _, _, _ => rfl
  | .node true k f, p, π, q, p', ⟨i, r, a⟩ => by
    have ih := rl_aug_ratio m (f i) (p.2 i) (π.2 i) (q.2 i) (p'.2 i) a
    have e1 : ∀ t : Tab (.node true k f), mass t π (Aug.run (.node true k f) ⟨i, r, a⟩) = π.1 i * mass (t.2 i) (π.2 i) (Aug.run (f i) a) :=
      fun t => mass_node f t π i (Aug.run (f i) a)
    rw [e1, e1]
    change π.1 i * (∏ j, π.1 (r j)) * augMass (acts m) (f i) (p'.2 i) (π.2 i) (q.2 i) a * _
      = π.1 i * (∏ j, π.1 (r j)) * augMass (acts m) (f i) (p.2 i) (π.2 i) (q.2 i) a * _
    linear_combination π.1 i * (∏ j, π.1 (r j)) * π.1 i * ih
  | .node false k f, p, π, q, p', ⟨i, r, a⟩ => by
    have ih := rl_aug_ratio m (f i) (p.2 i) (π.2 i) (q.2 i) (p'.2 i) a
    have e1 : ∀ t : Tab (.node false k f), mass t π (Aug.run (.node false k f) ⟨i, r, a⟩) = t.1 i * mass (t.2 i) (π.2 i) (Aug.run (f i) a) :=
      fun t => mass_node f t π i (Aug.run (f i) a)
    rw [e1, e1]
    change p'.1 i * (∏ j, q.1 (r j)) * augMass (acts m) (f i) (p'.2 i) (π.2 i) (q.2 i) a * _
      = p.1 i * (∏ j, q.1 (r j)) * augMass (acts m) (f i) (p.2 i) (π.2 i) (q.2 i) a * _
    linear_combination p'.1 i * p.1 i * (∏ j, q.1 (r j)) * ih

theorem rl_const {q p : Dyn unitInterval T} {π : Pol unitInterval T} (hq : Homog q) (hp : Homog p) (hπ : Homog π) (posp : Pos p π) :
    ∃ q₀ p₀ π₀ : Tab T, (∀ x, q.tab x = q₀) ∧ (∀ x, p.tab x = p₀) ∧ (∀ x, π.tab x = π₀) ∧ Rows false T q₀ ∧ Rows false T p₀ ∧
      Rows true T π₀ ∧ ∀ w, 0 < mass p₀ π₀ w := by
  obtain ⟨q₀, eq⟩ := hq
  obtain ⟨p₀, ep⟩ := hp
  obtain ⟨π₀, eπ⟩ := hπ
  exact ⟨q₀, p₀, π₀, eq, ep, eπ, eq 0 ▸ q.rows 0, ep 0 ▸ p.rows 0, eπ 0 ▸ π.rows 0, fun w => by
    have := posp 0 w; rwa [ep, eπ] at this⟩

theorem rl_B_nonneg {s : Start unitInterval} (hs : s = .generated unif ∨ s = .recorded) (q p : Dyn unitInterval T) (π : Pol unitInterval T) :
    0 ≤ B₀ s q unif p π := by
  rcases hs with rfl | rfl
  · exact Real.iInf_nonneg fun ρ => tv_nonneg _ _
  · exact integral_nonneg fun x => envelope_nonneg _ _

theorem rl_exp_bound {u : ℝ} (h0 : 0 ≤ u) : Real.exp u ≤ 1 + u * Real.exp u := by
  have h := Real.one_sub_le_exp_neg u
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos u]

section
variable {s : Start unitInterval} (hs : s = .generated unif ∨ s = .recorded)
    {q p : Dyn unitInterval T} {π : Pol unitInterval T} (hq : Homog q) (hp : Homog p) (hπ : Homog π) (posp : Pos p π)
    {α β : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) (hβ : 0 < β) (hβ' : β ≤ 1/4)

include hs hq hp hπ posp hα hα' hβ hβ'

theorem rl_law_param (V0 : 0 < V s q unif p π) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (1 / Real.sqrt n) ≤ short (fun θ : World unitInterval T => law θ.1.1 θ.2.1 θ.2.2)
      (fun θ => V s q θ.1.1 θ.2.1 θ.2.2) (⟨unif, inferInstance⟩, p, π) α β n := by
  obtain ⟨q₀, p₀, π₀, eq, ep, eπ, rq, rp, rπ, pp⟩ := rl_const hq hp hπ posp
  let B := ∑ w, (mass q₀ π₀ w - mass p₀ π₀ w) ^ 2 / mass p₀ π₀ w
  have B0 : 0 ≤ B := Finset.sum_nonneg fun w _ => div_nonneg (sq_nonneg _) (pp w).le
  refine ⟨1 / (2 * (B + 1)) * V s q unif p π, by positivity, fun n hn => ?_⟩
  refine rl_param hs eq ep eπ rq rp V0 (fun θ : World unitInterval T => law θ.1.1 θ.2.1 θ.2.2)
    (fun θ => by haveI := θ.1.2; infer_instance) B0 (fun η h0 h1 p' hp' => ?_) hα.le hα' hβ.le hβ' hn
  have h := rl_param_fin (z₀ := mass p₀ π₀) (z' := mass (rl_alt η p₀ q₀) π₀) (fun w => (pp w).le) (mass_sum T _ _ rp rπ)
    (rl_ratio_nonneg rq rp rπ pp h0.le h1) (fun w => (rl_ratio_mul rq rp rπ pp η w).symm) (rl_ratio_sq rq rp rπ pp h0.le h1).le
  have e1 : law unif p' π = dens unif fun _ y => ENNReal.ofReal (mass (rl_alt η p₀ q₀) π₀ y) := by rw [law_eq]; simp only [hp', eπ]
  have e2 : law unif p π = dens unif fun _ y => ENNReal.ofReal (mass p₀ π₀ y) := by rw [law_eq]; simp only [ep, eπ]
  change ∃ ℓ : unitInterval × Path T → ℝ, Measurable ℓ ∧ (∀ y, 0 ≤ ℓ y) ∧ law unif p' π = (law unif p π).withDensity _ ∧
    Integrable _ (law unif p π) ∧ ∫ y, _ ∂(law unif p π) ≤ _
  rw [e1, e2]; exact h

theorem rl_acts_param (V0 : 0 < V s q unif p π) : ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, 1 ≤ n →
    c * (1 / Real.sqrt n) ≤ short (fun θ : World unitInterval T => augLaw (acts m) θ.1.1 θ.2.1 θ.2.2 θ.2.1)
      (fun θ => V s q θ.1.1 θ.2.1 θ.2.2) (⟨unif, inferInstance⟩, p, π) α β n := by
  obtain ⟨q₀, p₀, π₀, eq, ep, eπ, rq, rp, rπ, pp⟩ := rl_const hq hp hπ posp
  let B := ∑ w, (mass q₀ π₀ w - mass p₀ π₀ w) ^ 2 / mass p₀ π₀ w
  have B0 : 0 ≤ B := Finset.sum_nonneg fun w _ => div_nonneg (sq_nonneg _) (pp w).le
  refine ⟨1 / (2 * (B + 1)) * V s q unif p π, by positivity, fun n m hn => ?_⟩
  refine rl_param hs eq ep eπ rq rp V0 (fun θ : World unitInterval T => augLaw (acts m) θ.1.1 θ.2.1 θ.2.2 θ.2.1)
    (fun θ => rl_aug_prob (acts m) θ θ.2.1) B0 (fun η h0 h1 p' hp' => ?_) hα.le hα' hβ.le hβ' hn
  have h := rl_param_fin (z₀ := augMass (acts m) T p₀ π₀ p₀) (z' := augMass (acts m) T (rl_alt η p₀ q₀) π₀ (rl_alt η p₀ q₀))
    (ℓ := fun a => rl_ratio η p₀ q₀ π₀ (Aug.run T a)) (r := 1 + η ^ 2 * B)
    (augMass_nonneg T _ _ _ rp rπ rp) (augMass_sum T rp rπ rp) (fun a => rl_ratio_nonneg rq rp rπ pp h0.le h1 _)
    (fun a => by
      rw [rl_aug_q m T (rl_alt η p₀ q₀) π₀ (rl_alt η p₀ q₀) p₀ a]
      unfold rl_ratio
      rw [mul_div_assoc', eq_div_iff (pp _).ne']; exact rl_aug_ratio m T p₀ π₀ p₀ (rl_alt η p₀ q₀) a)
    (by rw [augMass_run T p₀ π₀ p₀ rp rπ rp fun w => rl_ratio η p₀ q₀ π₀ w ^ 2]; exact (rl_ratio_sq rq rp rπ pp h0.le h1).le)
  have e1 : augLaw (acts m) unif p' π p' = dens unif fun _ y => ENNReal.ofReal (augMass (acts m) T (rl_alt η p₀ q₀) π₀ (rl_alt η p₀ q₀) y) := by
    unfold augLaw; simp only [hp', eπ]
  have e2 : augLaw (acts m) unif p π p = dens unif fun _ y => ENNReal.ofReal (augMass (acts m) T p₀ π₀ p₀ y) := by
    unfold augLaw; simp only [ep, eπ]
  change ∃ ℓ : unitInterval × Aug (acts m) T → ℝ, Measurable ℓ ∧ (∀ y, 0 ≤ ℓ y) ∧ augLaw (acts m) unif p' π p' =
    (augLaw (acts m) unif p π p).withDensity _ ∧ Integrable _ (augLaw (acts m) unif p π p) ∧ ∫ y, _ ∂(augLaw (acts m) unif p π p) ≤ _
  rw [e1, e2]; exact h

theorem rl_runs_param (V0 : 0 < V s q unif p π) (b : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (1 / Real.sqrt n) ≤ short (fun θ : World unitInterval T => runsLaw b θ.1.1 θ.2.1 θ.2.2)
      (fun θ => V s q θ.1.1 θ.2.1 θ.2.2) (⟨unif, inferInstance⟩, p, π) α β n := by
  obtain ⟨q₀, p₀, π₀, eq, ep, eπ, rq, rp, rπ, pp⟩ := rl_const hq hp hπ posp
  let B₁ := ∑ w, (mass q₀ π₀ w - mass p₀ π₀ w) ^ 2 / mass p₀ π₀ w
  have B1 : 0 ≤ B₁ := Finset.sum_nonneg fun w _ => div_nonneg (sq_nonneg _) (pp w).le
  let B := b * B₁ * Real.exp (b * B₁)
  have B0 : 0 ≤ B := by positivity
  refine ⟨1 / (2 * (B + 1)) * V s q unif p π, by positivity, fun n hn => ?_⟩
  refine rl_param hs eq ep eπ rq rp V0 (fun θ : World unitInterval T => runsLaw b θ.1.1 θ.2.1 θ.2.2)
    (fun θ => rl_runs_prob b θ) B0 (fun η h0 h1 p' hp' => ?_) hα.le hα' hβ.le hβ' hn
  have pow : (1 + η ^ 2 * B₁) ^ b ≤ 1 + η ^ 2 * B := by
    have η2 : η ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
    have u0 : 0 ≤ (b:ℝ) * (η ^ 2 * B₁) := by positivity
    calc (1 + η ^ 2 * B₁) ^ b ≤ Real.exp (η ^ 2 * B₁) ^ b := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (η ^ 2 * B₁)]) b
      _ = Real.exp (b * (η ^ 2 * B₁)) := by rw [← Real.exp_natCast_mul]
      _ ≤ 1 + b * (η ^ 2 * B₁) * Real.exp (b * (η ^ 2 * B₁)) := rl_exp_bound u0
      _ ≤ 1 + b * (η ^ 2 * B₁) * Real.exp (b * B₁) := by
        have : Real.exp (b * (η ^ 2 * B₁)) ≤ Real.exp (b * B₁) := Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left B1 η2) (Nat.cast_nonneg b))
        linarith [mul_le_mul_of_nonneg_left this u0]
      _ = _ := by simp only [B]; ring
  have h := rl_param_fin (z₀ := fun w : Fin b → Path T => ∏ j, mass p₀ π₀ (w j)) (z' := fun w => ∏ j, mass (rl_alt η p₀ q₀) π₀ (w j))
    (ℓ := fun w => ∏ j, rl_ratio η p₀ q₀ π₀ (w j)) (r := 1 + η ^ 2 * B) (fun w => Finset.prod_nonneg fun j _ => (pp _).le)
    (by rw [← Fintype.sum_pow, mass_sum T _ _ rp rπ, one_pow]) (fun w => Finset.prod_nonneg fun j _ => rl_ratio_nonneg rq rp rπ pp h0.le h1 _)
    (fun w => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => (rl_ratio_mul rq rp rπ pp η (w j)).symm)
    (by
      have e : ∀ w : Fin b → Path T, (∏ j, mass p₀ π₀ (w j)) * (∏ j, rl_ratio η p₀ q₀ π₀ (w j)) ^ 2
          = ∏ j, mass p₀ π₀ (w j) * rl_ratio η p₀ q₀ π₀ (w j) ^ 2 := fun w => by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
      simp_rw [e]
      rw [← Fintype.sum_pow (fun w => mass p₀ π₀ w * rl_ratio η p₀ q₀ π₀ w ^ 2), rl_ratio_sq rq rp rπ pp h0.le h1]
      exact pow)
  have e1 : runsLaw b unif p' π = dens unif fun _ w => ENNReal.ofReal (∏ j, mass (rl_alt η p₀ q₀) π₀ (w j)) := by
    unfold runsLaw; simp only [hp', eπ]
  have e2 : runsLaw b unif p π = dens unif fun _ w => ENNReal.ofReal (∏ j, mass p₀ π₀ (w j)) := by
    unfold runsLaw; simp only [ep, eπ]
  change ∃ ℓ : unitInterval × (Fin b → Path T) → ℝ, Measurable ℓ ∧ (∀ y, 0 ≤ ℓ y) ∧ runsLaw b unif p' π =
    (runsLaw b unif p π).withDensity _ ∧ Integrable _ (runsLaw b unif p π) ∧ ∫ y, _ ∂(runsLaw b unif p π) ≤ _
  rw [e1, e2]; exact h

end
end Full
