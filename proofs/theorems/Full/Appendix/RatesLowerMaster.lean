import Full.Appendix.RatesLowerWorld

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem rl_numbers {J δ₀ : ℝ} (J0 : 0 ≤ J) (d0 : 0 < δ₀) : ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∃ δ : ℝ,
    δ = c * (quart n / Real.sqrt k) ∧ 0 < δ ∧ δ ≤ δ₀ ∧ 4 * ((k:ℝ) * (δ ^ 2 * J)) ≤ 1 ∧ n * ((k:ℝ) * (δ ^ 2 * J)) ^ 2 ≤ 1/4 := by
  let c := min (min δ₀ 1) (1 / (4 * (J + 1)))
  have c0 : 0 < c := lt_min (lt_min d0 one_pos) (by positivity)
  have c1 : c ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have cJ : c ^ 2 * J ≤ 1/4 := by
    have h : c ≤ 1 / (4 * (J + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨c, c0, fun n k hn hk => ⟨_, rfl, ?_⟩⟩
  obtain ⟨u0, u1, u4⟩ := rl_quart hn
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have s1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 k1
  have s0 : 0 < Real.sqrt k := by linarith
  have sq : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by linarith)
  have r1 : quart n / Real.sqrt k ≤ 1 := (div_le_one s0).2 (u1.trans s1)
  have r0 : 0 < quart n / Real.sqrt k := div_pos u0 s0
  have e : (k:ℝ) * ((c * (quart n / Real.sqrt k)) ^ 2 * J) = quart n ^ 2 * (c ^ 2 * J) := by
    rw [mul_pow, div_pow, sq]; field_simp
  have cJ0 : 0 ≤ c ^ 2 * J := by positivity
  refine ⟨mul_pos c0 r0, ?_, ?_, ?_⟩
  · exact (mul_le_of_le_one_right c0.le r1).trans ((min_le_left _ _).trans (min_le_left _ _))
  · rw [e]
    have : quart n ^ 2 ≤ 1 := pow_le_one₀ u0.le u1
    nlinarith
  · rw [e]
    have : (n:ℝ) * (quart n ^ 2 * (c ^ 2 * J)) ^ 2 = (n * quart n ^ 4) * (c ^ 2 * J) ^ 2 := by ring
    rw [this, u4]; nlinarith

section master
variable {T : Tree} {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

theorem rl_master {s : Start unitInterval} {ε : ℝ} (hs : rl_fits ε s) {q p : Dyn unitInterval T} {π : Pol unitInterval T} {q₀ p₀ π₀ : Tab T}
    (eq : ∀ x, q.tab x = q₀) (ep : ∀ x, p.tab x = p₀) (eπ : ∀ x, π.tab x = π₀) (rp : Rows false T p₀) (rπ : Rows true T π₀)
    (hV : V s q unif p π = ftv (mass p₀ π₀) (mass q₀ π₀))
    (X : rl_Tilt ε T q₀ p₀ π₀ (rl_ev (mass p₀ π₀) (mass q₀ π₀)))
    (acc : World unitInterval T → Measure (unitInterval × Ω)) (hacc : ∀ θ, IsProbabilityMeasure (acc θ))
    (ζ : Tab T → Tab T → Ω → ℝ) (hζ : ∀ θ, acc θ = dens θ.1.1 fun x w => ENNReal.ofReal (ζ (θ.2.1.tab x) (θ.2.2.tab x) w))
    (ζ0 : ∀ p' π', Rows false T p' → Rows true T π' → ∀ w, 0 ≤ ζ p' π' w) (ζ1 : ∑ w, ζ p₀ π₀ w = 1)
    (ac : ∀ w, ζ p₀ π₀ w = 0 → ∀ p' π', Rows false T p' → Rows true T π' → ζ p' π' w = 0)
    {t δ : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (ht : t ≤ X.τ) (d0 : 0 ≤ δ) (hd : 2 * δ ≤ X.τ)
    (best : ∀ s w, max (rl_c ε t s * mass (X.pt t s) (X.at' t δ s) w - mass q₀ (X.at' t δ s) w) 0
        = (rl_c ε t s * mass (X.pt t s) (X.at' t δ s) w - mass q₀ (X.at' t δ s) w) * rl_ev (mass p₀ π₀) (mass q₀ π₀) w)
    {χ : ℝ} (chi : ∑ w, ((rl_c ε t true * ζ (X.pt t true) (X.at' t δ true) w +
      rl_c ε t false * ζ (X.pt t false) (X.at' t δ false) w) / 2) ^ 2 / ζ p₀ π₀ w ≤ 1 + χ)
    {n : ℕ} (small : n * χ ≤ 1/4) {α β : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1/4) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4) :
    δ * t * ∑ w, fac false T q₀ w * X.U w * rl_ev (mass p₀ π₀) (mass q₀ π₀) w
      ≤ short acc (fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2) (⟨unif, inferInstance⟩, p, π) α β n := by
  refine le_short hacc (fun θ => tv_nonneg _ _) hβ fun e _ hn => ?_
  by_contra hc
  push Not at hc
  have hP := fun s => X.pt_rows t0.le ht s
  have hD := fun s => X.at_rows t0.le t1 d0 hd s
  refine rl_two_types (z₀ := ζ p₀ π₀) (z := fun s w => rl_c ε t s * ζ (X.pt t s) (X.at' t δ s) w) (χ := χ) hacc (ζ0 _ _ rp rπ) ζ1
    (fun s w => mul_nonneg (rl_c_nonneg hs.eps t0.le t1 s) (ζ0 _ _ (hP s) (hD s) w))
    (fun w hw s => by rw [ac w hw _ _ (hP s) (hD s), mul_zero]) ?_ (fun g mg hg => ?_) chi small hα hα' hβ' hn
  · rw [hζ]; simp only [ep, eπ]
  · refine ⟨rl_world hs.eps t0.le t1 hP hD mg hg, ?_, ?_⟩
    · rw [hζ]
      exact rl_world_dens hs.eps t0.le t1 (fun s w => ζ (X.pt t s) (X.at' t δ s) w) mg
    · change V s q _ _ _ < V s q unif p π - e
      have h1 := rl_V_world hs t0.le t1 eq hP hD mg hg
      rw [X.value hs.eps best] at h1
      refine lt_of_eq_of_lt h1 ?_
      rw [hV]; linarith

end master
end Full
