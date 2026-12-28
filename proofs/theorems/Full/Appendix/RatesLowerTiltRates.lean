import Full.Appendix.RatesLowerMaster

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem rl_aug_q (m : ℕ) : ∀ (T : Tree) (p π q q' : Tab T) (a : Aug (acts m) T),
    augMass (acts m) T p π q a = augMass (acts m) T p π q' a
  | .leaf, _, _, _, _, _ => rfl
  | .node true k f, p, π, q, q', ⟨i, r, a⟩ => by
    change π.1 i * (∏ j, π.1 (r j)) * augMass (acts m) (f i) (p.2 i) (π.2 i) (q.2 i) a
      = π.1 i * (∏ j, π.1 (r j)) * augMass (acts m) (f i) (p.2 i) (π.2 i) (q'.2 i) a
    rw [rl_aug_q m (f i) _ _ (q.2 i) (q'.2 i) a]
  | .node false k f, p, π, q, q', ⟨i, r, a⟩ => by
    have o : ∀ F : Fin (acts m false) → ℝ, ∏ j, F j = 1 := fun F => Finset.prod_eq_one fun j _ => absurd j.2 (Nat.not_lt_zero _)
    change p.1 i * (∏ j, _) * augMass (acts m) (f i) (p.2 i) (π.2 i) (q.2 i) a
      = p.1 i * (∏ j, _) * augMass (acts m) (f i) (p.2 i) (π.2 i) (q'.2 i) a
    rw [o, o, rl_aug_q m (f i) _ _ (q.2 i) (q'.2 i) a]

theorem rl_aug_pos (m : ℕ) : ∀ (T : Tree) (p π q : Tab T), Rows false T p → Rows true T π → (∀ w, 0 < fac false T p w) →
    (∀ w, 0 < fac true T π w) → ∀ a : Aug (acts m) T, 0 < augMass (acts m) T p π q a
  | .leaf, _, _, _, _, _, _, _, _ => one_pos
  | .node true k f, p, π, q, hp, hπ, hp', hπ', ⟨i, r, a⟩ => by
    have h := (rl_pos_node hπ hπ').1 rfl
    exact mul_pos (mul_pos (h i) (Finset.prod_pos fun j _ => h (r j)))
      (rl_aug_pos m (f i) _ _ _ (hp.2 i) (hπ.2 i) ((rl_pos_node hp hp').2 i) ((rl_pos_node hπ hπ').2 i) a)
  | .node false k f, p, π, q, hp, hπ, hp', hπ', ⟨i, r, a⟩ => by
    have h := (rl_pos_node hp hp').1 rfl
    exact mul_pos (mul_pos (h i) (Finset.prod_pos fun j _ => absurd j.2 (Nat.not_lt_zero _)))
      (rl_aug_pos m (f i) _ _ _ (hp.2 i) (hπ.2 i) ((rl_pos_node hp hp').2 i) ((rl_pos_node hπ hπ').2 i) a)

theorem rl_aug_prob {T : Tree} (e : Bool → ℕ) (θ : World unitInterval T) (q : Dyn unitInterval T) :
    IsProbabilityMeasure (augLaw e θ.1.1 θ.2.1 θ.2.2 q) := by
  haveI := θ.1.2
  exact dens_prob θ.1.1 (fun a => Rule.augMass_meas θ.2.1 θ.2.2 q a)
    (fun x a => augMass_nonneg T _ _ _ (θ.2.1.rows x) (θ.2.2.rows x) (q.rows x) a)
    fun x => augMass_sum T (θ.2.1.rows x) (θ.2.2.rows x) (q.rows x)

theorem rl_runs_prob {T : Tree} (b : ℕ) (θ : World unitInterval T) : IsProbabilityMeasure (runsLaw b θ.1.1 θ.2.1 θ.2.2) := by
  haveI := θ.1.2
  refine dens_prob θ.1.1 (fun w => Finset.measurable_fun_prod _ fun j _ => Rule.mass_meas _ _ (w j))
    (fun x w => Finset.prod_nonneg fun j _ => mass_nonneg (θ.2.1.rows x) (θ.2.2.rows x) (w j)) fun x => ?_
  rw [← Fintype.sum_pow, mass_sum T _ _ (θ.2.1.rows x) (θ.2.2.rows x), one_pow]

section
variable {T : Tree} {s : Start unitInterval} (hs : s = .generated unif ∨ s = .recorded)
    {q p : Dyn unitInterval T} {π : Pol unitInterval T} (hq : Homog q) (hp : Homog p) (hπ : Homog π) (posq : Pos q π) (posp : Pos p π)
    (nt : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    {α β : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) (hβ : 0 < β) (hβ' : β ≤ 1/4)

include hs hq hp hπ posq posp nt hα hα' hβ hβ'

theorem rl_acts_tilt (gap : B₀ s q unif p π < V s q unif p π) : ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    c * (1 / Real.sqrt m * quart n) ≤ short (fun θ : World unitInterval T => augLaw (acts m) θ.1.1 θ.2.1 θ.2.2 θ.2.1)
      (fun θ => V s q θ.1.1 θ.2.1 θ.2.2) (⟨unif, inferInstance⟩, p, π) α β n := by
  obtain ⟨ε, q₀, p₀, π₀, fit, eq, ep, eπ, rq, rp, rπ, pp, nt', hV, ⟨X⟩⟩ := rl_setup hs hq hp hπ posq posp nt gap
  obtain ⟨t, δ₀, t0, t1, ht, d0, hd, best⟩ := X.consts fit.eps rq rp rπ nt'
  obtain ⟨c, c0, hc⟩ := rl_numbers X.J0 d0
  have G0 := X.gain
  set G := ∑ w, fac false T q₀ w * X.U w * rl_ev (mass p₀ π₀) (mass q₀ π₀) w
  refine ⟨c * t * G / 2, by positivity, fun n m hn hm => ?_⟩
  obtain ⟨δ, hδ, dp, dd, s1, s2⟩ := hc n (m+1) hn (Nat.succ_pos m)
  have pos := rl_aug_pos m T p₀ π₀ p₀ rp rπ (rl_pos_fac rp rπ pp).1 (rl_pos_fac rp rπ pp).2
  have key := rl_master fit eq ep eπ rp rπ hV X (fun θ : World unitInterval T => augLaw (acts m) θ.1.1 θ.2.1 θ.2.2 θ.2.1)
    (fun θ => rl_aug_prob (acts m) θ θ.2.1) (fun p' π' a => augMass (acts m) T p' π' p' a) (fun θ => rfl)
    (fun p' π' h1 h2 a => augMass_nonneg T p' π' p' h1 h2 h1 a) (augMass_sum T rp rπ rp) (fun a ha => absurd ha (pos a).ne')
    t0 t1 ht dp.le (by linarith) (best δ dp.le dd) (χ := ((m+1 : ℕ):ℝ) * (δ ^ 2 * X.J) * (((m+1 : ℕ):ℝ) * (δ ^ 2 * X.J))) (by
      have := X.chi_aug fit.eps t0.le t1 m s1
      rw [← sq]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) this
      rw [rl_aug_q m T (X.pt t true) (X.at' t δ true) (X.pt t true) q₀ a, rl_aug_q m T (X.pt t false) (X.at' t δ false) (X.pt t false) q₀ a,
        rl_aug_q m T p₀ π₀ p₀ q₀ a]) (by rw [← sq]; exact s2) hα.le hα' hβ.le hβ'
  refine le_trans ?_ key
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : 0 < Real.sqrt m := Real.sqrt_pos.2 (by linarith)
  have r : Real.sqrt ((m+1 : ℕ):ℝ) ≤ 2 * Real.sqrt m := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    push_cast; linarith
  have r0 : 0 < Real.sqrt ((m+1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
  have u0 := (rl_quart hn).1
  have h1 : 1 / Real.sqrt m * quart n ≤ 2 * (quart n / Real.sqrt ((m+1 : ℕ):ℝ)) := by
    rw [div_mul_eq_mul_div, one_mul, mul_div_assoc', div_le_div_iff₀ m0 r0]
    nlinarith
  rw [hδ]
  calc c * t * G / 2 * (1 / Real.sqrt m * quart n) ≤ c * t * G / 2 * (2 * (quart n / Real.sqrt ((m+1 : ℕ):ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

end

section
variable {T : Tree} {q p : Dyn unitInterval T} {π : Pol unitInterval T} (hq : Homog q) (hp : Homog p) (hπ : Homog π) (posq : Pos q π) (posp : Pos p π)
    (nt : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    {α β : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) (hβ : 0 < β) (hβ' : β ≤ 1/4)

include hq hp hπ posq posp nt hα hα' hβ hβ'

theorem rl_runs_tilt (gap : B₀ (.generated unif) q unif p π < V (.generated unif) q unif p π) (b : ℕ) (hb : 1 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * quart n ≤ short (fun θ : World unitInterval T => runsLaw b θ.1.1 θ.2.1 θ.2.2)
      (fun θ => V (.generated unif) q θ.1.1 θ.2.1 θ.2.2) (⟨unif, inferInstance⟩, p, π) α β n := by
  obtain ⟨ε, q₀, p₀, π₀, fit, eq, ep, eπ, rq, rp, rπ, pp, nt', hV, ⟨X⟩⟩ := rl_setup (Or.inl rfl) hq hp hπ posq posp nt gap
  obtain rfl : ε = 0 := by
    rcases fit with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · cases h
  obtain ⟨t, δ₀, t0, t1, ht, d0, hd, best⟩ := X.consts fit.eps rq rp rπ nt'
  let J : ℝ := ∑ w, (fac false T p₀ w * X.U w) ^ 2 / mass p₀ π₀ w
  have J0 : 0 ≤ J := Finset.sum_nonneg fun w _ => div_nonneg (sq_nonneg _) (pp w).le
  obtain ⟨c, c0, hc⟩ := rl_numbers J0 d0
  have G0 := X.gain
  set G := ∑ w, fac false T q₀ w * X.U w * rl_ev (mass p₀ π₀) (mass q₀ π₀) w
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have b0 : 0 < Real.sqrt b := Real.sqrt_pos.2 (by linarith)
  refine ⟨c / Real.sqrt b * t * G, by positivity, fun n hn => ?_⟩
  obtain ⟨δ, hδ, dp, dd, s1, s2⟩ := hc n b hn hb
  have key := rl_master fit eq ep eπ rp rπ hV X (fun θ : World unitInterval T => runsLaw b θ.1.1 θ.2.1 θ.2.2)
    (fun θ => rl_runs_prob b θ) (fun p' π' w => ∏ j, mass p' π' (w j)) (fun θ => rfl)
    (fun p' π' h1 h2 w => Finset.prod_nonneg fun j _ => mass_nonneg h1 h2 _)
    (by rw [← Fintype.sum_pow, mass_sum T _ _ rp rπ, one_pow]) (fun w hw => absurd hw (Finset.prod_pos fun j _ => pp _).ne')
    t0 t1 ht dp.le (by linarith) (best δ dp.le dd) (X.chi_runs rp rπ pp t0.le t1 dp.le (by linarith) b hb rfl s1) s2 hα.le hα' hβ.le hβ'
  refine le_trans (le_of_eq ?_) key
  rw [hδ]; ring

end
end Full
