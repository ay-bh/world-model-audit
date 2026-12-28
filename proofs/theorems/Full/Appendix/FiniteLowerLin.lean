import Full.Appendix.FiniteLowerMix

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem tl_obs_convex : ∀ (T : Tree) (p q : Tab T), Rows false T p → Rows false T q → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∃ r, Rows false T r ∧ ∀ w, fac false T r w = a * fac false T p w + b * fac false T q w
  | .leaf, _, _, _, _, a, b, _, _, hab => ⟨(), trivial, fun _ => by change (1:ℝ) = a * 1 + b * 1; linarith⟩
  | .node true k f, p, q, hp, hq, a, b, ha, hb, hab => by
    choose r hr er using fun i => tl_obs_convex (f i) (p.2 i) (q.2 i) (hp.2 i) (hq.2 i) a b ha hb hab
    refine ⟨((0 : Fin (k+1) → ℝ), r), ⟨by simp, hr⟩, ?_⟩
    rintro ⟨i, w⟩
    have e1 := fac_node false true f p i w
    have e2 := fac_node false true f q i w
    have e3 := fac_node false true f (show Tab (.node true k f) from ((0 : Fin (k+1) → ℝ), r)) i w
    simp only [Bool.true_eq_false, ite_false, one_mul] at e1 e2 e3
    rw [e1, e2]
    exact e3.trans (er i w)
  | .node false k f, p, q, hp, hq, a, b, ha, hb, hab => by
    have rp : p.1 ∈ Simplex _ := by simpa using hp.1
    have rq : q.1 ∈ Simplex _ := by simpa using hq.1
    have n1 := fun i => mul_nonneg ha (rp.1 i)
    have n2 := fun i => mul_nonneg hb (rq.1 i)
    have ex : ∀ i, ∃ r, Rows false (f i) r ∧ ∀ w, (a * p.1 i + b * q.1 i) * fac false (f i) r w
        = a * p.1 i * fac false (f i) (p.2 i) w + b * q.1 i * fac false (f i) (q.2 i) w := by
      intro i
      by_cases h : a * p.1 i + b * q.1 i = 0
      · have h1 : a * p.1 i = 0 := by linarith [n1 i, n2 i]
        have h2 : b * q.1 i = 0 := by linarith [n1 i, n2 i]
        exact ⟨p.2 i, hp.2 i, fun w => by rw [h1, h2]; ring⟩
      · have hs : 0 ≤ a * p.1 i + b * q.1 i := add_nonneg (n1 i) (n2 i)
        obtain ⟨r, hr, er⟩ := tl_obs_convex (f i) (p.2 i) (q.2 i) (hp.2 i) (hq.2 i) (a * p.1 i / (a * p.1 i + b * q.1 i))
          (b * q.1 i / (a * p.1 i + b * q.1 i)) (div_nonneg (n1 i) hs) (div_nonneg (n2 i) hs) (by rw [← add_div, div_self h])
        refine ⟨r, hr, fun w => ?_⟩
        rw [er]; field_simp
    choose r hr er using ex
    refine ⟨((fun i => a * p.1 i + b * q.1 i : Fin (k+1) → ℝ), r), ⟨?_, hr⟩, ?_⟩
    · simp only [ite_true]
      refine ⟨fun i => add_nonneg (n1 i) (n2 i), ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, rp.2, rq.2]; linarith
    · rintro ⟨i, w⟩
      have e1 := fac_node false false f p i w
      have e2 := fac_node false false f q i w
      have e3 := fac_node false false f (show Tab (.node false k f) from ((fun i => a * p.1 i + b * q.1 i : Fin (k+1) → ℝ), r)) i w
      simp only [ite_true] at e1 e2 e3
      rw [e1, e2]
      refine e3.trans ((er i w).trans ?_)
      ring

variable {T : Tree}

theorem tl_bad_lin {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
    (v0 : 0 < ftv (mass p π) (mass q π)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ → ∀ n : ℕ, (n:ℝ) < c * (1 / ε) →
      tl_Bad hM hq hp hπ δ ε n True := by
  set v := ftv (mass p π) (mass q π) with hv
  refine ⟨δ * v / 2, v / 4, by positivity, by positivity, fun M hM ε hε hε₀ n hn => ?_⟩
  haveI := uni_prob hM
  set t := 2 * ε / v with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 / 2 := by rw [ht, div_le_iff₀ v0]; linarith
  obtain ⟨r, hr, er⟩ := tl_obs_convex T p q hp hq (1 - t) t (by linarith) t0.le (by ring)
  have em : ∀ w, mass r π w = (1 - t) * mass p π w + t * mass q π w := fun w => by unfold mass; rw [er]; ring
  have nt : (n:ℝ) * t ≤ δ := by
    have h1 : (n:ℝ) * ε ≤ δ * v / 2 := by
      have := mul_le_mul_of_nonneg_right hn.le hε.le
      calc _ ≤ _ := this
        _ = _ := by field_simp
    rw [ht, mul_div_assoc', div_le_iff₀ v0]; linarith
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ => finDesign hM hr hπ, fun _ => ?_, fun _ _ => rfl, fun E hE => ?_,
    fun E _ => measurable_const⟩
  · rw [tl_design_V hM hq hr hπ]
    have : ftv (mass r π) (mass q π) = (1 - t) * v := by
      rw [hv]; unfold ftv
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [em, mul_max_zero (by linarith)]; congr 1; ring
    rw [this]
    have : t * v = 2 * ε := by rw [ht]; field_simp
    linarith
  · rw [lintegral_const, measure_univ, mul_one]
    change _ ≤ (Measure.pi fun _ : Fin n => law (uni M) (.const _ r hr) (.const _ π hπ)) E + _
    set P := law (uni M) (.const _ p hp) (.const _ π hπ) with hP
    set P' := law (uni M) (.const _ r hr) (.const _ π hπ) with hP'
    let ℓ : Path T → ℝ := fun w => mass p π w / mass r π w
    have np := fun w => mass_nonneg hp hπ w
    have nq := fun w => mass_nonneg hq hπ w
    have nr := fun w => mass_nonneg hr hπ w
    have hℓ : ∀ w, mass p π w = mass r π w * ℓ w := by
      intro w
      by_cases h : mass r π w = 0
      · have : (1 - t) * mass p π w = 0 := le_antisymm (by rw [← h, em]; nlinarith [nq w]) (mul_nonneg (by linarith) (np w))
        rw [h, zero_mul]; exact (mul_eq_zero.1 this).resolve_left (by linarith)
      · simp only [ℓ]; field_simp
    have ℓ0 : ∀ w, 0 ≤ ℓ w := fun w => div_nonneg (np w) (nr w)
    have ℓ1 : ∀ w, (1 - t) * ℓ w ≤ 1 := by
      intro w
      rcases (nr w).eq_or_lt with h | h
      · simp [ℓ, ← h]
      · simp only [ℓ]
        rw [mul_div_assoc', div_le_one h, em]; nlinarith [nq w]
    have e1 : P = P'.withDensity fun y => ENNReal.ofReal (ℓ y.2) := tl_const_law hM hp hπ hr hπ hℓ
    haveI : IsProbabilityMeasure (P'.withDensity fun y => ENNReal.ofReal (ℓ y.2)) := e1 ▸ (inferInstance : IsProbabilityMeasure P)
    have mℓ : Measurable fun y : Fin M × Path T => ℓ y.2 := .of_discrete
    have e2 : (Measure.pi fun _ : Fin n => P) E = ENNReal.ofReal (∫ w in E, ∏ i, ℓ (w i).2 ∂(Measure.pi fun _ : Fin n => P')) := by
      rw [e1]; exact prod_dens P' mℓ Integrable.of_finite (fun y => ℓ0 _) hE
    have s0 : 0 ≤ ∫ w in E, ∏ i, ℓ (w i).2 ∂(Measure.pi fun _ : Fin n => P') :=
      setIntegral_nonneg hE fun w _ => Finset.prod_nonneg fun i _ => ℓ0 _
    have e3 : (Measure.pi fun _ : Fin n => P).real E = ∫ w in E, ∏ i, ℓ (w i).2 ∂(Measure.pi fun _ : Fin n => P') := by
      rw [measureReal_def, e2, ENNReal.toReal_ofReal s0]
    have b1 : (1 - t) ^ n * (Measure.pi fun _ : Fin n => P).real E ≤ (Measure.pi fun _ : Fin n => P').real E := by
      rw [e3, ← integral_const_mul]
      calc _ ≤ ∫ _w in E, (1:ℝ) ∂(Measure.pi fun _ : Fin n => P') := by
            refine integral_mono Integrable.of_finite Integrable.of_finite fun w => ?_
            change (1 - t) ^ n * ∏ i, ℓ (w i).2 ≤ 1
            have : (1 - t) ^ n * ∏ i, ℓ (w i).2 = ∏ i, ((1 - t) * ℓ (w i).2) := by
              rw [Finset.prod_mul_distrib]; simp
            rw [this]
            exact Finset.prod_le_one₀ (fun i _ => mul_nonneg (by linarith) (ℓ0 _)) fun i _ => ℓ1 _
        _ = _ := by simp
    have b2 : 1 - n * t ≤ (1 - t) ^ n := by
      have := one_add_mul_le_pow (a := -t) (by linarith) n
      have e : (1:ℝ) + -t = 1 - t := by ring
      rw [e] at this; linarith
    have b3 : (Measure.pi fun _ : Fin n => P).real E ≤ 1 := measureReal_le_one
    have b4 : 0 ≤ (Measure.pi fun _ : Fin n => P).real E := measureReal_nonneg
    have b5 : (Measure.pi fun _ : Fin n => P).real E ≤ (Measure.pi fun _ : Fin n => P').real E + δ := by
      have h1 := mul_le_mul_of_nonneg_right b2 b4
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← ofReal_measureReal, ← ofReal_measureReal (s := E) (μ := Measure.pi fun _ : Fin n => P'),
      ← ENNReal.ofReal_add measureReal_nonneg hδ.le]
    exact ENNReal.ofReal_le_ofReal b5

end Full
