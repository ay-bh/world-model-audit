import Full.Appendix.FiniteLowerSix
import Full.Appendix.FiniteLowerMix

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

theorem tl_line_diff (c : Bool) : ∀ (T : Tree) (r u : Tab T) (w : Path T), Differentiable ℝ fun t => fac c T (Tab.line t T r u) w
  | .leaf, _, _, _ => by
    change Differentiable ℝ fun _ : ℝ => (1:ℝ)
    exact differentiable_const _
  | .node b k f, r, u, ⟨i, w⟩ => by
    have ih := tl_line_diff c (f i) (r.2 i) (u.2 i) w
    have h1 : Differentiable ℝ fun t : ℝ => if b = c then r.1 i + t * u.1 i else 1 := by
      by_cases hb : b = c
      · simp only [ite_eq_left hb]; fun_prop
      · simp only [ite_eq_right hb]; fun_prop
    exact h1.mul ih

theorem tl_line_supp (c : Bool) (t : ℝ) : ∀ (T : Tree) (r u : Tab T) (w : Path T), Tab.Supp T r u → fac c T r w = 0 →
    fac c T (Tab.line t T r u) w = 0
  | .leaf, _, _, _, _, h => h
  | .node b k f, r, u, ⟨i, w⟩, hs, h => by
    have e := fac_node c b f (Tab.line t (.node b k f) r u) i w
    refine e.trans ?_
    rw [fac_node] at h
    rcases mul_eq_zero.1 h with h1 | h1
    · by_cases hb : b = c
      · rw [ite_eq_left hb] at h1 ⊢
        change (r.1 i + t * u.1 i) * _ = 0
        rw [h1, hs.1 i h1]; ring
      · rw [ite_eq_right hb] at h1; exact absurd h1 one_ne_zero
    · have := tl_line_supp c t (f i) (r.2 i) (u.2 i) w (hs.2 i) h1
      change _ * fac c (f i) (Tab.line t (f i) (r.2 i) (u.2 i)) w = 0
      rw [this, mul_zero]

variable {T : Tree}

theorem tl_mass_supp (t : ℝ) {p π a b : Tab T} (ha : Tab.Supp T p a) (hb : Tab.Supp T π b) {w : Path T} (h : mass p π w = 0) :
    mass (Tab.line t T p a) (Tab.line t T π b) w = 0 := by
  unfold mass at h ⊢
  rcases mul_eq_zero.1 h with h | h
  · rw [tl_line_supp _ t _ _ _ _ ha h, zero_mul]
  · rw [tl_line_supp _ t _ _ _ _ hb h, mul_zero]

theorem tl_mass_lip (p π a b : Tab T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w,
    |mass (Tab.line t T p a) (Tab.line t T π b) w - mass p π w| ≤ K * t := by
  have each : ∀ w, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), |mass (Tab.line t T p a) (Tab.line t T π b) w - mass p π w| ≤ K * t := by
    intro w
    have d : DifferentiableAt ℝ (fun t => mass (Tab.line t T p a) (Tab.line t T π b) w) 0 :=
      ((tl_line_diff false T p a w).mul (tl_line_diff true T π b w)) 0
    obtain ⟨K, K0, hK⟩ := d.isBigO_sub.exists_nonneg
    refine ⟨K, K0, ?_⟩
    filter_upwards [hK.bound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht h0
    have h0' : (0:ℝ) < t := h0
    rw [tl_line_zero, tl_line_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0'] at ht
    exact ht
  choose K K0 hK using each
  refine ⟨∑ w, K w, Finset.sum_nonneg fun w _ => K0 w, ?_⟩
  filter_upwards [eventually_all.2 hK, self_mem_nhdsWithin] with t ht h0 w
  have h0' : (0:ℝ) < t := h0
  exact (ht w).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun w _ => K0 w) (Finset.mem_univ w)) h0'.le)

theorem tl_pow_small {x δ : ℝ} (x0 : 0 ≤ 1 + x) {n : ℕ} (h : n * x ≤ Real.log (1 + 4 * δ ^ 2)) : (1 + x) ^ n ≤ 1 + 4 * δ ^ 2 := by
  calc (1 + x) ^ n ≤ Real.exp x ^ n := pow_le_pow_left₀ x0 (by linarith [Real.add_one_le_exp x]) n
    _ = Real.exp (n * x) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (Real.log (1 + 4 * δ ^ 2)) := Real.exp_le_exp.2 h
    _ = _ := Real.exp_log (by positivity)

theorem tl_bad_par {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
    (v0 : 0 < ftv (mass p π) (mass q π)) (vH : suppGap q (mass p π) < ftv (mass p π) (mass q π)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ → ∀ n : ℕ, (n:ℝ) < c * (1 / ε ^ 2) →
      tl_Bad hM hq hp hπ δ ε n True := by
  obtain ⟨a, b, c, t₀, hc, ht₀, sa, sb, line⟩ := lemma6 T q p π hq hp hπ v0 vH
  obtain ⟨K, K0, hK⟩ := tl_mass_lip p π a b
  obtain ⟨t₁, ht₁, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hK
  have ht₁' : 0 < t₁ := ht₁
  set K' : ℝ := ∑ w, K ^ 2 / mass p π w with hK'
  have np := fun w => mass_nonneg hp hπ w
  have K'0 : 0 ≤ K' := Finset.sum_nonneg fun w _ => div_nonneg (sq_nonneg _) (np w)
  set lg := Real.log (1 + 4 * δ ^ 2) with hlg
  have lg0 : 0 < lg := Real.log_pos (by nlinarith [sq_pos_of_pos hδ])
  refine ⟨lg * c ^ 2 / (4 * (K' + 1)), c * min t₀ t₁ / 2, by positivity, by have := lt_min ht₀ ht₁'; positivity, fun M hM ε hε hε₀ n hn => ?_⟩
  haveI := uni_prob hM
  have M0 : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  set t := 2 * ε / c with ht
  have t0 : 0 < t := by positivity
  have tm : t ≤ min t₀ t₁ := by rw [ht, div_le_iff₀ hc]; linarith
  obtain ⟨rp, rπ, dec⟩ := line t t0 (tm.trans (min_le_left _ _))
  have lip := sub ⟨t0, tm.trans (min_le_right _ _)⟩
  have lip' : ∀ w, |mass (Tab.line t T p a) (Tab.line t T π b) w - mass p π w| ≤ K * t := lip
  set p' := Tab.line t T p a with hp'
  set π' := Tab.line t T π b with hπ'
  have np' := fun w => mass_nonneg rp rπ w
  let ℓ : Path T → ℝ := fun w => mass p' π' w / mass p π w
  have ℓ0 : ∀ w, 0 ≤ ℓ w := fun w => div_nonneg (np' w) (np w)
  have hℓ : ∀ w, mass p' π' w = mass p π w * ℓ w := by
    intro w
    by_cases h : mass p π w = 0
    · rw [h, zero_mul]; exact tl_mass_supp t sa sb h
    · simp only [ℓ]; field_simp
  have second : ∑ w, mass p π w * (ℓ w * ℓ w) ≤ 1 + K' * t ^ 2 := by
    have e : ∀ w, mass p π w * (ℓ w * ℓ w) = mass p π w * (ℓ w - 1) ^ 2 + 2 * mass p' π' w - mass p π w := fun w => by
      rw [hℓ]; ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mass_sum _ _ _ hp hπ, mass_sum _ _ _ rp rπ, hK', Finset.sum_mul]
    have : ∑ w, mass p π w * (ℓ w - 1) ^ 2 ≤ ∑ w, K ^ 2 / mass p π w * t ^ 2 := by
      refine Finset.sum_le_sum fun w _ => ?_
      rcases (np w).eq_or_lt with h | h
      · rw [← h]; simp
      · have e1 : mass p π w * (ℓ w - 1) ^ 2 = (mass p' π' w - mass p π w) ^ 2 / mass p π w := by
          simp only [ℓ]; field_simp
        rw [e1, div_mul_eq_mul_div, ← mul_pow]
        refine div_le_div_of_nonneg_right ?_ h.le
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (lip' w) 2
    linarith
  have small : (n:ℝ) * (K' * t ^ 2) ≤ lg := by
    have h1 : (n:ℝ) * ε ^ 2 ≤ lg * c ^ 2 / (4 * (K' + 1)) := by
      have := mul_le_mul_of_nonneg_right hn.le (sq_nonneg ε)
      calc _ ≤ _ := this
        _ = _ := by field_simp
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (n:ℝ) * (K' * t ^ 2) = (n:ℝ) * ε ^ 2 * (4 * K') / c ^ 2 := by rw [ht]; field_simp; ring
    rw [h2, div_le_iff₀ (by positivity)]
    have h3 : 0 ≤ (n:ℝ) * ε ^ 2 := by positivity
    nlinarith
  refine ⟨Unit, inferInstance, tl_unif Unit, tl_unif_prob Unit, fun _ => finDesign hM rp rπ, fun _ => ?_, fun _ _ => rfl, fun E hE => ?_,
    fun E _ => measurable_const⟩
  · rw [tl_design_V hM hq rp rπ]
    have : c * t = 2 * ε := by rw [ht]; field_simp
    linarith
  · set P := law (uni M) (.const _ p hp) (.const _ π hπ) with hP
    have e1 : law (uni M) (.const _ p' rp) (.const _ π' rπ) = P.withDensity fun y => ENNReal.ofReal (ℓ y.2) :=
      tl_const_law hM rp rπ hp hπ hℓ
    have key := tl_mix_close P (A := Unit) (ℓ := fun _ y => ℓ y.2) (fun _ y => ℓ0 _)
      (fun _ => e1 ▸ (inferInstance : IsProbabilityMeasure (law (uni M) (.const _ p' rp) (.const _ π' rπ)))) (n := n) hδ.le (by
        simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_unit, Nat.cast_one, one_pow, one_mul]
        rw [hP, tl_int_law hM hp hπ]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel_left₀ _ M0]
        have nn : 0 ≤ ∑ w, mass p π w * (ℓ w * ℓ w) := Finset.sum_nonneg fun w _ => mul_nonneg (np w) (mul_self_nonneg _)
        calc _ ≤ (1 + K' * t ^ 2) ^ n := pow_le_pow_left₀ nn second n
          _ ≤ _ := tl_pow_small (by positivity) small) E
    rw [← e1] at key
    exact key

end Full
