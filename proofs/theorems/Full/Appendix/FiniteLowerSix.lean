import Full.Appendix.FiniteLowerOpt

open scoped BigOperators Topology
open Filter

noncomputable section
namespace Full

theorem tl_sep {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J] (L : Ω → (J → ℝ) →ₗ[ℝ] ℝ) (lo hi : Ω → ℝ)
    (hno : ∀ f, lo ≤ f → f ≤ hi → ∃ x, ∑ w, f w * L w x ≠ 0) :
    ∃ (x : J → ℝ) (η : ℝ), 0 < η ∧ ∀ f, lo ≤ f → f ≤ hi → ∑ w, f w * L w x ≤ -η := by
  let Φ : (Ω → ℝ) → J → ℝ := fun f j => ∑ w, f w * L w (Pi.single j 1)
  have hL : ∀ w (x : J → ℝ), L w x = ∑ j, x j * L w (Pi.single j 1) := fun w x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (Pi.single j (x j) : J → ℝ) = x j • Pi.single j (1:ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  have hΦ : ∀ f x, ∑ w, f w * L w x = ∑ j, x j * Φ f j := fun f x => by
    simp only [Φ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hL w x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  let ΦL : (Ω → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := Φ
      map_add' := fun f g => by
        funext j; simp only [Φ, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        funext j; simp only [Φ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have cv : Convex ℝ (ΦL '' Set.Icc lo hi) := (convex_Icc lo hi).linear_image ΦL
  have cp : IsCompact (ΦL '' Set.Icc lo hi) := isCompact_Icc.image (LinearMap.continuous_of_finiteDimensional ΦL)
  have nz : (0 : J → ℝ) ∉ ΦL '' Set.Icc lo hi := by
    rintro ⟨f, hf, h0⟩
    obtain ⟨x, hx⟩ := hno f hf.1 hf.2
    apply hx
    rw [hΦ]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : Φ f j = 0 := congrFun h0 j
    rw [this, mul_zero]
  obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point cv cp.isClosed nz
  rw [map_zero] at h2
  refine ⟨fun j => φ (Pi.single j 1), -u, by linarith, fun f hl hh => ?_⟩
  have h3 := h1 (Φ f) ⟨f, ⟨hl, hh⟩, rfl⟩
  have h4 : φ (Φ f) = ∑ j, φ (Pi.single j 1) * Φ f j := by
    conv_lhs => rw [← Finset.univ_sum_single (Φ f)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (Pi.single j (Φ f j) : J → ℝ) = Φ f j • Pi.single j (1:ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  rw [hΦ, ← h4, neg_neg]; exact h3.le

theorem tl_pos_part {g : ℝ → ℝ} {L ε : ℝ} (hg : HasDerivAt g L 0) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), max (g t) 0 ≤ max (g 0) 0 +
      t * ((if 0 < g 0 then 1 else if g 0 < 0 then 0 else if 0 < L then 1 else 0) * L) + ε * t := by
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), |g t - g 0 - t * L| ≤ ε * t := by
    have := (hasDerivAt_iff_isLittleO.1 hg).def hε
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht h0
    have h0' : (0:ℝ) < t := h0
    simpa [Real.norm_eq_abs, abs_of_pos h0'] using ht
  have hc : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rcases lt_trichotomy (g 0) 0 with h | h | h
  · have h2 := hc.eventually (gt_mem_nhds h)
    filter_upwards [h2, self_mem_nhdsWithin] with t ht h0
    have h0' : (0:ℝ) < t := h0
    rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, max_eq_right ht.le, max_eq_right h.le, zero_mul, mul_zero]
    positivity
  · filter_upwards [h1, self_mem_nhdsWithin] with t ht h0
    have h0' : (0:ℝ) < t := h0
    rw [h] at ht ⊢
    rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), max_self, zero_add]
    have ht2 := (abs_le.1 ht).2
    have hεt : 0 < ε * t := by positivity
    by_cases hL : 0 < L
    · rw [ite_eq_left hL, one_mul]
      exact max_le (by linarith) (by positivity)
    · rw [ite_eq_right hL, zero_mul, mul_zero, zero_add]
      have : t * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0'.le (not_lt.1 hL)
      exact max_le (by linarith) hεt.le
  · have h2 := hc.eventually (lt_mem_nhds h)
    filter_upwards [h1, h2] with t ht h3
    rw [ite_eq_left h, max_eq_left h3.le, max_eq_left h.le, one_mul]
    have ht2 := (abs_le.1 ht).2
    linarith

def tl_grad {T : Tree} (p q π : Tab T) (w : Path T) : (tl_Co T ⊕ tl_Co T → ℝ) →ₗ[ℝ] ℝ where
  toFun x := mass p π w * (tl_sc false T p (fun j => x (.inl j)) w + tl_sc true T π (fun j => x (.inr j)) w)
    - mass q π w * tl_sc true T π (fun j => x (.inr j)) w
  map_add' x y := by
    have h1 : (fun j => (x + y) (Sum.inl j)) = (fun j => x (Sum.inl j)) + fun j => y (Sum.inl j) := rfl
    have h2 : (fun j => (x + y) (Sum.inr j)) = (fun j => x (Sum.inr j)) + fun j => y (Sum.inr j) := rfl
    rw [h1, h2, tl_sc_add, tl_sc_add]; ring
  map_smul' a x := by
    have h1 : (fun j => (a • x) (Sum.inl j)) = a • fun j => x (Sum.inl j) := rfl
    have h2 : (fun j => (a • x) (Sum.inr j)) = a • fun j => x (Sum.inr j) := rfl
    rw [h1, h2, tl_sc_smul, tl_sc_smul, RingHom.id_apply, smul_eq_mul]; ring

theorem tl_no_dir {T : Tree} {p q π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
    (V0 : 0 < ftv (mass p π) (mass q π)) {f : Path T → ℝ}
    (lo : ∀ w, (if mass q π w < mass p π w then 1 else 0) ≤ f w) (hi : ∀ w, f w ≤ if mass p π w < mass q π w then 0 else 1)
    (h0 : ∀ x, ∑ w, f w * tl_grad p q π w x = 0) : ftv (mass p π) (mass q π) ≤ suppGap q (mass p π) := by
  classical
  have np := fun w => mass_nonneg hp hπ w
  have nq := fun w => mass_nonneg hq hπ w
  have f0 : ∀ w, 0 ≤ f w := fun w => le_trans (by split_ifs <;> norm_num) (lo w)
  have f1 : ∀ w, f w ≤ 1 := fun w => (hi w).trans (by split_ifs <;> norm_num)
  have fhi : ∀ w, mass q π w < mass p π w → f w = 1 := fun w h => le_antisymm (f1 w) (by have := lo w; rwa [ite_eq_left h] at this)
  have flo : ∀ w, mass p π w < mass q π w → f w = 0 := fun w h => le_antisymm (by have := hi w; rwa [ite_eq_left h] at this) (f0 w)
  have pay : ∑ w, f w * (mass p π w - mass q π w) = ftv (mass p π) (mass q π) := by
    unfold ftv
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases lt_trichotomy (mass p π w) (mass q π w) with h | h | h
    · rw [flo w h, zero_mul, max_eq_right (by linarith)]
    · rw [h, sub_self, mul_zero, max_self]
    · rw [fhi w h, one_mul, max_eq_left (by linarith)]
  have st : tl_Stat T 1 1 p q π f := by
    intro d e
    have := h0 (Sum.elim d e)
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) this
    change _ = f w * (mass p π w * (tl_sc false T p d w + tl_sc true T π e w) - mass q π w * tl_sc true T π e w)
    ring
  have one : ∀ w, 0 < mass p π w → f w = 1 :=
    tl_stat_one T 1 1 p q π f zero_le_one zero_le_one hp hq hπ st f0 f1 (fun w h => fhi w (by linarith))
      (fun w h => flo w (by linarith)) (by simp only [one_mul]; rw [pay]; exact V0)
  let g : Path T → ℝ := fun w => if 0 < mass p π w then 1 else 0
  have fg : ∀ w, mass p π w = 0 → f w = g w ∨ mass q π w = 0 := fun w h => by
    rcases (nq w).eq_or_lt with h1 | h1
    · exact .inr h1.symm
    · left; rw [flo w (by rw [h]; exact h1)]; simp [g, h]
  have fg1 : ∀ w, 0 < mass p π w → f w = g w := fun w h => by rw [one w h]; simp [g, h]
  have st' : tl_Stat T 1 1 p q π g := by
    intro d e
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (st d e)
    rcases (np w).eq_or_lt with h | h
    · rcases fg w h.symm with h1 | h1
      · rw [h1]
      · rw [← h, h1]; ring
    · rw [fg1 w h]
  have opt := tl_stat_opt T 1 1 p q π g one_pos zero_le_one hp hq hπ st' (fun w h => by simp [g, h]) (fun w h => by simp [g, h])
  have val : ftv (mass p π) (mass q π) = 1 - ∑ w, g w * mass q π w := by
    rw [← pay]
    have e1 : ∑ w, f w * mass p π w = 1 := tl_mean_eq_one np (mass_sum _ _ _ hp hπ) one
    have e2 : ∑ w, f w * mass q π w = ∑ w, g w * mass q π w := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases (np w).eq_or_lt with h | h
      · rcases fg w h.symm with h1 | h1
        · rw [h1]
        · rw [h1, mul_zero, mul_zero]
      · rw [fg1 w h]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, e1, e2]
  haveI : Nonempty {ρ : Tab T // Rows true T ρ} := ⟨⟨π, hπ⟩⟩
  unfold suppGap
  refine le_ciInf fun ρ => ?_
  rw [val]
  have h1 := opt ρ.1 ρ.2
  rw [one_mul, one_mul] at h1
  have h2 : ∑ w, (if 0 < mass p π w then mass q ρ.1 w else 0) = ∑ w, g w * mass q ρ.1 w :=
    Finset.sum_congr rfl fun w _ => by simp only [g]; split_ifs <;> simp
  rw [h2]; linarith

theorem lemma6 : Lemma6 := by
  classical
  intro T q p π hq hp hπ V0 VH
  let lo : Path T → ℝ := fun w => if mass q π w < mass p π w then 1 else 0
  let hi : Path T → ℝ := fun w => if mass p π w < mass q π w then 0 else 1
  obtain ⟨x, η, hη, key⟩ := tl_sep (tl_grad p q π) lo hi (fun f h1 h2 => by
    by_contra hn
    push Not at hn
    exact absurd (tl_no_dir hq hp hπ V0 h1 h2 hn) (not_le.2 VH))
  let a := tl_tan false T p fun j => x (.inl j)
  let b := tl_tan true T π fun j => x (.inr j)
  let g : Path T → ℝ → ℝ := fun w t => mass (Tab.line t T p a) (Tab.line t T π b) w - mass q (Tab.line t T π b) w
  have g0 : ∀ w, g w 0 = mass p π w - mass q π w := fun w => by
    simp only [g]; rw [tl_line_zero, tl_line_zero]
  have hg : ∀ w, HasDerivAt (g w) (tl_grad p q π w x) 0 := by
    intro w
    have d1 := tl_fac_deriv false T p (fun j => x (.inl j)) w
    have d2 := tl_fac_deriv true T π (fun j => x (.inr j)) w
    have d3 := (d1.mul d2).sub (d2.const_mul (fac false T q w))
    refine HasDerivAt.congr_deriv (f := g w) d3 ?_
    rw [tl_line_zero, tl_line_zero]
    change _ = mass p π w * (tl_sc false T p (fun j => x (.inl j)) w + tl_sc true T π (fun j => x (.inr j)) w)
      - mass q π w * tl_sc true T π (fun j => x (.inr j)) w
    unfold mass; ring
  set N : ℝ := (Fintype.card (Path T) : ℝ) with hN
  have N0 : 0 < N := by
    have : 0 < Fintype.card (Path T) := Fintype.card_pos
    rw [hN]; exact_mod_cast this
  have hε : 0 < η / (2 * N) := by positivity
  let F : Path T → ℝ := fun w => if 0 < g w 0 then 1 else if g w 0 < 0 then 0 else if 0 < tl_grad p q π w x then 1 else 0
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), (∀ w, max (g w t) 0 ≤ max (g w 0) 0 + t * (F w * tl_grad p q π w x) + η / (2 * N) * t) ∧
      Rows false T (Tab.line t T p a) ∧ Rows true T (Tab.line t T π b) :=
    (eventually_all.2 fun w => tl_pos_part (hg w) hε).and
      (((tl_tan_rows false T p hp _).filter_mono nhdsWithin_le_nhds).and
        ((tl_tan_rows true T π hπ _).filter_mono nhdsWithin_le_nhds))
  obtain ⟨t₀, ht₀, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
  refine ⟨a, b, η / 2, t₀, by positivity, ht₀, tl_tan_supp _ _ _ _, tl_tan_supp _ _ _ _, fun t h1 h2 => ?_⟩
  obtain ⟨h3, h4, h5⟩ := sub ⟨h1, h2⟩
  refine ⟨h4, h5, ?_⟩
  have hF := key F (fun w => ?_) fun w => ?_
  · calc ftv (mass (Tab.line t T p a) (Tab.line t T π b)) (mass q (Tab.line t T π b)) = ∑ w, max (g w t) 0 := rfl
      _ ≤ ∑ w, (max (g w 0) 0 + t * (F w * tl_grad p q π w x) + η / (2 * N) * t) := Finset.sum_le_sum fun w _ => h3 w
      _ = ftv (mass p π) (mass q π) + t * ∑ w, F w * tl_grad p q π w x + N * (η / (2 * N) * t) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          · congr 1
            exact Finset.sum_congr rfl fun w _ => by rw [g0]
          · simp [hN]
      _ ≤ ftv (mass p π) (mass q π) + t * (-η) + N * (η / (2 * N) * t) := by
          have := mul_le_mul_of_nonneg_left hF h1.le
          linarith
      _ = _ := by field_simp; ring
  · simp only [lo, F, g0]
    split_ifs <;> first | (exfalso; linarith) | norm_num
  · simp only [hi, F, g0]
    split_ifs <;> first | (exfalso; linarith) | norm_num

end Full
