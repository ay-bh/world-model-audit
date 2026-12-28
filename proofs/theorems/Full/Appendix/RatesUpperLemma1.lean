import Full.Appendix.RatesUpperTree

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

section rows
variable {k : ℕ} {a b : Fin (k+1) → ℝ}

theorem ru_rowTV_nonneg (a b : Fin (k+1) → ℝ) (i : Fin (k+1)) : 0 ≤ rowTV k a b i :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem ru_rowSq_nonneg (a b : Fin (k+1) → ℝ) (i : Fin (k+1)) : 0 ≤ rowSq k a b i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ru_unit (ha : a ∈ Simplex (Fin (k+1))) (i : Fin (k+1)) : a i ≤ 1 := by
  rw [← ha.2]; exact Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)

theorem ru_rowTV_le (ha : a ∈ Simplex (Fin (k+1))) (hb : b ∈ Simplex (Fin (k+1))) (i : Fin (k+1)) : rowTV k a b i ≤ 1 := by
  have : ∑ j, |a j - b j| ≤ ∑ j, (a j + b j) := Finset.sum_le_sum fun j _ => by
    rw [abs_le]; constructor <;> linarith [ha.1 j, hb.1 j]
  rw [Finset.sum_add_distrib, ha.2, hb.2] at this
  unfold rowTV; linarith

theorem ru_rowSq_le (ha : a ∈ Simplex (Fin (k+1))) (hb : b ∈ Simplex (Fin (k+1))) (i : Fin (k+1)) : rowSq k a b i ≤ 2 := by
  have : ∑ j, (a j - b j) ^ 2 ≤ ∑ j, (a j + b j) := Finset.sum_le_sum fun j _ => by
    nlinarith [ha.1 j, hb.1 j, ru_unit ha j, ru_unit hb j]
  rw [Finset.sum_add_distrib, ha.2, hb.2] at this
  unfold rowSq; linarith

theorem ru_rowTV_sq (a b : Fin (k+1) → ℝ) (i : Fin (k+1)) : rowTV k a b i ^ 2 ≤ ((k:ℝ) + 1) / 4 * rowSq k a b i := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (k+1)))) (f := fun j => |a j - b j|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  unfold rowTV rowSq
  rw [div_pow]; linarith

theorem ru_rel_mean (ha : a ∈ Simplex (Fin (k+1))) (hb : b ∈ Simplex (Fin (k+1))) (i : Fin (k+1)) :
    ∑ j, a j * max (1 - b j / a j) 0 ≤ rowTV k a b i := by
  have h1 : ∀ j, a j * max (1 - b j / a j) 0 ≤ (|a j - b j| + (a j - b j)) / 2 := fun j => by
    rcases (ha.1 j).eq_or_lt with h | h
    · rw [← h, zero_mul]; linarith [neg_abs_le (0 - b j)]
    · rw [mul_max_of_nonneg _ _ h.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ h.ne']
      exact max_le (by linarith [le_abs_self (a j - b j)]) (by linarith [neg_abs_le (a j - b j)])
  refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ha.2, hb.2, sub_self, add_zero]; rfl

end rows

theorem ru_along_tv_sq {K H : ℕ} (hK : Width true K T) (hH : ∀ w, visits true T w ≤ H) (t u : Tab T) (w : Path T) :
    along true rowTV T t u w ^ 2 ≤ (K:ℝ) * H / 4 * along true rowSq T t u w := by
  have key : ∀ (T : Tree), Width true K T → ∀ (t u : Tab T) (w : Path T),
      along true (fun k a b i => rowTV k a b i ^ 2) T t u w ≤ K / 4 * along true rowSq T t u w := by
    intro T
    induction T with
    | leaf => intro _ _ _ _; change (0:ℝ) ≤ K / 4 * 0; simp
    | node c k f ih =>
      rintro hK t u ⟨i, w⟩
      rw [ru_along_node, ru_along_node, mul_add]
      refine add_le_add ?_ (ih i (hK.2 i) _ _ w)
      cases c
      · simp
      · simp only [ite_true]
        refine (ru_rowTV_sq _ _ i).trans (mul_le_mul_of_nonneg_right ?_ (ru_rowSq_nonneg _ _ i))
        have : (k:ℝ) + 1 ≤ K := by exact_mod_cast hK.1 rfl
        linarith
  have pos : ∀ (T : Tree) (t u : Tab T) (w : Path T), 0 ≤ along true rowSq T t u w := by
    intro T
    induction T with
    | leaf => intro _ _ _; exact le_rfl
    | node c k f ih =>
      rintro t u ⟨i, w⟩
      rw [ru_along_node]
      refine add_nonneg ?_ (ih i _ _ w)
      cases c
      · simp
      · simpa using ru_rowSq_nonneg _ _ i
  have h1 := ru_along_sq rowTV T t u w
  have h2 := key T hK t u w
  have h3 : (visits true T w : ℝ) ≤ H := by exact_mod_cast hH w
  have h4 := pos T t u w
  calc _ ≤ _ := h1
    _ ≤ visits true T w * (K / 4 * along true rowSq T t u w) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ H * (K / 4 * along true rowSq T t u w) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

theorem ru_ratio : ∀ (T : Tree) (t u : Tab T), Rows true T t → Rows true T u → ∀ w,
    max (1 - fac true T u w / fac true T t w) 0 ≤ along true (fun _ a b i => max (1 - b i / a i) 0) T t u w
  | .leaf, _, _, _, _, _ => by
    change max (1 - (1:ℝ) / 1) 0 ≤ 0; simp
  | .node c k f, t, u, ht, hu, ⟨i, w⟩ => by
    have ih := ru_ratio (f i) _ _ (ht.2 i) (hu.2 i) w
    rw [ru_along_node, fac_node, fac_node, mul_div_mul_comm]
    have e0 : 0 ≤ fac true (f i) (u.2 i) w / fac true (f i) (t.2 i) w :=
      div_nonneg (fac_nonneg _ _ _ (hu.2 i) w) (fac_nonneg _ _ _ (ht.2 i) w)
    set e := fac true (f i) (u.2 i) w / fac true (f i) (t.2 i) w
    cases c
    · simpa using ih
    · simp only [ite_true]
      have d0 : 0 ≤ u.1 i / t.1 i := div_nonneg ((show u.1 ∈ Simplex _ from hu.1).1 i) ((show t.1 ∈ Simplex _ from ht.1).1 i)
      refine le_trans ?_ (add_le_add_right ih _)
      set d := u.1 i / t.1 i
      refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
      rcases le_total 1 d with h | h
      · have : 1 - d * e ≤ 1 - e := by nlinarith
        linarith [le_max_left (1 - e) 0, le_max_right (1 - d) 0]
      · have : 1 - d * e ≤ (1 - d) + max (1 - e) 0 := by
          rcases le_total 1 e with h' | h'
          · rw [max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_left (by linarith)]; nlinarith
        linarith [le_max_left (1 - d) 0]

theorem ru_dprod_meas (π : Pol 𝒳 T) : Measurable (Dprod π) :=
  meas_uncurry (f := fun x w => fac true T (π.tab x) w) fun w => (fac_meas true T w).comp π.meas

theorem ru_dprod_nonneg (π : Pol 𝒳 T) (y : 𝒳 × Path T) : 0 ≤ Dprod π y := fac_nonneg _ _ _ (π.rows _) _

def ru_U (π γ : Pol 𝒳 T) (y : 𝒳 × Path T) : ℝ := max (1 - Dprod γ y / Dprod π y) 0

theorem ru_U_meas (π γ : Pol 𝒳 T) : Measurable (ru_U π γ) :=
  (measurable_const.sub ((ru_dprod_meas γ).div (ru_dprod_meas π))).max measurable_const

theorem ru_U_mem (π γ : Pol 𝒳 T) (y : 𝒳 × Path T) : ru_U π γ y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _, max_le (by linarith [div_nonneg (ru_dprod_nonneg γ y) (ru_dprod_nonneg π y)]) zero_le_one⟩

theorem ru_start_prob (s : Start 𝒳) (hs : s.Prob) (μ : Measure 𝒳) [IsProbabilityMeasure μ] : IsProbabilityMeasure (s.law μ) := by
  cases s with
  | generated ν => exact hs ν rfl
  | recorded => assumption

theorem ru_gain (s : Start 𝒳) (hs : s.Prob) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π γ : Pol 𝒳 T)
    {f : 𝒳 × Path T → ℝ} (mf : Measurable f) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) :
    (∫ y, f y ∂law μ p π - ∫ y, f y ∂law (s.law μ) q γ) - V s q μ p π ≤ ∫ y, ru_U π γ y ∂law μ p π := by
  have := ru_start_prob s hs μ
  let g : 𝒳 × Path T → ℝ := fun y => f y * min 1 (Dprod γ y / Dprod π y)
  have mg : Measurable g := mf.mul (measurable_const.min ((ru_dprod_meas γ).div (ru_dprod_meas π)))
  have r0 : ∀ y, 0 ≤ Dprod γ y / Dprod π y := fun y => div_nonneg (ru_dprod_nonneg γ y) (ru_dprod_nonneg π y)
  have hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1 := fun y =>
    ⟨mul_nonneg (hf y).1 (le_min zero_le_one (r0 y)), mul_le_one_real (hf y).2 (le_min zero_le_one (r0 y)) (min_le_left _ _)⟩
  have k1 := test_le_tv (law μ p π) (law (s.law μ) q π) mg hg
  have k2 : ∫ y, f y ∂law μ p π - ∫ y, ru_U π γ y ∂law μ p π ≤ ∫ y, g y ∂law μ p π := by
    rw [← integral_sub (unit_int mf hf _) (unit_int (ru_U_meas π γ) (ru_U_mem π γ) _)]
    refine integral_mono ((unit_int mf hf _).sub (unit_int (ru_U_meas π γ) (ru_U_mem π γ) _)) (unit_int mg hg _) fun y => ?_
    change f y - ru_U π γ y ≤ f y * min 1 (Dprod γ y / Dprod π y)
    unfold ru_U
    have h0 := (hf y).1
    have h1 := (hf y).2
    have := r0 y
    rcases le_total 1 (Dprod γ y / Dprod π y) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
    · rw [min_eq_right h, max_eq_left (by linarith)]; nlinarith
  have k3 : ∫ y, g y ∂law (s.law μ) q π ≤ ∫ y, f y ∂law (s.law μ) q γ := by
    rw [int_law _ q π mg fun y => unit_abs (hg y), int_law _ q γ mf fun y => unit_abs (hf y)]
    have j1 := fiber_int (s.law μ) (g := fun x w => g (x, w)) (q.mass_meas π) (fun x => mass_nonneg (q.rows x) (π.rows x))
      (fun x => mass_le_one (q.rows x) (π.rows x)) (fun w => slice_meas mg w) fun x w => unit_abs (hg (x, w))
    have j2 := fiber_int (s.law μ) (g := fun x w => f (x, w)) (q.mass_meas γ) (fun x => mass_nonneg (q.rows x) (γ.rows x))
      (fun x => mass_le_one (q.rows x) (γ.rows x)) (fun w => slice_meas mf w) fun x w => unit_abs (hf (x, w))
    refine integral_mono j1 j2 fun x => Finset.sum_le_sum fun w _ => ?_
    have a0 := fac_nonneg false T _ (q.rows x) w
    have d0 : 0 ≤ fac true T (π.tab x) w := ru_dprod_nonneg π (x, w)
    have g0 : 0 ≤ fac true T (γ.tab x) w := ru_dprod_nonneg γ (x, w)
    have h : fac true T (π.tab x) w * min 1 (fac true T (γ.tab x) w / fac true T (π.tab x) w) ≤ fac true T (γ.tab x) w := by
      rcases d0.eq_or_lt with h | h
      · rw [← h, zero_mul]; exact g0
      · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) d0).trans (le_of_eq (mul_div_cancel₀ _ h.ne'))
    change fac false T (q.tab x) w * fac true T (π.tab x) w * (f (x, w) * min 1 (fac true T (γ.tab x) w / fac true T (π.tab x) w))
      ≤ fac false T (q.tab x) w * fac true T (γ.tab x) w * f (x, w)
    have := mul_le_mul_of_nonneg_left h (mul_nonneg a0 (hf (x, w)).1)
    linarith
  change _ - tv (law μ p π) (law (s.law μ) q π) ≤ _
  linarith

theorem ru_int_along {g : RowFn} (mg : ∀ k i, Measurable fun y : (Fin (k+1) → ℝ) × (Fin (k+1) → ℝ) => g k y.1 y.2 i) {b : ℝ} (b0 : 0 ≤ b)
    (gb : ∀ k a b' i, a ∈ Simplex (Fin (k+1)) → b' ∈ Simplex (Fin (k+1)) → |g k a b' i| ≤ b) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T)
    (π γ : Pol 𝒳 T) :
    (∃ B, ∀ y : 𝒳 × Path T, |along true g T (π.tab y.1) (γ.tab y.1) y.2| ≤ B) ∧
    Integrable (fun y : 𝒳 × Path T => along true g T (π.tab y.1) (γ.tab y.1) y.2) (law μ p π) ∧
      ∫ y, along true g T (π.tab y.1) (γ.tab y.1) y.2 ∂law μ p π =
        ∫ x, ∑ w, mass (p.tab x) (π.tab x) w * along true g T (π.tab x) (γ.tab x) w ∂μ := by
  obtain ⟨H, _, hH⟩ := ru_visits T
  have hb : ∀ y : 𝒳 × Path T, |along true g T (π.tab y.1) (γ.tab y.1) y.2| ≤ b * H := fun y =>
    (ru_along_abs g T _ _ _).trans (ru_along_le b0 gb hH (π.rows _) (γ.rows _) _)
  exact ⟨⟨_, hb⟩, Integrable.of_bound (ru_along_rule mg π γ).aestronglyMeasurable (b * H) (.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact hb y), int_law μ p π (ru_along_rule mg π γ) hb⟩

theorem ru_rowTV_meas (k : ℕ) (i : Fin (k+1)) : Measurable fun y : (Fin (k+1) → ℝ) × (Fin (k+1) → ℝ) => rowTV k y.1 y.2 i := by
  unfold rowTV; fun_prop
theorem ru_rowSq_meas (k : ℕ) (i : Fin (k+1)) : Measurable fun y : (Fin (k+1) → ℝ) × (Fin (k+1) → ℝ) => rowSq k y.1 y.2 i := by
  unfold rowSq; fun_prop

theorem ru_sq_int {Y : Type*} [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] {g : Y → ℝ} (ig : Integrable g P)
    (ig2 : Integrable (fun y => g y ^ 2) P) : (∫ y, g y ∂P) ^ 2 ≤ ∫ y, g y ^ 2 ∂P := by
  set m := ∫ y, g y ∂P with hm
  have h : 0 ≤ ∫ y, (g y - m) ^ 2 ∂P := integral_nonneg fun y => sq_nonneg _
  have e : (fun y => (g y - m) ^ 2) = fun y => g y ^ 2 - 2 * m * g y + m ^ 2 := by funext y; ring
  have i3 : Integrable (fun y => 2 * m * g y) P := ig.const_mul _
  have i4 : Integrable (fun y => g y ^ 2 - 2 * m * g y) P := ig2.sub i3
  rw [e, integral_add i4 (integrable_const _), integral_sub ig2 i3, integral_const_mul, ← hm] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  nlinarith

theorem lemma1 : Lemma1 := by
  intro 𝒳 _ T s hs q μ _ p π γ f mf hf H K hH hK P U A D₂
  obtain ⟨⟨B1, b1⟩, i1, e1⟩ := ru_int_along (T := T) ru_rowTV_meas zero_le_one (fun k a b i ha hb => by
    rw [abs_of_nonneg (ru_rowTV_nonneg _ _ _)]; exact ru_rowTV_le ha hb i) μ p π γ
  obtain ⟨⟨B2, b2⟩, i2, e2⟩ := ru_int_along (T := T) ru_rowSq_meas zero_le_two (fun k a b i ha hb => by
    rw [abs_of_nonneg (ru_rowSq_nonneg _ _ _)]; exact ru_rowSq_le ha hb i) μ p π γ
  refine ⟨ru_gain s hs q μ p π γ mf hf, ?_, ?_⟩
  · have mr : ∀ k (i : Fin (k+1)), Measurable fun y : (Fin (k+1) → ℝ) × (Fin (k+1) → ℝ) => max (1 - y.2 i / y.1 i) 0 := fun k i => by fun_prop
    obtain ⟨_, i3, e3⟩ := ru_int_along (T := T) (g := fun _ a b i => max (1 - b i / a i) 0) mr zero_le_one (fun k a b i ha hb => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [div_nonneg (hb.1 i) (ha.1 i)]) zero_le_one) μ p π γ
    refine (integral_mono (unit_int (ru_U_meas π γ) (ru_U_mem π γ) _) i3 fun y => ru_ratio T _ _ (π.rows _) (γ.rows _) y.2).trans ?_
    rw [e3]
    change _ ≤ ∫ y, along true rowTV T (π.tab y.1) (γ.tab y.1) y.2 ∂law μ p π
    rw [e1]
    have mm : ∀ {g : RowFn}, (∀ k i, Measurable fun y : (Fin (k+1) → ℝ) × (Fin (k+1) → ℝ) => g k y.1 y.2 i) →
        (∀ k a b' i, a ∈ Simplex (Fin (k+1)) → b' ∈ Simplex (Fin (k+1)) → |g k a b' i| ≤ 1) →
        Integrable (fun x => ∑ w, mass (p.tab x) (π.tab x) w * along true g T (π.tab x) (γ.tab x) w) μ := by
      intro g mg gb
      refine Integrable.of_bound (Finset.measurable_fun_sum _ fun w _ => (p.mass_meas π w).mul
        ((ru_along_meas mg T w).comp (π.meas.prodMk γ.meas))).aestronglyMeasurable H (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ w, mass (p.tab x) (π.tab x) w * H := Finset.sum_le_sum fun w _ => by
            rw [abs_mul, abs_of_nonneg (mass_nonneg (p.rows x) (π.rows x) w)]
            refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg (p.rows x) (π.rows x) w)
            have := (ru_along_abs g T (π.tab x) (γ.tab x) w).trans (ru_along_le zero_le_one gb hH (π.rows _) (γ.rows _) _)
            linarith
        _ = H := by rw [← Finset.sum_mul, mass_sum _ _ _ (p.rows x) (π.rows x), one_mul]
    refine integral_mono (mm mr fun k a b i ha hb => ?_) (mm ru_rowTV_meas fun k a b i ha hb => ?_) fun x => ?_
    · rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [div_nonneg (hb.1 i) (ha.1 i)]) zero_le_one
    · rw [abs_of_nonneg (ru_rowTV_nonneg _ _ _)]; exact ru_rowTV_le ha hb i
    · change ∑ w, _ ≤ ∑ w, _
      rw [ru_row_mean _ T _ _ _ (p.rows x) (π.rows x)]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (ru_along_mono (fun k a b i ha hb => ru_rel_mean ha hb i) T _ _ (π.rows x) (γ.rows x) w) (mass_nonneg (p.rows x) (π.rows x) w)
  · have mA : Measurable A := ru_along_rule ru_rowTV_meas π γ
    have iA2 : Integrable (fun y => A y ^ 2) P := Integrable.of_bound (mA.pow_const 2).aestronglyMeasurable (B1 ^ 2) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (b1 y) 2)
    have h1 := ru_sq_int P i1 iA2
    have h2 : ∫ y, A y ^ 2 ∂P ≤ (K:ℝ) * H / 4 * D₂ := by
      rw [← integral_const_mul]
      exact integral_mono iA2 (i2.const_mul _) fun y => ru_along_tv_sq hK hH _ _ _
    have h3 : 1/2 * Real.sqrt (K * H * D₂) = Real.sqrt ((K:ℝ) * H / 4 * D₂) := by
      have : (K:ℝ) * H / 4 * D₂ = (1/2) ^ 2 * (K * H * D₂) := by ring
      rw [this, Real.sqrt_mul (show (0:ℝ) ≤ (1/2) ^ 2 by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h3]
    exact Real.le_sqrt_of_sq_le (h1.trans h2)

end Full
