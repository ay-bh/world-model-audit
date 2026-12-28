import Full.BitsRate

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

def est : (T : Tree) → (Path T → ℝ) → Tab T
  | .leaf, _ => ()
  | .node c k f, m => (show Tab (.node c k f) from
      ((if c then fun i => (∑ w : Path (f i), m ⟨i, w⟩) / ∑ i', ∑ w : Path (f i'), m ⟨i', w⟩ else 0),
        fun i => est (f i) fun w => m ⟨i, w⟩))

theorem est_rows : ∀ (T : Tree) (m : Path T → ℝ), (∀ w, 0 < m w) → Rows true T (est T m)
  | .leaf, _, _ => trivial
  | .node c k f, m, hm => by
    refine ⟨?_, fun i => est_rows (f i) _ fun w => hm ⟨i, w⟩⟩
    have pos : ∀ i, 0 < ∑ w : Path (f i), m ⟨i, w⟩ := fun i => Finset.sum_pos (fun w _ => hm _) Finset.univ_nonempty
    have tot : 0 < ∑ i', ∑ w : Path (f i'), m ⟨i', w⟩ := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty
    cases c
    · rfl
    · refine ⟨fun i => div_nonneg (pos i).le tot.le, ?_⟩
      change ∑ i, (∑ w : Path (f i), m ⟨i, w⟩) / _ = 1
      rw [← Finset.sum_div, div_self tot.ne']

theorem est_pos : ∀ (T : Tree) (m : Path T → ℝ), (∀ w, 0 < m w) → ∀ w, 0 < fac true T (est T m) w
  | .leaf, _, _, _ => one_pos
  | .node c k f, m, hm, ⟨i, w⟩ => by
    refine mul_pos ?_ (est_pos (f i) _ (fun w => hm ⟨i, w⟩) w)
    cases c
    · exact one_pos
    · have pos : ∀ i, 0 < ∑ w : Path (f i), m ⟨i, w⟩ := fun i => Finset.sum_pos (fun w _ => hm _) Finset.univ_nonempty
      exact div_pos (pos i) (Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty)

theorem est_meas : ∀ T : Tree, Measurable (est T)
  | .leaf => measurable_const
  | .node c k f => by
    refine Measurable.prodMk ?_ (Measurable.of_eval fun i => ?_)
    · cases c
      · exact measurable_const
      · have hs : ∀ i, Measurable fun m : Path (.node true k f) → ℝ => ∑ w : Path (f i), m ⟨i, w⟩ := fun i =>
          Finset.measurable_fun_sum _ fun w _ => measurable_pi_apply (X := fun _ : Path (.node true k f) => ℝ) ⟨i, w⟩
        have ht : Measurable fun m : Path (.node true k f) → ℝ => ∑ i', ∑ w : Path (f i'), m ⟨i', w⟩ :=
          Finset.measurable_fun_sum _ fun i' _ => hs i'
        exact Measurable.of_eval fun i => (hs i).div ht
    · exact (est_meas (f i)).comp (Measurable.of_eval fun w => measurable_pi_apply (X := fun _ : Path (.node c k f) => ℝ) ⟨i, w⟩)

theorem diff_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {z : E} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (h : g z ≠ 0) : DifferentiableAt ℝ (fun m => f m / g m) z := by
  simp_rw [div_eq_mul_inv]; exact hf.fun_mul (hg.fun_inv h)

theorem est_diff : ∀ (T : Tree) (z : Path T → ℝ), (∀ w, 0 < z w) → ∀ w, DifferentiableAt ℝ (fun m => fac true T (est T m) w) z
  | .leaf, _, _, _ => differentiableAt_const _
  | .node c k f, z, hz, ⟨i, w⟩ => by
    have ap : ∀ y : Path (.node c k f), DifferentiableAt ℝ (fun m : Path (.node c k f) → ℝ => m y) z := fun y => by fun_prop
    have h2 : DifferentiableAt ℝ (fun m : Path (.node c k f) → ℝ => fac true (f i) (est (f i) fun w => m ⟨i, w⟩) w) z := by
      have h3 := est_diff (f i) (fun w => z ⟨i, w⟩) (fun w => hz ⟨i, w⟩) w
      have h4 : DifferentiableAt ℝ (fun (m : Path (.node c k f) → ℝ) (w : Path (f i)) => m ⟨i, w⟩) z :=
        differentiableAt_pi.2 fun w => ap ⟨i, w⟩
      exact DifferentiableAt.comp (f := fun (m : Path (.node c k f) → ℝ) (w : Path (f i)) => m ⟨i, w⟩) z h3 h4
    refine DifferentiableAt.mul ?_ h2
    cases c
    · exact differentiableAt_const _
    · have pos : ∀ i, 0 < ∑ w : Path (f i), z ⟨i, w⟩ := fun i => Finset.sum_pos (fun w _ => hz _) Finset.univ_nonempty
      have tot : 0 < ∑ i', ∑ w : Path (f i'), z ⟨i', w⟩ := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty
      have hs : ∀ i, DifferentiableAt ℝ (fun m : Path (.node true k f) → ℝ => ∑ w : Path (f i), m ⟨i, w⟩) z := fun i =>
        DifferentiableAt.fun_sum fun w _ => ap ⟨i, w⟩
      have ht : DifferentiableAt ℝ (fun m : Path (.node true k f) → ℝ => ∑ i', ∑ w : Path (f i'), m ⟨i', w⟩) z :=
        DifferentiableAt.fun_sum fun i' _ => hs i'
      exact diff_div (hs i) ht tot.ne'

theorem est_design : ∀ (T : Tree) (p π : Tab T), Rows false T p → Rows true T π → (∀ w, 0 < mass p π w) →
    ∀ r : ℝ, 0 < r → ∀ w, fac true T (est T fun w => r * mass p π w) w = fac true T π w
  | .leaf, _, _, _, _, _, _, _, _ => rfl
  | .node c k f, p, π, hp, hπ, pos, r, hr, ⟨i, w⟩ => by
    let a : Fin (k+1) → ℝ := fun i => if c then π.1 i else p.1 i
    have ha0 : ∀ i, 0 ≤ a i := fun i => by
      cases c
      · have h : p.1 ∈ Simplex _ := hp.1
        exact h.1 i
      · have h : π.1 ∈ Simplex _ := hπ.1
        exact h.1 i
    have ha1 : ∑ i, a i = 1 := by
      cases c
      · have h : p.1 ∈ Simplex _ := hp.1
        exact h.2
      · have h : π.1 ∈ Simplex _ := hπ.1
        exact h.2
    have e : ∀ i (w : Path (f i)), mass p π (⟨i, w⟩ : Path (.node c k f)) = a i * mass (p.2 i) (π.2 i) w := fun i w => mass_node f p π i w
    have hb : ∀ i (w : Path (f i)), 0 < a i ∧ 0 < mass (p.2 i) (π.2 i) w := fun i w => by
      have h := pos ⟨i, w⟩
      rw [e] at h
      have h2 := mass_nonneg (hp.2 i) (hπ.2 i) w
      constructor
      · exact lt_of_le_of_ne (ha0 i) fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h
      · exact lt_of_le_of_ne h2 fun h0 => by rw [← h0, mul_zero] at h; exact lt_irrefl _ h
    have ch : (fun w : Path (f i) => r * mass p π (⟨i, w⟩ : Path (.node c k f))) = fun w => (r * a i) * mass (p.2 i) (π.2 i) w := by
      funext w; rw [e]; ring
    have ih := est_design (f i) (p.2 i) (π.2 i) (hp.2 i) (hπ.2 i) (fun w => (hb i w).2) (r * a i)
      (mul_pos hr (hb i w).1) w
    have row : ∀ i, ∑ w : Path (f i), r * mass p π (⟨i, w⟩ : Path (.node c k f)) = r * a i := fun i => by
      simp_rw [e]
      rw [← Finset.mul_sum, ← Finset.mul_sum, mass_sum _ _ _ (hp.2 i) (hπ.2 i), mul_one]
    refine congrArg₂ (· * ·) ?_ ?_
    · cases c
      · rfl
      · change (∑ w : Path (f i), r * mass p π (⟨i, w⟩ : Path (.node true k f))) / (∑ i', ∑ w : Path (f i'), r * mass p π (⟨i', w⟩ : Path (.node true k f))) = π.1 i
        simp_rw [row]
        rw [← Finset.mul_sum, ha1, mul_one, mul_div_cancel_left₀ _ hr.ne']; rfl
    · change fac true (f i) (est (f i) fun w : Path (f i) => r * mass p π (⟨i, w⟩ : Path (.node c k f))) w = _
      rw [ch]; exact ih

theorem fam_lip {J E : Type*} [Finite J] [NormedAddCommGroup E] [NormedSpace ℝ E] {g : J → E → ℝ} {z : E}
    (h : ∀ j, DifferentiableAt ℝ (g j) z) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ m, ‖m - z‖ ≤ δ → ∀ j, |g j m - g j z| ≤ C * ‖m - z‖ := by
  cases nonempty_fintype J
  have h1 : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝 z, |g j m - g j z| ≤ C * ‖m - z‖ := fun j => by
    obtain ⟨C, hC⟩ := (h j).isBigO_sub.bound
    exact ⟨|C|, abs_nonneg _, hC.mono fun m hm => (by simpa using hm : |g j m - g j z| ≤ C * ‖m - z‖).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))⟩
  choose C C0 hC using h1
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hC)
  refine ⟨∑ j, C j, δ / 2, Finset.sum_nonneg fun j _ => C0 j, half_pos d0, fun m hm j => ?_⟩
  have h2 := hδ (y := m) (by rw [dist_eq_norm]; linarith) j
  exact h2.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j)) (norm_nonneg _))

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def par0 (T : Tree) : Par T := ((fun _ => 0, fun _ => 1), (0, 1))

theorem valid0 {W : Target 𝒳 T} (W0 : ∀ μ p π, 0 ≤ W μ p π) : ValidFor W (par0 T) where
  b0 := one_pos
  G0 _ := one_pos
  G1 _ := le_rfl
  F0 _ := le_rfl
  FG _ := by change (0:ℝ) ≤ 1 * 1; norm_num
  ineq μ _ p π M _ _ := by
    have : ∀ x, ∑ w, fac false T (p.tab x) w * ((par0 T).1.1 w * M x w) = 0 := fun x =>
      Finset.sum_eq_zero fun w _ => by change _ * ((0:ℝ) * _) = 0; ring
    simp_rw [this]
    change ∫ _x, (0:ℝ) ∂μ - 0 ≤ _
    rw [integral_zero, sub_zero]; exact W0 _ _ _

open Classical in

def evt (a m G : Path T → ℝ) (w : Path T) : ℝ := if a w * G w < m w then 1 else 0

theorem evt_unit (a m G : Path T → ℝ) (w : Path T) : evt a m G w ∈ Set.Icc (0:ℝ) 1 := by
  unfold evt; split_ifs <;> simp

open Classical in

def thV (a : Path T → ℝ) (m : Path T → ℝ) : Par T :=
  if ∀ w, 0 < m w then
    ((evt a m (fac true T (est T m)), fac true T (est T m)),
      (∑ w, a w * fac true T (est T m) w * evt a m (fac true T (est T m)) w, 1 + ∑ w, 1 / fac true T (est T m) w))
  else par0 T

theorem thV_meas (a : Path T → ℝ) : Measurable (thV a) := by
  have mG : ∀ w, Measurable fun m : Path T → ℝ => fac true T (est T m) w := fun w => (fac_meas true T w).comp (est_meas T)
  have mE : ∀ w, Measurable fun m : Path T → ℝ => evt a m (fac true T (est T m)) w := fun w =>
    Measurable.ite (measurableSet_lt ((mG w).const_mul _) (measurable_pi_apply w)) measurable_const measurable_const
  have ms : MeasurableSet {m : Path T → ℝ | ∀ w, 0 < m w} := by
    rw [show {m : Path T → ℝ | ∀ w, 0 < m w} = ⋂ w, {m | 0 < m w} by ext m; simp]
    exact .iInter fun w => measurableSet_lt measurable_const (measurable_pi_apply w)
  refine Measurable.ite ms ?_ measurable_const
  refine ((Measurable.of_eval mE).prodMk (Measurable.of_eval mG)).prodMk (Measurable.prodMk ?_ ?_)
  · exact Finset.measurable_fun_sum _ fun w _ => ((mG w).const_mul _).mul (mE w)
  · exact measurable_const.add (Finset.measurable_fun_sum _ fun w _ => (mG w).const_div _)

theorem tv_target_nonneg (s : Start 𝒳) (q : Dyn 𝒳 T) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : 0 ≤ V s q μ p π := tv_nonneg _ _

theorem thV_valid {s : Start 𝒳} (hs : ∀ ν, s = .generated ν → IsProbabilityMeasure ν) {q : Dyn 𝒳 T} {q₀ : Tab T}
    (hq : ∀ x, q.tab x = q₀) (m : Path T → ℝ) : ValidFor (V s q) (thV (fac false T q₀) m) := by
  by_cases hm : ∀ w, 0 < m w
  swap
  · have : thV (fac false T q₀) m = par0 T := by unfold thV; rw [ite_eq_right hm]
    rw [this]; exact valid0 (tv_target_nonneg s q)
  set G := fac true T (est T m) with hG
  set F := evt (fac false T q₀) m G with hF
  have e : thV (fac false T q₀) m = ((F, G), (∑ w, fac false T q₀ w * G w * F w, 1 + ∑ w, 1 / G w)) := by
    unfold thV; rw [ite_eq_left hm]
  have rG := est_rows T m hm
  have G0 : ∀ w, 0 < G w := est_pos T m hm
  have G1 : ∀ w, G w ≤ 1 := fac_le_one true T _ rG
  have inv : ∀ w, 1 / G w ≤ ∑ w, 1 / G w := fun w =>
    Finset.single_le_sum (f := fun w => 1 / G w) (fun w _ => (one_div_pos.2 (G0 w)).le) (Finset.mem_univ w)
  have F01 : ∀ w, F w ∈ Set.Icc (0:ℝ) 1 := evt_unit _ _ _
  rw [e]
  refine ⟨?_, G0, G1, fun w => (F01 w).1, fun w => ?_, fun μ _ p π M mM hM => ?_⟩
  · change 0 < 1 + ∑ w, 1 / G w
    have := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => (one_div_pos.2 (G0 w)).le
    linarith
  · change F w ≤ (1 + ∑ w, 1 / G w) * G w
    have h1 : 1 ≤ (1 + ∑ w, 1 / G w) * G w := by
      rw [← div_le_iff₀ (G0 w)]; linarith [inv w]
    exact (F01 w).2.trans h1
  · change ∫ x, ∑ w, fac false T (p.tab x) w * (F w * M x w) ∂μ - ∑ w, fac false T q₀ w * G w * F w ≤ V s q μ p π
    have hν : IsProbabilityMeasure (s.law μ) := by
      cases s with
      | generated ν => exact hs ν rfl
      | recorded => change IsProbabilityMeasure μ; infer_instance

    let D : 𝒳 → Path T → ℝ := fun x w => fac true T (π.tab x) w
    have D0 : ∀ x w, 0 ≤ D x w := fun x w => fac_nonneg true T _ (π.rows x) w
    let g : 𝒳 × Path T → ℝ := fun y => F y.2 * (M y.1 y.2 / D y.1 y.2)
    have mD : ∀ w, Measurable fun x => D x w := fun w => (fac_meas true T w).comp π.meas
    have mg : Measurable g := meas_uncurry (f := fun x w => F w * (M x w / D x w)) fun w => ((mM w).div (mD w)).const_mul _
    have r01 : ∀ x w, M x w / D x w ∈ Set.Icc (0:ℝ) 1 := fun x w =>
      ⟨div_nonneg (hM x w).1 (D0 x w), div_le_one_of_le₀ (hM x w).2.1 (D0 x w)⟩
    have hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1 := fun y =>
      ⟨mul_nonneg (F01 _).1 (r01 _ _).1, mul_le_one_real (F01 _).2 (r01 _ _).1 (r01 _ _).2⟩
    have key := test_le_tv (law μ p π) (law (s.law μ) q π) mg hg
    have ex : ∀ (r : Dyn 𝒳 T) x w, mass (r.tab x) (π.tab x) w * g (x, w) = fac false T (r.tab x) w * (F w * M x w) := fun r x w => by
      change fac false T (r.tab x) w * D x w * (F w * (M x w / D x w)) = _
      rcases (D0 x w).eq_or_lt with h | h
      · have : M x w = 0 := le_antisymm ((hM x w).2.1.trans (le_of_eq h.symm)) (hM x w).1
        rw [this]; simp
      · field_simp
    rw [int_law μ p π mg (fun y => unit_abs (hg y)), int_law (s.law μ) q π mg (fun y => unit_abs (hg y))] at key
    simp_rw [ex, hq] at key
    have qb : ∫ x, ∑ w, fac false T q₀ w * (F w * M x w) ∂(s.law μ) ≤ ∑ w, fac false T q₀ w * G w * F w := by
      obtain ⟨x₀⟩ : Nonempty 𝒳 := by
        by_contra h
        rw [not_nonempty_iff] at h
        have h2 : μ Set.univ = 1 := measure_univ
        rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h2
        exact zero_ne_one h2
      have a0 : ∀ w, 0 ≤ fac false T q₀ w := fac_nonneg false T _ (hq x₀ ▸ q.rows x₀)
      have pt : ∀ x, ∑ w, fac false T q₀ w * (F w * M x w) ≤ ∑ w, fac false T q₀ w * G w * F w := fun x =>
        Finset.sum_le_sum fun w _ => by
          rw [mul_assoc, mul_comm (G w)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM x w).2.2 (F01 w).1) (a0 w)
      have := integral_mono_of_nonneg (μ := s.law μ) (.of_forall fun x => Finset.sum_nonneg fun w _ =>
        mul_nonneg (a0 w) (mul_nonneg (F01 w).1 (hM x w).1)) (integrable_const (∑ w, fac false T q₀ w * G w * F w)) (.of_forall pt)
      simpa using this
    exact (sub_le_sub_left qb _).trans key

theorem thV_near {p₀ π₀ q₀ : Tab T} (hp : Rows false T p₀) (hπ : Rows true T π₀) (hq : Rows false T q₀)
    (pos : ∀ w, 0 < mass p₀ π₀ w) : ∃ C₀ δ₀ B g₀, Near (thV (fac false T q₀)) (mass p₀ π₀) (fac true T π₀)
      (ftv (mass p₀ π₀) (mass q₀ π₀)) C₀ δ₀ B g₀ := by
  obtain ⟨C, δ, C0, d0, lip⟩ := fam_lip (est_diff T (mass p₀ π₀) pos)
  have ez : ∀ w, fac true T (est T (mass p₀ π₀)) w = fac true T π₀ w := fun w => by
    have := est_design T p₀ π₀ hp hπ pos 1 one_pos w
    simpa only [one_mul] using this
  have D0 : ∀ w, 0 < fac true T π₀ w := fun w => by rw [← ez]; exact est_pos T _ pos w
  obtain ⟨w₁, _, h₁⟩ := Finset.exists_min_image Finset.univ (mass p₀ π₀) Finset.univ_nonempty
  obtain ⟨w₂, _, h₂⟩ := Finset.exists_min_image Finset.univ (fac true T π₀) Finset.univ_nonempty
  set a := mass p₀ π₀ w₁
  set g := fac true T π₀ w₂
  have a0 : 0 < a := pos _
  have g0 : 0 < g := D0 _
  let N : ℝ := (Fintype.card (Path T) : ℕ)
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨C + N * (2 + C), min δ (min (a / 2) (g / (2 * (C + 1)))), 1 + N * (2 / g), g / 2,
    by positivity, by positivity, by positivity, fun m hm => ?_⟩
  set e := ‖m - mass p₀ π₀‖ with he
  have e0 : 0 ≤ e := norm_nonneg _
  have m1 : e ≤ δ := hm.trans (min_le_left _ _)
  have m2 : e ≤ a / 2 := hm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have m3 : e ≤ g / (2 * (C + 1)) := hm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have cl : ∀ w, |m w - mass p₀ π₀ w| ≤ e := fun w => norm_le_pi_norm (m - mass p₀ π₀) w
  have pm : ∀ w, 0 < m w := fun w => by
    have h1 := (abs_le.1 (cl w)).1
    have h2 := h₁ w (Finset.mem_univ w)
    change a ≤ _ at h2
    linarith
  set G := fac true T (est T m) with hG
  set F := evt (fac false T q₀) m G with hF
  have eq : thV (fac false T q₀) m = ((F, G), (∑ w, fac false T q₀ w * G w * F w, 1 + ∑ w, 1 / G w)) := by
    unfold thV; rw [ite_eq_left pm]
  have gl : ∀ w, |G w - fac true T π₀ w| ≤ C * e := fun w => by rw [← ez]; exact lip m m1 w
  have gh : C * e ≤ g / 2 := by
    have h1 : C * e ≤ (C + 1) * (g / (2 * (C + 1))) := mul_le_mul (by linarith) m3 e0 (by linarith)
    refine h1.trans (le_of_eq ?_); field_simp
  have Gg : ∀ w, g / 2 ≤ G w := fun w => by
    have h1 := (abs_le.1 (gl w)).1
    have h2 := h₂ w (Finset.mem_univ w)
    change g ≤ _ at h2
    linarith
  rw [eq]
  refine ⟨?_, Gg, fun w => ?_, ?_⟩
  · change 1 + ∑ w, 1 / G w ≤ _
    refine add_le_add_right ?_ 1
    calc ∑ w, 1 / G w ≤ ∑ _w : Path T, 2 / g := Finset.sum_le_sum fun w _ => by
          rw [show 2 / g = 1 / (g / 2) by field_simp]; exact one_div_le_one_div_of_le (by positivity) (Gg w)
      _ = N * (2 / g) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · refine (gl w).trans (mul_le_mul_of_nonneg_right ?_ e0)
    have : 0 ≤ N * (2 + C) := by positivity
    linarith
  · change _ ≤ ∑ w, mass p₀ π₀ w * F w - ∑ w, fac false T q₀ w * G w * F w
    rw [← Finset.sum_sub_distrib]
    have pt : ∀ w, max (mass p₀ π₀ w - mass q₀ π₀ w) 0 - (2 + C) * e ≤ mass p₀ π₀ w * F w - fac false T q₀ w * G w * F w := by
      intro w
      have q0 := fac_nonneg false T q₀ hq w
      have q1 := fac_le_one false T q₀ hq w
      have h1 : fac false T q₀ w * |G w - fac true T π₀ w| ≤ C * e := (mul_le_of_le_one_left (abs_nonneg _) q1).trans (gl w)
      have h2 := abs_le.1 (cl w)
      have h3 : |fac false T q₀ w * G w - mass q₀ π₀ w| ≤ C * e := by
        have : fac false T q₀ w * G w - mass q₀ π₀ w = fac false T q₀ w * (G w - fac true T π₀ w) := by unfold mass; ring
        rw [this, abs_mul, abs_of_nonneg q0]; exact h1
      have h4 := abs_le.1 h3
      by_cases hc : fac false T q₀ w * G w < m w
      · have hF1 : F w = 1 := by rw [hF]; unfold evt; rw [ite_eq_left hc]
        rw [hF1, mul_one, mul_one]
        rcases le_total (mass p₀ π₀ w - mass q₀ π₀ w) 0 with h5 | h5
        · rw [max_eq_right h5]; nlinarith
        · rw [max_eq_left h5]; nlinarith
      · have hF1 : F w = 0 := by rw [hF]; unfold evt; rw [ite_eq_right hc]
        rw [hF1, mul_zero, mul_zero]
        push Not at hc
        rcases le_total (mass p₀ π₀ w - mass q₀ π₀ w) 0 with h5 | h5
        · rw [max_eq_right h5]; have := mul_nonneg C0 e0; nlinarith
        · rw [max_eq_left h5]; have := mul_nonneg C0 e0; nlinarith
    refine le_trans ?_ (Finset.sum_le_sum fun w _ => pt w)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ftv (mass p₀ π₀) (mass q₀ π₀) - (C + N * (2 + C)) * e ≤ ftv (mass p₀ π₀) (mass q₀ π₀) - N * ((2 + C) * e)
    have := mul_nonneg C0 e0
    nlinarith

end Full
