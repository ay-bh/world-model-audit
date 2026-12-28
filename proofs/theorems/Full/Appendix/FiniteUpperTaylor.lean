import Full.Appendix.FiniteUpperEst

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

theorem tu_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {z : E} (h : ContDiffAt ℝ 2 f z) :
    ∃ (A : E →L[ℝ] ℝ) (K δ : ℝ), 0 ≤ K ∧ 0 < δ ∧ ∀ y, ‖y - z‖ ≤ δ → |f y - f z - A (y - z)| ≤ K * ‖y - z‖ ^ 2 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, lip⟩ := h1.exists_lipschitzOnWith
  have h2 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 f y := h.eventually (by norm_num)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and ht)
  refine ⟨fderiv ℝ f z, K, δ / 2, K.2, by positivity, fun y hy => ?_⟩
  have zt : z ∈ t := (hδ z (Metric.mem_ball_self δ0)).2
  have sub : ∀ x ∈ Metric.closedBall z ‖y - z‖, x ∈ Metric.ball z δ := fun x hx => by
    rw [Metric.mem_ball]; exact lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (by linarith)
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f z) (C := K * ‖y - z‖)
    (s := Metric.closedBall z ‖y - z‖) (x := z) (y := y) (fun x hx => (hδ x (sub x hx)).1.differentiableAt (by norm_num))
    (fun x hx => ?_) (convex_closedBall _ _) (Metric.mem_closedBall_self (norm_nonneg _)) (by rw [Metric.mem_closedBall, dist_eq_norm])
  · rw [Real.norm_eq_abs] at key
    refine key.trans (le_of_eq (by ring))
  · have := lip.dist_le_mul x (hδ x (sub x hx)).2 z zt
    rw [dist_eq_norm] at this
    refine this.trans ?_
    gcongr
    exact Metric.mem_closedBall.1 hx

theorem tu_local {T : Tree} {p π q : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (hq : Rows false T q) (F : Path T → Prop)
    [DecidablePred F] (hF : ∀ w, F w → 0 < mass p π w) :
    ∃ (A : (Aug (reps 1) T → ℝ) →L[ℝ] ℝ) (K : ℝ), 0 ≤ K ∧ ∀ (p' π' q' : Tab T), Rows false T p' → Rows true T π' → Rows false T q' →
      ∀ r t : ℝ, 0 ≤ r → 0 ≤ t →
        t * (∑ w, if F w then mass q' π' w else 0) ≤ (∑ w, if F w then mass q π w else 0) * t
          + A ((fun a => r * augMass (reps 1) T p' π' q' a) - augMass (reps 1) T p π q)
          + K * (∑ a, (r * augMass (reps 1) T p' π' q' a - augMass (reps 1) T p π q a) ^ 2 + (t - 1) ^ 2) := by
  classical
  set u := augMass (reps 1) T p π q with hu
  have eu : (fun a => (1:ℝ) * augMass (reps 1) T p π q a) = u := by funext a; rw [one_mul]
  let σ : (Aug (reps 1) T → ℝ) → ℝ := fun y => ∑ w, if F w then tu_est T y w else 0
  have sm : ContDiffAt ℝ 2 σ u := by
    refine ContDiffAt.sum fun w _ => ?_
    split_ifs with h
    · rw [← eu]; exact tu_est_smooth T p π q hp hπ hq 1 one_pos w (hF w h)
    · exact contDiffAt_const
  obtain ⟨A, K₀, δ₀, hK, hδ₀, tay⟩ := tu_taylor sm

  let run : (Aug (reps 1) T → ℝ) → Path T → ℝ := fun y w => ∑ a, y a * if Aug.run T a = w then 1 else 0
  have runs : ∀ (p' π' q' : Tab T), Rows false T p' → Rows true T π' → Rows false T q' → ∀ (r : ℝ) w,
      run (fun a => r * augMass (reps 1) T p' π' q' a) w = r * mass p' π' w := fun p' π' q' h1 h2 h3 r w => by
    have := augMass_run (e := reps 1) T p' π' q' h1 h2 h3 fun v => if v = w then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have ev : ∀ᶠ y in 𝓝 u, ∀ w, F w → 0 < run y w := by
    rw [eventually_all]
    intro w
    by_cases h : F w
    · have c : Continuous fun y => run y w := by fun_prop
      have e : run u w = mass p π w := by rw [← eu, runs p π q hp hπ hq, one_mul]
      filter_upwards [c.continuousAt.eventually (lt_mem_nhds (show 0 < run u w by rw [e]; exact hF w h))] with y hy _
      exact hy
    · exact .of_forall fun y h' => absurd h' h
  obtain ⟨δ₁, hδ₁, near⟩ := Metric.eventually_nhds_iff_ball.1 ev
  set δ := min δ₀ (δ₁ / 2) with hδ
  have δ0 : 0 < δ := lt_min hδ₀ (by positivity)
  have eσ : σ u = ∑ w, if F w then mass q π w else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with h
    · rw [← eu]; exact tu_est_design T p π q hp hπ hq 1 one_pos w (hF w h)
    · rfl
  set s := ∑ w, (if F w then mass q π w else 0) with hs
  have unit : ∀ (q' π' : Tab T), Rows false T q' → Rows true T π' → (∑ w, if F w then mass q' π' w else 0) ∈ Set.Icc (0:ℝ) 1 := by
    intro q' π' h1 h2
    refine ⟨Finset.sum_nonneg fun w _ => ?_, ?_⟩
    · split_ifs
      · exact mass_nonneg h1 h2 w
      · exact le_rfl
    · rw [← mass_sum T q' π' h1 h2]
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs
      · exact le_rfl
      · exact mass_nonneg h1 h2 w
  have s01 : s ∈ Set.Icc (0:ℝ) 1 := unit q π hq hπ
  set a := ‖A‖ with ha
  have a0 : 0 ≤ a := norm_nonneg _
  refine ⟨A, 1 + (a + K₀ * δ) ^ 2 + K₀ + 2 / δ ^ 2 + a / δ, by positivity, fun p' π' q' h1 h2 h3 r t r0 t0 => ?_⟩
  set y : Aug (reps 1) T → ℝ := fun a => r * augMass (reps 1) T p' π' q' a with hy
  set S := ∑ w, (if F w then mass q' π' w else 0) with hS
  have S01 : S ∈ Set.Icc (0:ℝ) 1 := unit q' π' h3 h2
  set N := ‖y - u‖ with hN
  have N0 : 0 ≤ N := norm_nonneg _
  have D : N ^ 2 ≤ ∑ a, (y a - u a) ^ 2 := by
    have : N ≤ Real.sqrt (∑ a, (y a - u a) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      exact Finset.single_le_sum (f := fun a => (y a - u a) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)
    calc N ^ 2 ≤ Real.sqrt (∑ a, (y a - u a) ^ 2) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have AN : |A (y - u)| ≤ a * N := by
    have := A.le_opNorm (y - u); rwa [Real.norm_eq_abs] at this
  set D2 := ∑ a, (y a - u a) ^ 2 with hD2
  have D0 : 0 ≤ D2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have sq0 := sq_nonneg (t - 1)
  have k1 : 0 ≤ (a + K₀ * δ) ^ 2 := sq_nonneg _
  have k2 : 0 ≤ 2 / δ ^ 2 := by positivity
  have k3 : 0 ≤ a / δ := by positivity
  have an := (abs_le.1 AN).1
  change t * S ≤ s * t + A (y - u) + (1 + (a + K₀ * δ) ^ 2 + K₀ + 2 / δ ^ 2 + a / δ) * (D2 + (t - 1) ^ 2)
  rcases le_or_gt N δ with hc | hc
  ·
    have pos := near y (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt (hc.trans (min_le_right _ _)) (by linarith))
    have e : σ y = S := by
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with h
      · have h4 := pos w h
        rw [hy, runs p' π' q' h1 h2 h3] at h4
        have m0 := mass_nonneg h1 h2 w
        have h5 : 0 < r := pos_of_mul_pos_left h4 m0
        have h6 : 0 < mass p' π' w := pos_of_mul_pos_right h4 r0
        exact tu_est_design T p' π' q' h1 h2 h3 r h5 w h6
      · rfl
    have t1 := tay y (hc.trans (min_le_left _ _))
    rw [e, eσ] at t1
    have t2 : |S - s| ≤ (a + K₀ * δ) * N := by
      have := abs_add_le (S - s - A (y - u)) (A (y - u))
      rw [sub_add_cancel] at this
      have : K₀ * N ^ 2 ≤ K₀ * δ * N := by rw [mul_assoc, pow_two]; gcongr
      nlinarith
    have t3 : (t - 1) * (S - s) ≤ (t - 1) ^ 2 + (a + K₀ * δ) ^ 2 * N ^ 2 := by
      have h7 : (t - 1) * (S - s) ≤ |t - 1| * ((a + K₀ * δ) * N) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; gcongr
      have h8 := two_mul_le_add_sq |t - 1| ((a + K₀ * δ) * N)
      rw [sq_abs, mul_pow] at h8
      have : 0 ≤ |t - 1| * ((a + K₀ * δ) * N) := by positivity
      linarith
    have t4 := (abs_le.1 t1).2
    have g1 : (a + K₀ * δ) ^ 2 * N ^ 2 ≤ (a + K₀ * δ) ^ 2 * D2 := by gcongr
    have g2 : K₀ * N ^ 2 ≤ K₀ * D2 := by gcongr
    have g3 : 0 ≤ (2 / δ ^ 2 + a / δ) * (D2 + (t - 1) ^ 2) := by positivity
    have g4 : 0 ≤ ((a + K₀ * δ) ^ 2 + K₀) * (t - 1) ^ 2 := by positivity
    nlinarith
  ·
    have g0 : 1 ≤ N ^ 2 / δ ^ 2 := by rw [le_div_iff₀ (by positivity), one_mul]; gcongr
    have g1 : t * S ≤ 2 + (t - 1) ^ 2 := by nlinarith [S01.1, S01.2, sq_nonneg (t - 1 - 1/2)]
    have g2 : (2:ℝ) ≤ 2 / δ ^ 2 * D2 := by
      calc (2:ℝ) ≤ 2 * (N ^ 2 / δ ^ 2) := by linarith
        _ = 2 / δ ^ 2 * N ^ 2 := by ring
        _ ≤ _ := by gcongr
    have g3 : a * N ≤ a / δ * D2 := by
      calc a * N ≤ a / δ * N ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ δ0, pow_two, ← mul_assoc]; gcongr
        _ ≤ _ := by gcongr
    have g4 : 0 ≤ s * t := mul_nonneg s01.1 t0
    have g5 : 0 ≤ ((a + K₀ * δ) ^ 2 + K₀) * (D2 + (t - 1) ^ 2) := by positivity
    have g6 : 0 ≤ (2 / δ ^ 2 + a / δ) * (t - 1) ^ 2 := by positivity
    nlinarith

end Full
