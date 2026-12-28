import Full.Appendix.FiniteUpperCombine
import Full.Appendix.FiniteUpperGap

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

theorem tu_upper {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ {S Θ : Type} [MeasurableSpace S] (P : Θ → Measure S) (v : Θ → ℝ) (d : Θ) (h₀ : S → Fin M) (h₁ : S → Fin M × Run1 T)
        (ν μ : Θ → Measure (Fin M)) (q' p' : Θ → Dyn (Fin M) T) (π' : Θ → Pol (Fin M) T),
        (∀ θ, IsProbabilityMeasure (P θ)) → (∀ θ, IsProbabilityMeasure (ν θ)) → (∀ θ, IsProbabilityMeasure (μ θ)) →
        Measurable h₀ → Measurable h₁ → (∀ θ, (P θ).map h₀ = ν θ) →
        (∀ θ, (P θ).map h₁ = augLaw (reps 1) (μ θ) (p' θ) (π' θ) (q' θ)) →
        (∀ θ, v θ = tv (law (μ θ) (p' θ) (π' θ)) (law (ν θ) (q' θ) (π' θ))) →
        ν d = uni M → μ d = uni M → q' d = .const _ q hq → p' d = .const _ p hp → π' d = .const _ π hπ →
        ∃ n ∈ Enough P v d α β ε, (n:ℝ) ≤ C * (1 / ε ^ 2 + Real.sqrt M / ε) := by
  classical
  obtain ⟨C₁, C0, gap⟩ := tu_gap hp hπ hq
  set J : Type := Run1 T ⊕ Option (Run1 T)
  set k : ℝ := ((Fintype.card J : ℕ) : ℝ) with hk
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  set δ := min α β / (k + 1) with hδ
  have ab : 0 < min α β := lt_min hα hβ
  have δ0 : 0 < δ := by positivity
  have δα : δ ≤ α := (div_le_self ab.le (by linarith)).trans (min_le_left _ _)
  have δβ : k * δ ≤ β := by
    have : k * δ ≤ min α β := by rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    exact this.trans (min_le_right _ _)
  obtain ⟨c, c0, col⟩ := lemma3 δ δ0
  set κ := 1 / (C₁ + 1) with hκ
  have κ0 : 0 < κ := by positivity
  have κ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith
  have κC : C₁ * κ ≤ 1 := by rw [hκ, mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨c / κ + 4 / (δ * κ ^ 2) + 1, by positivity, fun M hM ε ε0 ε1 {S Θ} _ P v d h₀ h₁ ν μ q' p' π' hP hν hμ m₀ m₁ e₀ e₁ hv d1 d2 d3 d4 d5 => ?_⟩
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have hu : IsProbabilityMeasure (uni M) := uni_prob hM
  set τ := κ * ε with hτ
  have τ0 : 0 < τ := by positivity
  have τ1 : τ ≤ 1 := by nlinarith
  have x0 : 0 < c * Real.sqrt M / τ + 4 / (δ * τ ^ 2) := by positivity
  refine ⟨⌈c * Real.sqrt M / τ + 4 / (δ * τ ^ 2)⌉₊, ?_, ?_⟩
  · set n := ⌈c * Real.sqrt M / τ + 4 / (δ * τ ^ 2)⌉₊ with hn
    have n0 : 0 < n := Nat.ceil_pos.2 x0
    have n0' : (0:ℝ) < n := Nat.cast_pos.2 n0
    have hle : c * Real.sqrt M / τ + 4 / (δ * τ ^ 2) ≤ n := Nat.le_ceil _
    have y1 : 0 < c * Real.sqrt M / τ := by positivity
    have y2 : 0 < 4 / (δ * τ ^ 2) := by positivity
    obtain ⟨rej, hrej⟩ := col M n τ hM τ0 τ1 (by linarith)
    have ne : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
    have rad : 1 * Real.sqrt (1 / (δ * n)) ≤ τ / 2 := by
      have : 1 / (δ * n) ≤ (τ / 2) ^ 2 := by
        have h4 : 4 / (δ * τ ^ 2) ≤ n := by linarith
        rw [div_le_iff₀ (by positivity)] at h4
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [one_mul]
      calc _ ≤ Real.sqrt ((τ / 2) ^ 2) := by gcongr
        _ = _ := Real.sqrt_sq (by positivity)
    set u := augMass (reps 1) T p π q with hu'
    let m : Θ → Fin M → Run1 T → ℝ := fun θ x a => (augLaw (reps 1) (μ θ) (p' θ) (π' θ) (q' θ)).real {(x, a)}

    refine tu_enough_map (uni M) (P' := fun θ => (P θ).prod (uni M)) (v' := v) (fun θ => θ) (f := fun y => y) measurable_id hP
      (fun θ => Measure.map_id') (fun θ => rfl) ?_
    have hP' : ∀ θ, IsProbabilityMeasure ((P θ).prod (uni M)) := fun θ => by have := hP θ; infer_instance
    have mpf : ∀ θ, MeasurePreserving Prod.fst ((P θ).prod (uni M)) (P θ) := fun θ => by have := hP θ; exact measurePreserving_fst
    have mp1 : ∀ θ, MeasurePreserving h₁ (P θ) (augLaw (reps 1) (μ θ) (p' θ) (π' θ) (q' θ)) := fun θ => ⟨m₁, e₁ θ⟩
    have hA : ∀ θ, IsProbabilityMeasure (augLaw (reps 1) (μ θ) (p' θ) (π' θ) (q' θ)) := fun θ => by
      have := hP θ; rw [← e₁ θ]; infer_instance

    let g : Run1 T → S × Fin M → ℝ := fun a y => if (h₁ y.1).2 = a then 1 else 0
    have mg : ∀ a, Measurable (g a) := fun a =>
      (Measurable.of_discrete (f := fun y : Fin M × Run1 T => if y.2 = a then (1:ℝ) else 0)).comp (m₁.comp measurable_fst)
    have gm : ∀ θ a, ∫ y, g a y ∂((P θ).prod (uni M)) = ∑ x, m θ x a := fun θ a => by
      have := hA θ
      have mp2 := (mp1 θ).comp (mpf θ)
      have h := integral_map (μ := (P θ).prod (uni M)) mp2.measurable.aemeasurable
        (f := fun y : Fin M × Run1 T => if y.2 = a then (1:ℝ) else 0) (by rw [mp2.map_eq]; exact Measurable.of_discrete.aestronglyMeasurable)
      rw [mp2.map_eq, integral_fintype .of_finite, Fintype.sum_prod_type] at h
      refine h.symm.trans (Finset.sum_congr rfl fun x _ => ?_)
      simp [m]
    have freq : ∀ θ a, (Measure.pi fun _ : Fin n => (P θ).prod (uni M)) {w | τ / 2 ≤ |(∑ i, g a (w i)) / n - ∑ x, m θ x a|} ≤ ENNReal.ofReal δ := fun θ a => by
      have := hP' θ
      have h := cheb_avg (ι := Fin n) ((P θ).prod (uni M)) (mg a) one_pos (fun y => by simp only [g]; split_ifs <;> simp) δ0
      rw [Fintype.card_fin, gm θ a] at h
      exact (measure_mono fun w hw => rad.trans hw).trans h

    have c₀ : ∀ θ, _ := fun θ => tu_col_use (rej := rej) hrej ((P θ).prod (uni M)) (X := fun y => h₀ y.1) (m₀.comp measurable_fst)
      (fun x => M * (ν θ).real {x} - 1) fun x => by
        have e : ((P θ).prod (uni M)).map (fun y => h₀ y.1) = ν θ := ((⟨m₀, e₀ θ⟩ : MeasurePreserving h₀ (P θ) (ν θ)).comp (mpf θ)).map_eq
        rw [e]
    have c₁ : ∀ θ a, _ := fun θ a => tu_col_use (rej := rej) hrej ((P θ).prod (uni M)) (X := fun y => tu_mix a (h₁ y.1, y.2))
      ((Measurable.of_discrete (f := tu_mix (M := M) a)).comp ((m₁.comp measurable_fst).prodMk measurable_snd))
      (fun x => M * m θ x a - ∑ x', m θ x' a) fun x => by
        have := hP θ
        have := hA θ
        have a1 : MeasurePreserving (tu_mix (M := M) a) ((augLaw (reps 1) (μ θ) (p' θ) (π' θ) (q' θ)).prod (uni M)) _ := ⟨.of_discrete, rfl⟩
        have e := (a1.comp ((mp1 θ).prod (MeasurePreserving.id (uni M)))).map_eq
        have h := tu_mix_law hM (augLaw (reps 1) (μ θ) (p' θ) (π' θ) (q' θ)) a x
        rw [← e] at h
        exact h
    have md : ∀ x a, M * m d x a = u a := fun x a => by
      simp only [m]
      rw [d2, d3, d4, d5, tu_aug_real, measureReal_def, tu_uni_single, ENNReal.toReal_ofReal (by positivity), ← mul_assoc, mul_one_div,
        div_self M0.ne', one_mul]
      rfl
    have mds : ∀ a, ∑ x, m d x a = u a := fun a => by
      have : (M:ℝ) * ∑ x, m d x a = M * u a := by
        rw [Finset.mul_sum]; simp_rw [md]; simp
      exact mul_left_cancel₀ M0.ne' this
    refine tu_tests (δ := δ) (ι := J) hP' (fun θ => by rw [hv]; exact tv_nonneg _ _)
      (fun j => match j with
        | .inl a => {w | |(∑ i, g a (w i)) / n - u a| ≤ τ / 2}
        | .inr none => {w | rej (fun i => h₀ (w i).1) = false}
        | .inr (some a) => {w | rej (fun i => tu_mix a (h₁ (w i).1, (w i).2)) = false})
      (fun j => ?_)
      (fun j θ => match j with
        | .inl a => |∑ x, m θ x a - u a| ≤ τ
        | .inr none => (∑ x, (M * (ν θ).real {x} - 1) ^ 2) / M ≤ τ
        | .inr (some a) => (∑ x, (M * m θ x a - ∑ x', m θ x' a) ^ 2) / M ≤ τ)
      δ0.le δα δβ (fun j θ => ?_) (fun j => ?_) (fun θ hθ => ?_)
    · rcases j with a | _ | a
      · exact measurableSet_le ((((Finset.measurable_fun_sum _ fun i _ => (mg a).comp (measurable_pi_apply i)).div_const _).sub_const _).abs) measurable_const
      · exact (c₀ d).1
      · exact (c₁ d a).1
    · rcases j with a | _ | a
      · intro h
        have h' : τ < |∑ x, m θ x a - u a| := not_le.1 h
        refine (measure_mono fun w hw => ?_).trans (freq θ a)
        have hw' : |(∑ i, g a (w i)) / n - u a| ≤ τ / 2 := hw
        change τ / 2 ≤ |(∑ i, g a (w i)) / n - ∑ x, m θ x a|
        have h5 := abs_sub_le (∑ x, m θ x a) ((∑ i, g a (w i)) / n) (u a)
        rw [abs_sub_comm (∑ x, m θ x a) ((∑ i, g a (w i)) / n)] at h5
        linarith
      · exact (c₀ θ).2.2
      · exact (c₁ θ a).2.2
    · rcases j with a | _ | a
      · refine (measure_mono fun w hw => ?_).trans (freq d a)
        have hw' : ¬ |(∑ i, g a (w i)) / n - u a| ≤ τ / 2 := hw
        change τ / 2 ≤ |(∑ i, g a (w i)) / n - ∑ x, m d x a|
        rw [mds]; exact (not_le.1 hw').le
      · refine (c₀ d).2.1 fun x => ?_
        rw [d1, measureReal_def, tu_uni_single, ENNReal.toReal_ofReal (by positivity), mul_one_div, div_self M0.ne', sub_self]
      · refine (c₁ d a).2.1 fun x => ?_
        rw [md, mds, sub_self]
    · have key := gap M hM (μ θ) (ν θ) (hμ θ) (hν θ) (p' θ) (π' θ) (q' θ) τ τ0.le τ1 (fun a => hθ (.inl a)) (fun a => hθ (.inr (some a))) (hθ (.inr none))
      have vd : v d = ftv (mass p π) (mass q π) := by rw [hv, d1, d2, d3, d4, d5, tu_design_tv]
      rw [vd, hv]
      refine le_trans ?_ key
      have : C₁ * τ ≤ ε := by rw [hτ, ← mul_assoc]; nlinarith
      linarith
  · have h1 := (Nat.ceil_lt_add_one x0.le).le
    refine h1.trans ?_
    have h2 : 1 ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ ε0.le ε1
    have e1 : c * Real.sqrt M / τ = c / κ * (Real.sqrt M / ε) := by rw [hτ]; field_simp
    have e2 : 4 / (δ * τ ^ 2) = 4 / (δ * κ ^ 2) * (1 / ε ^ 2) := by rw [hτ]; field_simp
    rw [e1, e2]
    have z1 : 0 ≤ c / κ := by positivity
    have z2 : 0 ≤ 4 / (δ * κ ^ 2) := by positivity
    have z3 : 0 ≤ Real.sqrt M / ε := by positivity
    nlinarith [mul_nonneg z1 (zero_le_one.trans h2), mul_nonneg z2 z3]

end Full
