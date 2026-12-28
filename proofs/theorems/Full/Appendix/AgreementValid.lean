import Full.Appendix.AgreementSys

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

instance ta_sum_discrete (T : Tree) : DiscreteMeasurableSpace (Path T ⊕ TaEnt T) :=
  ⟨fun _ => measurableSet_sum_iff.2 ⟨.of_discrete, .of_discrete⟩⟩

abbrev TaRef (𝒳 : Type) (T : Tree) := 𝒳 × (Path T ⊕ TaEnt T) → ℝ
def TaRef.f (φ : TaRef 𝒳 T) (x : 𝒳) (w : Path T) : ℝ := φ (x, .inl w)
def TaRef.u (φ : TaRef 𝒳 T) (x : 𝒳) (e : TaEnt T) : ℝ := φ (x, .inr e)

def ta_R (j : ℝ) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (q : Dyn 𝒳 T) (φ : TaRef 𝒳 T) (x : 𝒳) : ℝ :=
  ∑ w, mass (p.tab x) (π.tab x) w * (φ.f x w - j * ta_dst T (ta_ent T (π.tab x) (q.tab x)) (φ.u x) w)

def ta_Q (φ : TaRef 𝒳 T) (x : 𝒳) : ℝ := ∑ w, ta_prd T (φ.u x) w * φ.f x w

section
variable {φ : TaRef 𝒳 T} (mφ : Measurable φ) (hφ : ∀ y, φ y ∈ Set.Icc (0:ℝ) 1)

include mφ in
theorem TaRef.f_meas (w : Path T) : Measurable fun x => φ.f x w := slice_meas mφ (Sum.inl w)
include mφ in
theorem TaRef.u_meas : Measurable fun x => φ.u x := Measurable.of_eval fun e => slice_meas mφ (Sum.inr e)

include mφ in
theorem ta_Q_meas : Measurable (ta_Q φ) :=
  Finset.measurable_fun_sum _ fun w _ => ((ta_prd_meas T w).comp (TaRef.u_meas mφ)).mul (TaRef.f_meas mφ w)

include hφ in
theorem ta_Q_abs (x : 𝒳) : |ta_Q φ x| ≤ Fintype.card (Path T) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _w : Path T, (1:ℝ) := Finset.sum_le_sum fun w _ => by
        have h1 := ta_prd_unit T (φ.u x) (fun e => hφ _) w
        have h2 : φ.f x w ∈ Set.Icc (0:ℝ) 1 := hφ _
        rw [abs_mul]; exact mul_le_one_real (unit_abs h1) (abs_nonneg _) (unit_abs h2)
    _ = _ := by simp

theorem ta_ent_tab_meas (π : Pol 𝒳 T) (q : Dyn 𝒳 T) : Measurable fun x => ta_ent T (π.tab x) (q.tab x) :=
  Measurable.of_eval fun e => (ta_ent_meas T e).comp (π.meas.prodMk q.meas)

include mφ in
theorem ta_dst_tab_meas (π : Pol 𝒳 T) (q : Dyn 𝒳 T) (w : Path T) :
    Measurable fun x => ta_dst T (ta_ent T (π.tab x) (q.tab x)) (φ.u x) w :=
  (ta_dst_meas T w).comp ((ta_ent_tab_meas π q).prodMk (TaRef.u_meas mφ))

include hφ in
theorem ta_dst_tab_mem (π : Pol 𝒳 T) (q : Dyn 𝒳 T) (x : 𝒳) (w : Path T) :
    ta_dst T (ta_ent T (π.tab x) (q.tab x)) (φ.u x) w ∈ Set.Icc (0:ℝ) (Fintype.card (TaEnt T)) := by
  have hb := ta_ent_unit T _ _ (π.rows x) (q.rows x)
  refine ⟨ta_dst_nonneg _ _ _ _, (ta_dst_lip T _ _ hb (fun e => hφ _) w).trans ?_⟩
  calc _ ≤ ∑ _e : TaEnt T, (1:ℝ) := Finset.sum_le_sum fun e _ => (diff_unit (hb e) (hφ (x, Sum.inr e))).2
    _ = _ := by simp

include mφ hφ in
theorem ta_R_int {j : ℝ} (hj : 0 ≤ j) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    Integrable (ta_R j p π q φ) μ := by
  unfold ta_R
  refine integrable_finsetSum _ fun w _ => Integrable.of_bound
    ((p.mass_meas π w).mul ((TaRef.f_meas mφ w).sub ((ta_dst_tab_meas mφ π q w).const_mul j))).aestronglyMeasurable
    (1 + j * Fintype.card (TaEnt T)) (.of_forall fun x => ?_)
  have h1 := mass_nonneg (p.rows x) (π.rows x) w
  have h2 := mass_le_one (p.rows x) (π.rows x) w
  have h3 : φ.f x w ∈ Set.Icc (0:ℝ) 1 := hφ _
  have h4 := ta_dst_tab_mem hφ π q x w
  have h5 := mul_nonneg hj h4.1
  have h6 := mul_le_mul_of_nonneg_left h4.2 hj
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
  refine (mul_le_of_le_one_left (abs_nonneg _) h2).trans (abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩)

include mφ hφ in
theorem ta_Q_int (ν : Measure 𝒳) [IsProbabilityMeasure ν] : Integrable (ta_Q φ) ν :=
  Integrable.of_bound (ta_Q_meas mφ).aestronglyMeasurable (Fintype.card (Path T)) (.of_forall fun x => ta_Q_abs hφ x)

include mφ hφ in

theorem ta_valid {N : ℕ} (hT : ∀ w, steps T w ≤ N) {j : ℝ} (hj : 0 < j) (μ ν : Measure 𝒳) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (q : Dyn 𝒳 T) :
    ∫ x, ta_R j p π q φ x ∂μ - ∫ x, ta_Q φ x ∂ν - Fintype.card (Path T) * Real.sqrt (2 ^ N / j) ≤
      tv (law μ p π) (law ν q π) := by
  set η := Real.sqrt (2 ^ N / j) with hη
  have η0 : 0 ≤ η := Real.sqrt_nonneg _
  have ηsq : η ^ 2 = 2 ^ N / j := Real.sq_sqrt (by positivity)

  let good : 𝒳 × Path T → Prop := fun y => |mass (q.tab y.1) (π.tab y.1) y.2 - ta_prd T (φ.u y.1) y.2| ≤ η
  have mgood : MeasurableSet {y | good y} := by
    refine measurableSet_le ?_ measurable_const
    exact (meas_uncurry (f := fun x w => mass (q.tab x) (π.tab x) w - ta_prd T (φ.u x) w) fun w =>
      (q.mass_meas π w).sub ((ta_prd_meas T w).comp (TaRef.u_meas mφ))).abs
  classical
  let G : 𝒳 × Path T → ℝ := fun y => if good y then φ.f y.1 y.2 else 0
  have mG : Measurable G := Measurable.ite mgood (meas_uncurry (f := fun x w => φ.f x w) (TaRef.f_meas mφ)) measurable_const
  have hG : ∀ y, G y ∈ Set.Icc (0:ℝ) 1 := fun y => by
    simp only [G]; split_ifs
    · exact hφ _
    · simp
  refine le_trans ?_ (test_le_tv (law μ p π) (law ν q π) mG hG)
  rw [int_law μ p π mG fun y => unit_abs (hG y), int_law ν q π mG fun y => unit_abs (hG y)]
  have j1 := fiber_int μ (g := fun x w => G (x, w)) (p.mass_meas π) (fun x => mass_nonneg (p.rows x) (π.rows x))
    (fun x => mass_le_one (p.rows x) (π.rows x)) (fun w => slice_meas mG w) fun x w => unit_abs (hG (x, w))
  have j2 := fiber_int ν (g := fun x w => G (x, w)) (q.mass_meas π) (fun x => mass_nonneg (q.rows x) (π.rows x))
    (fun x => mass_le_one (q.rows x) (π.rows x)) (fun w => slice_meas mG w) fun x w => unit_abs (hG (x, w))
  have a1 : ∫ x, ta_R j p π q φ x ∂μ ≤ ∫ x, ∑ w, mass (p.tab x) (π.tab x) w * G (x, w) ∂μ := by
    refine integral_mono (ta_R_int mφ hφ hj.le p π q μ) j1 fun x => Finset.sum_le_sum fun w _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg (p.rows x) (π.rows x) w)
    have h3 : φ.f x w ∈ Set.Icc (0:ℝ) 1 := hφ _
    have h4 := (ta_dst_tab_mem hφ π q x w).1
    by_cases h : good (x, w)
    · rw [show G (x, w) = φ.f x w from ite_eq_left h]
      linarith [mul_nonneg hj.le h4]
    · rw [show G (x, w) = 0 from ite_eq_right h]
      have h5 : η < |mass (q.tab x) (π.tab x) w - ta_prd T (φ.u x) w| := not_le.1 h
      have h6 := ta_prd_sq T _ _ (ta_ent_unit T _ _ (π.rows x) (q.rows x)) (fun e => hφ (x, Sum.inr e)) w
      rw [ta_ent_prd] at h6
      set D := ta_dst T (ta_ent T (π.tab x) (q.tab x)) (φ.u x) w
      have h7 : (2:ℝ) ^ N / j < 2 ^ N * D := by
        calc (2:ℝ) ^ N / j = η ^ 2 := ηsq.symm
          _ < |mass (q.tab x) (π.tab x) w - ta_prd T (φ.u x) w| ^ 2 := pow_lt_pow_left₀ h5 η0 two_ne_zero
          _ = _ := sq_abs _
          _ ≤ 2 ^ steps T w * D := h6
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hT w)) h4
      have h8 : 1 < j * D := by
        have p0 : (0:ℝ) < 2 ^ N := by positivity
        rw [div_lt_iff₀ hj] at h7
        nlinarith
      linarith [h3.2]
  have a2 : ∫ x, ∑ w, mass (q.tab x) (π.tab x) w * G (x, w) ∂ν ≤ ∫ x, ta_Q φ x ∂ν + Fintype.card (Path T) * η := by
    have : ∫ x, (ta_Q φ x + Fintype.card (Path T) * η) ∂ν = ∫ x, ta_Q φ x ∂ν + Fintype.card (Path T) * η := by
      rw [integral_add (ta_Q_int mφ hφ ν) (integrable_const _)]; simp
    rw [← this]
    refine integral_mono j2 ((ta_Q_int mφ hφ ν).add (integrable_const _)) fun x => ?_
    have e : (Fintype.card (Path T) : ℝ) * η = ∑ _w : Path T, η := by simp
    change ∑ w, mass (q.tab x) (π.tab x) w * G (x, w) ≤ ta_Q φ x + Fintype.card (Path T) * η
    rw [e, ta_Q, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := ta_prd_unit T (φ.u x) (fun e => hφ _) w
    have h3 : φ.f x w ∈ Set.Icc (0:ℝ) 1 := hφ _
    by_cases h : good (x, w)
    · rw [show G (x, w) = φ.f x w from ite_eq_left h]
      have h5 := (abs_le.1 (show |mass (q.tab x) (π.tab x) w - ta_prd T (φ.u x) w| ≤ η from h)).2
      nlinarith [h3.1, h3.2, mul_le_mul_of_nonneg_right h5 h3.1, mul_le_mul_of_nonneg_left h3.2 η0]
    · rw [show G (x, w) = 0 from ite_eq_right h, mul_zero]
      exact add_nonneg (mul_nonneg h1.1 h3.1) η0
  linarith
end

end Full
