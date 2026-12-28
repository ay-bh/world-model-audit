import Full.Appendix.CubeScore

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def sq_d : Advice Report fun _ => 0 := fun _ => 0
def sq_s : Advice Report fun _ => 0 := fun _ => (1 : Fin 2)

def sq_t : Tab Single := actS fun _ => 1/2

theorem sq_t_rows : Rows true Single sq_t := actS_rows fun _ => ⟨by norm_num, by norm_num⟩

theorem sq_fin (h : Path Report) (a : Fin 2) : fin Report (fun _ => 0) sq_t h a = 1/2 := by
  change bn (1/2) a = 1/2
  fin_cases a
  · change (1:ℝ) - 1/2 = 1/2; norm_num
  · rfl

def sq_F (w : Path Single) : ℝ := lift Report (fun _ => 0) (cmpF sq_d sq_s (fin Report (fun _ => 0) sq_t)) w

theorem sq_F_eq (w : Path Single) : sq_F w = 1 + 2 * sq_f w := by
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  have e : sq_F (gl o a y) = cmpF sq_d sq_s (fin Report (fun _ => 0) sq_t) ⟨o, ()⟩ a y :=
    lift_glue Report (fun _ => 0) (cmpF sq_d sq_s (fin Report (fun _ => 0) sq_t)) ⟨o, ()⟩ a y
  have e2 : cmpF sq_d sq_s (fin Report (fun _ => 0) sq_t) ⟨o, ()⟩ a y
      = 1 + ((if (1 : Fin 2) = a ∧ y = 1 then 1 else 0) + (if (0 : Fin 2) = a ∧ y = 0 then 1 else 0)) / (1/2) :=
    congrArg (fun z : ℝ => 1 + ((if (1 : Fin 2) = a ∧ y = 1 then 1 else 0) + (if (0 : Fin 2) = a ∧ y = 0 then 1 else 0)) / z) (sq_fin ⟨o, ()⟩ a)
  rw [e, e2, sq_f_gl]
  fin_cases a <;> fin_cases y <;> norm_num

def sq_θ : Par Single := ((sq_F, fun _ => 1/2), (2, 6))

theorem sq_θ_valid {𝒳 : Type} [MeasurableSpace 𝒳] : ValidFor (Loss (S := Report) (K := fun _ => 0) fun _ : 𝒳 => sq_d) sq_θ := by
  have eG : ∀ w, fac true Single sq_t w = 1/2 := sq_half
  have g0 : ∀ h a, 0 < fin Report (fun _ => 0) sq_t h a := fun h a => by
    have := sq_fin h a
    change fin Report (fun _ => 0) sq_t h a = 1/2 at this
    rw [this]; norm_num
  refine ⟨by change (0:ℝ) < 6; norm_num, fun w => by change (0:ℝ) < 1/2; norm_num, fun w => by change (1/2:ℝ) ≤ 1; norm_num,
    fun w => ?_, fun w => ?_, fun μ _ p π M mM hM => ?_⟩
  · change 0 ≤ sq_F w
    rw [sq_F_eq]; linarith [(sq_f_mem w).1]
  · change sq_F w ≤ 6 * (1/2)
    rw [sq_F_eq]; linarith [(sq_f_mem w).2]
  · change ∫ x, ∑ w, fac false Single (p.tab x) w * (sq_F w * M x w) ∂μ - 2 ≤ ∫ x, lossAt sq_d (p.tab x) (π.tab x) ∂μ
    have mL : Measurable fun x => lossAt sq_d (p.tab x) (π.tab x) := lossAt_meas (d := fun _ => sq_d) (fun _ => measurable_const) p.meas π.meas
    have iL : Integrable (fun x => lossAt sq_d (p.tab x) (π.tab x)) μ := Integrable.of_bound mL.aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_of_nonneg (lossAt_nonneg _ (p.rows x) (π.rows x))]; exact lossAt_le_one _ (p.rows x) (π.rows x))
    have h1 : ∫ x, ∑ w, fac false Single (p.tab x) w * (sq_F w * M x w) ∂μ ≤ ∫ x, (2 + lossAt sq_d (p.tab x) (π.tab x)) ∂μ :=
      integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun w _ =>
        mul_nonneg (fac_nonneg false _ _ (p.rows x) w) (mul_nonneg (by rw [sq_F_eq]; linarith [(sq_f_mem w).1]) (hM x w).1)) ((integrable_const 2).add iL)
        (.of_forall fun x => loss_point (p.rows x) (π.rows x) sq_t_rows g0 sq_d sq_s fun w => by
          have := hM x w
          rw [eG]; exact this)
    rw [integral_add (integrable_const 2) iL] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith

variable {k : ℕ} (hk : 0 < k)

def sq_SD (k : ℕ) (y : Cub 48 × Path Single) : ℝ := sS k sq_θ y - 2

theorem sq_up' {h : ℕ} (hk : 0 < k) (e : k = 2 * h) : up k (1/2) = 1/2 := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  have e2 : (k:ℝ) * (1/2) = (h : ℕ) := by rw [e]; push_cast; ring
  unfold up
  rw [e2, Nat.ceil_natCast, ← e2]; field_simp

include hk
theorem sq_SD_eq {h : ℕ} (e : k = 2 * h) (y : Cub 48 × Path Single) : sq_SD k y = 2 * sq_f y.2 - 1 := by
  change sq_F y.2 * ((1/2) / up k (1/2)) - 2 = _
  rw [sq_up' hk e, sq_F_eq]; norm_num; ring

theorem sq_SD_mem {h : ℕ} (e : k = 2 * h) (y : Cub 48 × Path Single) : sq_SD k y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [sq_SD_eq hk e]
  have h1 := sq_f_mem y.2
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

omit hk in
theorem sq_SD_meas : Measurable (sq_SD k) := (sS_meas' k sq_θ).sub_const _

theorem sq_validD {h : ℕ} (e : k = 2 * h) (μ : Measure (Cub 48)) [IsProbabilityMeasure μ] (p : Dyn (Cub 48) Single) (π : Pol (Cub 48) Single) :
    ∫ y, sq_SD k y ∂law μ p π - (∑ i : Fin k, ∫ y, sZ k sq_θ i (bit π (i / k) y) y ∂law μ p π) / k
      ≤ Loss (S := Report) (K := fun _ => 0) (advice sqQ) μ p π := by
  have h1 := corrected_le (sq_θ_valid (𝒳 := Cub 48)) hk μ p π
  have ea : advice (S := Report) (K := fun _ => 0) sqQ = fun _ => sq_d := sq_advice sq_ne48
  rw [ea]
  refine le_trans (le_of_eq ?_) h1
  have i1 : Integrable (sS (𝒳 := Cub 48) k sq_θ) (law μ p π) := by
    have h2 : Integrable (fun y => sq_SD k y + 2) (law μ p π) :=
      (Integrable.of_bound sq_SD_meas.aestronglyMeasurable 1 (.of_forall fun y => abs_le.2 (sq_SD_mem hk e y))).add (integrable_const _)
    refine h2.congr (.of_forall fun y => ?_)
    unfold sq_SD; ring
  have e1 : ∫ y, sq_SD k y ∂law μ p π = mS k sq_θ (law μ p π) - 2 := by
    unfold sq_SD mS
    rw [integral_sub i1 (integrable_const _)]; simp
  rw [e1]
  change _ = mS k sq_θ (law μ p π) - mZ k sq_θ π (law μ p π) / k - 2
  unfold mZ tZ; ring

theorem sq_ZD_mem (i : ℕ) (χ : Bool) (y : Cub 48 × Path Single) : sZ k sq_θ i χ y ∈ Set.Icc (0:ℝ) 6 :=
  ⟨(sq_θ_valid (𝒳 := Cub 48)).sZ_nonneg k i χ y, (sq_θ_valid (𝒳 := Cub 48)).sZ_le hk i χ y⟩

omit hk in
theorem sq_ZD_meas (i : ℕ) {X : Type} [MeasurableSpace X] {χ : X → Bool} {y : X → Cub 48 × Path Single} (hχ : Measurable χ) (hy : Measurable y) :
    Measurable fun x => sZ k sq_θ i (χ x) (y x) := by
  have h := (sZ_meas (𝒳 := Cub 48) (T := Single) k i).comp (((measurable_const (a := sq_θ)).prodMk hy).prodMk hχ)
  exact h

omit hk in
theorem sq_ZD0 (i : Fin k) (y : Cub 48 × Path Single) : sZ k sq_θ i (bit sqπ ((i:ℕ) / k) y) y = 0 := by
  change sq_F y.2 * (k * chg k (1/2) i (bit sqπ ((i:ℕ) / k) y)) = 0
  rw [sq_chg0]; ring

theorem sq_meanD {h : ℕ} (e : k = 2 * h) : 0.0874 ≤ ∫ y, sq_SD k y ∂law volume sqP sqπ := by
  refine sq_valD.trans (le_of_eq ?_)
  have h1 : Loss (S := Report) (K := fun _ => 0) (advice sqQ) volume sqP sqπ = ∫ x : Cub 48, wD' 0 (sq_a x) := sq_D sq_ne48 sq_sgn0
  rw [h1, int_law volume sqP sqπ (sq_SD_meas (k := k)) (c := 1) fun y => abs_le.2 (sq_SD_mem hk e y)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e2 : ∀ w, mass (sqP.tab x) (sqπ.tab x) w * sq_SD k (x, w)
      = mass (sqP.tab x) (sqπ.tab x) w * sq_f w * 2 - mass (sqP.tab x) (sqπ.tab x) w := fun w => by
    rw [sq_SD_eq hk e]; ring
  change wD' 0 (sq_a x) = ∑ w, mass (sqP.tab x) (sqπ.tab x) w * sq_SD k (x, w)
  simp_rw [e2]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mass_sum _ _ _ (sqP.rows x) (sqπ.rows x), sq_tab, sq_ptab, sq_mean_f]
  unfold wD' xV xP so
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end Full
