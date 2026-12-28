import Full.Appendix.CubeOrd
import Full.Appendix.LossCor1
import Full.FitLoss

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def sq_grid {k : ℕ} (hk : 0 < k) : Grid k where
  t i := (i : ℕ) / k
  mono i j h := by
    have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
    exact div_lt_div_of_pos_right (Nat.cast_lt.2 h) k0
  zero := by simp
  one := by
    have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
    simp only [Fin.val_last]; exact div_self k0.ne'

def sq_γ (𝒳 : Type) [MeasurableSpace 𝒳] : Pol 𝒳 Single :=
  constRule true 𝒳 (actS fun _ => 1/2) (actS_rows fun _ => ⟨by norm_num, by norm_num⟩)

def sq_f (w : Path Single) : ℝ := lift Report (fun _ => 0) (fun _ (a : Fin 2) o => if a = o then 1 else 0) w

theorem sq_f_gl (o a y : Fin 2) : sq_f (gl o a y) = if a = y then 1 else 0 :=
  lift_glue Report (fun _ => 0) (fun _ (a : Fin 2) o => if a = o then 1 else 0) ⟨o, ()⟩ a y

theorem sq_f_two (w : Path Single) : sq_f w = 0 ∨ sq_f w = 1 := by
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  rw [sq_f_gl]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem sq_f_mem (w : Path Single) : sq_f w ∈ Set.Icc (0:ℝ) 1 := by
  rcases sq_f_two w with h | h <;> rw [h] <;> norm_num

theorem sq_half (w : Path Single) : fac true Single (actS fun _ => 1/2) w = 1/2 := by
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  rw [fac_true_gl]; fin_cases a
  · change (1:ℝ) - 1/2 = 1/2; norm_num
  · rfl

section
variable {𝒳 : Type} [MeasurableSpace 𝒳]

theorem sq_fm : Measurable fun y : 𝒳 × Path Single => sq_f y.2 := (measurable_of_countable sq_f).comp measurable_snd

theorem sq_Dγ (y : 𝒳 × Path Single) : Dprod (sq_γ 𝒳) y = 1/2 := sq_half y.2

theorem sq_mean_f (P : ℝ) (v : Fin 2 → Fin 2 → ℝ) : ∑ w, mass (obsS P v) (actS fun _ => 1/2) w * sq_f w
    = 1/2 + (1 - P) * (v 0 1 - v 0 0) / 2 + P * (v 1 1 - v 1 0) / 2 := by
  rw [sum_single]
  simp only [Fin.sum_univ_two, mass_gl, sq_f_gl, bn_zero, bn_one, Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false]
  ring

end

theorem sq_price (x : Cub 48) : price' .recorded sqQ (sq_γ _) (fun y => sq_f y.2) x = 3/10 - sq_a x ^ 2 / 20 := by
  change ∑ w, mass (obsS (1/2) (yV (sq_a x))) (actS fun _ => 1/2) w * sq_f w = _
  rw [sq_mean_f]
  unfold yV
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem sq_up {k h : ℕ} (hk : 0 < k) (e : k = 2 * h) : (sq_grid hk).up (1/2) = 1/2 := by
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  have hv : (sq_grid hk).t ⟨h, by omega⟩ = 1/2 := by
    change ((h:ℕ):ℝ) / k = 1/2
    rw [div_eq_iff k0.ne', e]; push_cast; ring
  refine le_antisymm ?_ ((sq_grid hk).lo_le_up (by norm_num))
  have := (sq_grid hk).lo_up_le (d := 1/2) (i := ⟨h, by omega⟩) hv.ge
  rwa [hv] at this

variable {k : ℕ} (hk : 0 < k)

def sq_SV (y : Cub 48 × Path Single) : ℝ := lo_S .recorded sqQ (sq_γ _) (fun y => sq_f y.2) (sq_grid hk) y

def sq_ZV (i : Fin k) (χ : Bool) (y : Cub 48 × Path Single) : ℝ := (sq_grid hk).charge i (sq_f y.2) (Dprod (sq_γ _) y) χ

theorem sq_SV_eq {h : ℕ} (e : k = 2 * h) (y : Cub 48 × Path Single) : sq_SV hk y = sq_f y.2 - (3/10 - sq_a y.1 ^ 2 / 20) := by
  unfold sq_SV lo_S
  rw [sq_Dγ, sq_up hk e, sq_price]; norm_num

theorem sq_SV_mem {h : ℕ} (e : k = 2 * h) (y : Cub 48 × Path Single) : sq_SV hk y ∈ Set.Icc (-(3/10) : ℝ) (3/4) := by
  rw [sq_SV_eq hk e]
  have h1 := sq_f_mem y.2
  have h2 := pow_le_one₀ (n := 2) (sq_a_unit y.1).1 (sq_a_unit y.1).2
  have h3 := sq_nonneg (sq_a y.1)
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem sq_rec : (Start.recorded : Start (Cub 48)).Prob := fun _ h => by cases h

theorem sq_SV_meas : Measurable (sq_SV hk) := lo_Sm sq_rec sqQ (sq_γ _) sq_fm (fun y => sq_f_mem y.2) (sq_grid hk)

theorem sq_charge (i : Fin k) (f : ℝ) (χ : Bool) : (sq_grid hk).charge i f (1/2) χ = f * (k * chg k (1/2) i χ) := by
  have et : (sq_grid hk).t i.castSucc = (i:ℕ) / k := rfl
  have es : (sq_grid hk).t i.succ = ((i:ℕ) + 1) / k := by change (((i:ℕ) + 1 : ℕ) : ℝ) / k = _; push_cast; rfl
  unfold Grid.charge chg
  rw [et, es, one_div_div, one_div_div]
  by_cases h : χ = true ∧ (1/2:ℝ) ≤ (i:ℕ) / k
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, by norm_num, h.2⟩]; ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, h'.2.2⟩]; ring

theorem sq_ZV_mem (i : Fin k) (χ : Bool) (y : Cub 48 × Path Single) : sq_ZV hk i χ y ∈ Set.Icc (0:ℝ) 2 := by
  unfold sq_ZV
  rw [sq_Dγ, sq_charge]
  have h1 := sq_f_mem y.2
  have h2 := chg_le hk (show (0:ℝ) < 1/2 by norm_num) i χ
  have h3 : 0 ≤ (k:ℝ) * chg k (1/2) i χ := mul_nonneg (Nat.cast_nonneg _) (chg_nonneg k (by norm_num) _ _)
  exact ⟨mul_nonneg h1.1 h3, (mul_le_of_le_one_left h3 h1.2).trans (by linarith)⟩

theorem sq_ZV_meas (i : Fin k) {X : Type} [MeasurableSpace X] {χ : X → Bool} {y : X → Cub 48 × Path Single} (hχ : Measurable χ) (hy : Measurable y) :
    Measurable fun x => sq_ZV hk i (χ x) (y x) := by
  have h : Measurable fun q : (Cub 48 × Path Single) × Bool => sq_ZV hk i q.2 q.1 := measurable_from_prod_countable_left fun c =>
    (sq_grid hk).lo_charge_meas i sq_fm (lo_Dm (sq_γ _)) measurable_const
  exact h.comp (hy.prodMk hχ)

theorem sq_validV (μ : Measure (Cub 48)) [IsProbabilityMeasure μ] (p : Dyn (Cub 48) Single) (π : Pol (Cub 48) Single) :
    ∫ y, sq_SV hk y ∂law μ p π - (∑ i : Fin k, ∫ y, sq_ZV hk i (bit π (i / k) y) y ∂law μ p π) / k ≤ V .recorded sqQ μ p π := by
  have h1 := lo_corrected sq_rec sqQ (sq_γ _) sq_fm (fun y => sq_f_mem y.2) (sq_grid hk) μ p π
  have : IsProbabilityMeasure ((Start.recorded : Start (Cub 48)).law μ) := lo_law_prob sq_rec μ
  obtain ⟨B⟩ := lo_base (Start.recorded : Start (Cub 48)) μ
  obtain ⟨h2, h3, h4, h5, _⟩ := proposition3 (Cub 48) Single .recorded sq_rec sqQ μ B p π (sq_γ _) (fun y => sq_f y.2) sq_fm (fun y => sq_f_mem y.2) k (sq_grid hk)
  have h6 : ∫ y, sq_SV hk y ∂law μ p π - (∑ i : Fin k, ∫ y, sq_ZV hk i (bit π (i / k) y) y ∂law μ p π) / k
      = Jf (sq_grid hk) .recorded sqQ μ p π (sq_γ _) fun y => sq_f y.2 := h1
  rw [h6]; linarith

theorem sq_tab (x : Cub 48) : sqπ.tab x = actS fun _ => 1/2 := by
  change actS (xE 0 (sq_a x)) = _
  congr 1; funext o; unfold xE; ring

theorem sq_bit (t : ℝ) (y : Cub 48 × Path Single) : bit sqπ t y = decide (t < 1/2) := by
  unfold bit; rw [sq_tab, sq_half]

theorem sq_ptab (x : Cub 48) : sqP.tab x = obsS (xP 0 (sq_a x)) (xV 0 (sq_a x)) := rfl

theorem sq_chg0 (i : Fin k) (y : Cub 48 × Path Single) : chg k (1/2) i (bit sqπ ((i:ℕ) / k) y) = 0 := by
  rw [sq_bit]; unfold chg
  refine ite_eq_right fun h => ?_
  have h1 := of_decide_eq_true h.1
  linarith [h.2]

theorem sq_ZV0 (i : Fin k) (y : Cub 48 × Path Single) : sq_ZV hk i (bit sqπ ((i:ℕ) / k) y) y = 0 := by
  unfold sq_ZV; rw [sq_Dγ, sq_charge, sq_chg0]; ring

theorem sq_meanV {h : ℕ} (e : k = 2 * h) : 0.2874 ≤ ∫ y, sq_SV hk y ∂law volume sqP sqπ := by
  refine sq_valV.trans (le_of_eq ?_)
  have h1 : V .recorded sqQ volume sqP sqπ = ∫ x : Cub 48, wV' 0 (sq_a x) := sq_V sq_ne48 sq_sgn0
  rw [h1, int_law volume sqP sqπ (sq_SV_meas hk) (c := 1) fun y => abs_le.2 ⟨by linarith [(sq_SV_mem hk e y).1], by linarith [(sq_SV_mem hk e y).2]⟩]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e2 : ∀ w, mass (sqP.tab x) (sqπ.tab x) w * sq_SV hk (x, w)
      = mass (sqP.tab x) (sqπ.tab x) w * sq_f w - mass (sqP.tab x) (sqπ.tab x) w * (3/10 - sq_a x ^ 2 / 20) := fun w => by
    rw [sq_SV_eq hk e]; ring
  change wV' 0 (sq_a x) = ∑ w, mass (sqP.tab x) (sqπ.tab x) w * sq_SV hk (x, w)
  simp_rw [e2]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mass_sum _ _ _ (sqP.rows x) (sqπ.rows x), sq_tab, sq_ptab, sq_mean_f]
  unfold wV' xV xP so
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end Full
