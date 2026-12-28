import Full.Appendix.Sweep3
import Full.Appendix.Sweep4

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

set_option linter.unusedSectionVars false
noncomputable section
namespace Full

theorem sw_b_rate {n : ℕ} (hn : 2 ≤ n) : sw_b n ≤ 4 * (1 / Real.sqrt n) ∧ 1 / (n:ℝ) ≤ 1 / Real.sqrt n := by
  have h2 := sw_n2 hn
  have n0 : (0:ℝ) < n := by linarith
  have s0 := Real.sqrt_pos.2 n0
  constructor
  · have h1 := sw_b_le hn
    have h3 := sw_log_le hn
    have : sw_b n ≤ 2 * (Real.log n / n) := by rw [← mul_div_assoc, le_div_iff₀ n0]; linarith
    linarith
  · refine div_le_div_of_nonneg_left zero_le_one s0 ?_
    rw [Real.sqrt_le_left n0.le]; nlinarith

theorem sw_sqrt_tends : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

def sw_range (M : ℝ) (n : ℕ) : ℝ := 1 + 2 * Real.log n + M

theorem sw_range_pos {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : 0 < sw_range M n := by
  have := Real.log_natCast_nonneg n
  unfold sw_range; linarith

theorem sw_dev_tends {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun n => dev α (sw_range M n) n) atTop (𝓝 0) := by
  let ℓ : ℕ → ℝ := fun n => Real.log ((n:ℝ) + 1)
  let K : ℝ := 3 + M
  let K' : ℝ := 3 + Real.log (1 / α)
  have la : 0 ≤ Real.log (1 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith)
  have t1 : Tendsto (fun n : ℕ => ℓ n ^ 3 / ((n:ℝ) + 1)) atTop (𝓝 0) := by
    have := (Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero
    exact this.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have t2 := (t1.const_mul (4 * K ^ 2 * K')).sqrt
  rw [mul_zero, Real.sqrt_zero] at t2
  refine squeeze_zero' (.of_forall fun n => Real.sqrt_nonneg _) ?_ t2
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h2 := sw_n2 hn
  have n0 : (0:ℝ) < n := by linarith
  have l1 : 1 ≤ ℓ n := by
    change 1 ≤ Real.log _
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have r1 : sw_range M n ≤ K * ℓ n := by
    have : Real.log n ≤ ℓ n := Real.log_le_log n0 (by linarith)
    unfold sw_range; simp only [K]; nlinarith
  have r2 : Real.log (((n:ℝ)+1)^3 / α) ≤ K' * ℓ n := by
    have e : Real.log (((n:ℝ)+1)^3 / α) = 3 * ℓ n + Real.log (1 / α) := by
      rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
    rw [e]; simp only [K']; nlinarith
  have r0 := sw_range_pos hM n
  have q0 : 0 ≤ Real.log (((n:ℝ)+1)^3 / α) := Real.log_nonneg (by
    rw [le_div_iff₀ hα, one_mul]; exact hα1.trans (one_le_pow₀ (by linarith)))
  unfold dev
  refine Real.sqrt_le_sqrt ?_
  have a1 : sw_range M n ^ 2 ≤ (K * ℓ n) ^ 2 := pow_le_pow_left₀ r0.le r1 2
  have a2 : sw_range M n ^ 2 * Real.log (((n:ℝ)+1)^3 / α) ≤ (K * ℓ n) ^ 2 * (K' * ℓ n) :=
    mul_le_mul a1 r2 q0 (sq_nonneg _)
  have a3 : 0 ≤ (K * ℓ n) ^ 2 * (K' * ℓ n) := by
    have : 0 ≤ K' := by simp only [K']; linarith
    positivity
  rw [div_le_iff₀ n0]
  have e : 4 * K ^ 2 * K' * (ℓ n ^ 3 / ((n:ℝ) + 1)) * n = 4 * ((K * ℓ n) ^ 2 * (K' * ℓ n)) * (n / (n + 1)) := by
    field_simp
  rw [e]
  have h3 : (1:ℝ)/2 ≤ n / (n + 1) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 a3]

variable {𝒳 : Type} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] {T : Tree}

def sw_S (s : Start 𝒳) (q : Dyn 𝒳 T) (n j : ℕ) (φ : Guess 𝒳 T) (y : (𝒳 × Path T) × Bool) : ℝ :=
  sw_A n (sw_f φ) (sw_G φ) y.1 - sw_Z n j (sw_f φ) (sw_G φ) y.2 y.1 - charge s (sw_c0 q (sw_f φ) (sw_G φ)) y.1.1

section
variable (s : Start 𝒳) (hs : s.Prob) (q : Dyn 𝒳 T) {φ : Guess 𝒳 T} (mφ : Measurable φ) (hφ : ∀ y, φ y ∈ Set.Icc (0:ℝ) 1)

include mφ in
theorem sw_S_meas (n j : ℕ) : Measurable (sw_S s q n j φ) :=
  (((sw_A_meas (sw_f_meas mφ) (sw_G_meas mφ) n).comp measurable_fst).sub (sw_Z_meas (sw_f_meas mφ) (sw_G_meas mφ) n j)).sub
    ((charge_meas s (sw_c0_meas (sw_f_meas mφ) (sw_G_meas mφ) q)).comp (measurable_fst.comp measurable_fst))

include hs mφ hφ in
theorem sw_charge_mem (x : 𝒳) : charge s (sw_c0 q (sw_f φ) (sw_G φ)) x ∈ Set.Icc (0:ℝ) (Fintype.card (Path T)) := by
  have hc := sw_c0_mem (f := sw_f φ) (G := sw_G φ) (fun _ => hφ _) (fun _ => hφ _) q
  cases s with
  | generated ν =>
    have := hs ν rfl
    exact ⟨integral_nonneg fun x => (hc x).1, (integral_mono (sw_c0_int (sw_f_meas mφ) (sw_G_meas mφ) (fun _ => hφ _) (fun _ => hφ _) q ν)
      (integrable_const _) fun x => (hc x).2).trans (by simp)⟩
  | recorded => exact hc x

include hs mφ hφ in
theorem sw_S_abs {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (y : (𝒳 × Path T) × Bool) : |sw_S s q n j φ y| ≤ sw_range (Fintype.card (Path T)) n := by
  have h1 := sw_A_mem (f := sw_f φ) (G := sw_G φ) (fun _ => hφ _) n y.1
  have h2 := sw_Z_nonneg (f := sw_f φ) (G := sw_G φ) (fun _ => hφ _) (fun _ => hφ _) hn j y.2 y.1
  have h3 := sw_Z_le (f := sw_f φ) (G := sw_G φ) (fun _ => hφ _) (fun _ => hφ _) hn j y.2 y.1
  have h4 := sw_charge_mem s hs q mφ hφ y.1.1
  have l0 := Real.log_natCast_nonneg n
  unfold sw_S sw_range
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]

include hs mφ hφ in

theorem sw_S_mean {n : ℕ} (hn : 2 ≤ n) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    (∑ j : Fin n, ∫ y, sw_S s q n j φ (y, bit π (sw_u n j) y) ∂(law μ p π)) / n
      = ∫ y, sw_H n (sw_f φ) (sw_G φ) π y ∂(law μ p π) - ∫ x, sw_c0 q (sw_f φ) (sw_G φ) x ∂(s.law μ) := by
  have n0 : (n:ℝ) ≠ 0 := by have := sw_n2 hn; linarith
  have mf := sw_f_meas mφ
  have mG := sw_G_meas mφ
  have hf : ∀ y, sw_f φ y ∈ Set.Icc (0:ℝ) 1 := fun _ => hφ _
  have hG : ∀ y, sw_G φ y ∈ Set.Icc (0:ℝ) 1 := fun _ => hφ _
  have i1 := unit_int (sw_A_meas mf mG n) (sw_A_mem hf n) (law μ p π)
  have i2 := fun j => sw_ZB_int mf mG hf hG hn μ p π j
  have mc : Measurable fun y : 𝒳 × Path T => charge s (sw_c0 q (sw_f φ) (sw_G φ)) y.1 :=
    (charge_meas s (sw_c0_meas mf mG q)).comp measurable_fst
  have i3 : Integrable (fun y : 𝒳 × Path T => charge s (sw_c0 q (sw_f φ) (sw_G φ)) y.1) (law μ p π) :=
    Integrable.of_bound mc.aestronglyMeasurable (Fintype.card (Path T)) (.of_forall fun y => by
      have := sw_charge_mem s hs q mφ hφ y.1
      rw [Real.norm_of_nonneg this.1]; exact this.2)
  have e3 : ∫ y, charge s (sw_c0 q (sw_f φ) (sw_G φ)) y.1 ∂(law μ p π) = ∫ x, sw_c0 q (sw_f φ) (sw_G φ) x ∂(s.law μ) := by
    rw [← charge_int s μ, int_law μ p π mc (c := Fintype.card (Path T)) fun y => by
      have := sw_charge_mem s hs q mφ hφ y.1
      change |charge s _ y.1| ≤ _
      rw [abs_of_nonneg this.1]; exact this.2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ∑ w, mass (p.tab x) (π.tab x) w * charge s (sw_c0 q (sw_f φ) (sw_G φ)) x = _
    rw [← Finset.sum_mul, mass_sum _ _ _ (p.rows x) (π.rows x), one_mul]
  have e : ∀ j : Fin n, ∫ y, sw_S s q n j φ (y, bit π (sw_u n j) y) ∂(law μ p π)
      = ∫ y, sw_A n (sw_f φ) (sw_G φ) y ∂(law μ p π) - ∫ y, sw_ZB n j (sw_f φ) (sw_G φ) π y ∂(law μ p π)
        - ∫ x, sw_c0 q (sw_f φ) (sw_G φ) x ∂(s.law μ) := fun j => by
    have i12 : Integrable (fun y => sw_A n (sw_f φ) (sw_G φ) y - sw_ZB n j (sw_f φ) (sw_G φ) π y) (law μ p π) := i1.sub (i2 j)
    rw [← e3, ← integral_sub i1 (i2 j), ← integral_sub i12 i3]; rfl
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sw_Z_mean mf mG hf hG hn μ p π]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

end

theorem sweepConsistent : SweepConsistent := by
  intro 𝒳 _ _ T s hs q α hα
  obtain ⟨φ, mφ, bφ, dφ⟩ := exists_library (𝒳 × (Path T × Bool))
  let a := min α 1
  have a0 : 0 < a := lt_min hα one_pos
  have a1 : a ≤ 1 := min_le_right _ _
  let M : ℝ := Fintype.card (Path T)
  have M0 : 0 ≤ M := Nat.cast_nonneg _
  let L : (n : ℕ) → (Fin n → 𝒳 × Path T) × (Fin n → Bool) → ℝ := fun n y => if n < 2 then 0 else
    sw_best (S := (𝒳 × Path T) × Bool) (fun i j => sw_S s q n j (φ i)) (dev a (sw_range M n) n) fun j => (y.1 j, y.2 j)
  have mL : ∀ n, Measurable (L n) := fun n => by
    simp only [L]; split_ifs
    · exact measurable_const
    · exact (sw_best_meas (fun i j => sw_S_meas s q (mφ i) n j) _).comp (Measurable.of_eval fun j =>
        ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))
  refine ⟨L, mL, fun μ _ p π => ?_⟩
  let F : (n : ℕ) → ℕ → Fin n → 𝒳 × Path T → ℝ := fun n i j y => sw_S s q n j (φ i) (y, bit π (sw_u n j) y)
  have mF : ∀ n i j, Measurable (F n i j) := fun n i j =>
    (sw_S_meas s q (mφ i) n j).comp (measurable_id.prodMk (bit_meas π _))
  have LF : ∀ n, 2 ≤ n → ∀ w, L n (w, allBits (sweepThr n) π w) = sw_best (F n) (dev a (sw_range M n) n) w := fun n hn w => by
    simp only [L, not_lt.2 hn, ite_false]; rfl
  have bF : ∀ n, 2 ≤ n → ∀ i j y, |F n i j y| ≤ sw_range M n := fun n hn i j y => sw_S_abs s hs q (mφ i) (bφ i) hn j _
  have V0 : 0 ≤ V s q μ p π := tv_nonneg _ _
  have vF : ∀ n, 2 ≤ n → ∀ i, (∑ j, ∫ y, F n i j y ∂(law μ p π)) / n ≤ V s q μ p π := fun n hn i => by
    refine (le_of_eq (sw_S_mean s hs q (mφ i) (bφ i) hn μ p π)).trans ?_
    exact sw_valid (sw_f_meas (mφ i)) (sw_G_meas (mφ i)) (fun _ => bφ i _) (fun _ => bφ i _) hn μ p π s hs q
  refine ⟨fun n => ?_, fun U _ Pr _ w mw hw => ?_⟩
  · by_cases hn : 2 ≤ n
    · simp_rw [LF n hn]
      refine (sw_best_honest _ (by omega) (mF n) (sw_range_pos M0 n) (bF n hn) a0 a1 V0 (vF n hn)).trans (ENNReal.ofReal_le_ofReal ?_)
      refine (div_le_self a0.le ?_).trans (min_le_left _ _)
      exact one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    · have : {w : Fin n → 𝒳 × Path T | V s q μ p π < L n (w, allBits (sweepThr n) π w)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun w hw => by
          have hw' : V s q μ p π < L n (w, allBits (sweepThr n) π w) := hw
          simp only [L, not_le.1 hn, ite_true] at hw'
          linarith
      rw [this, measure_empty]; exact zero_le
  · refine sw_best_tendsto (law μ p π) mF (sw_range_pos M0) bF a0 a1 (sw_dev_tends a0 a1 M0) V0 vF (fun ε hε => ?_) Pr mw hw
      (fun n hn u => LF n hn (w n u))
    obtain ⟨m, v, hm, mv, hv, h⟩ := sw_tight s hs q μ p π
    obtain ⟨i, hi⟩ := dφ m v mv hv (ε/2) (half_pos hε)
    refine ⟨i, ?_⟩
    have h1 := h (φ i) (mφ i) (bφ i)
    have t : Tendsto (fun n : ℕ => M * (5 * (1 / Real.sqrt n))) atTop (𝓝 0) := by
      have := (sw_sqrt_tends.const_mul 5).const_mul M
      simpa using this
    filter_upwards [t.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 2] with n h2 hn
    refine lt_of_lt_of_eq ?_ (sw_S_mean s hs q (mφ i) (bφ i) hn μ p π).symm
    have h3 := sw_lower (sw_f_meas (mφ i)) (sw_G_meas (mφ i)) (fun _ => bφ i _) (fun _ => bφ i _) hn μ p π
    have h4 := sw_b_rate hn
    have h5 : M * (sw_b n + 1 / n) ≤ M * (5 * (1 / Real.sqrt n)) := mul_le_mul_of_nonneg_left (by linarith) M0
    linarith

end Full
