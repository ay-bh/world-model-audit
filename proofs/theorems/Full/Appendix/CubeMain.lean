import Full.Appendix.CubeLoss
import Full.Appendix.CubeConf
import Full.SmoothUp

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

section
variable {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)

def sq_pair (q : (Fin n → Cub 48 × Path Single) × (Fin k → Bool)) : ℝ × ℝ :=
  (sq_L n k (3/4 - -(3/10)) 2 (1/80) (fun i => sq_SV hk (q.1 i)) (fun i => sq_ZV hk i (q.2 i) (q.1 (Fin.castLE hkn i))),
   sq_L n k (1 - -1) 6 (1/80) (fun i => sq_SD k (q.1 i)) (fun i => sZ k sq_θ i (q.2 i) (q.1 (Fin.castLE hkn i))))

theorem sq_pair_meas : Measurable (sq_pair hk hkn) := by
  have m1 : ∀ i : Fin n, Measurable fun q : (Fin n → Cub 48 × Path Single) × (Fin k → Bool) => q.1 i := fun i =>
    (measurable_pi_apply i).comp measurable_fst
  have m2 : ∀ i : Fin k, Measurable fun q : (Fin n → Cub 48 × Path Single) × (Fin k → Bool) => q.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  exact (sq_L_meas n k _ _ _ (fun i => (sq_SV_meas hk).comp (m1 i)) fun i => sq_ZV_meas hk i (m2 i) (m1 _)).prodMk
    (sq_L_meas n k _ _ _ (fun i => sq_SD_meas.comp (m1 i)) fun i => sq_ZD_meas i (m2 i) (m1 _))

theorem sq_pair_honest {h : ℕ} (e : k = 2 * h) (μ : Measure (Cub 48)) [IsProbabilityMeasure μ] (p : Dyn (Cub 48) Single) (π : Pol (Cub 48) Single) :
    (Measure.pi fun _ : Fin n => law μ p π)
      {w | V .recorded sqQ μ p π < (sq_pair hk hkn (w, fun i => bit π ((i:ℕ) / k) (w (Fin.castLE hkn i)))).1 ∨
        Loss (S := Report) (K := fun _ => 0) (advice sqQ) μ p π < (sq_pair hk hkn (w, fun i => bit π ((i:ℕ) / k) (w (Fin.castLE hkn i)))).2} ≤ ENNReal.ofReal 0.05 := by
  have hn : 0 < n := hk.trans_le hkn
  have mV : ∀ i : Fin k, Measurable fun y => sq_ZV hk i (bit π ((i:ℕ) / k) y) y := fun i => sq_ZV_meas hk i (bit_meas π _) measurable_id
  have mD : ∀ i : Fin k, Measurable fun y => sZ (𝒳 := Cub 48) k sq_θ i (bit π ((i:ℕ) / k) y) y := fun i => sq_ZD_meas i (bit_meas π _) measurable_id
  have c1 := sq_cover (law μ p π) (sq_SV_meas hk) (by norm_num) (sq_SV_mem hk e) hn (Fin.castLE_injective hkn) hk mV (by norm_num : (0:ℝ) < 2)
    (fun i y => sq_ZV_mem hk i _ y) (δ := 1/80) (by norm_num) (by norm_num) (sq_validV hk μ p π)
  have c2 := sq_cover (law μ p π) sq_SD_meas (by norm_num) (sq_SD_mem hk e) hn (Fin.castLE_injective hkn) hk mD (by norm_num : (0:ℝ) < 6)
    (fun i y => sq_ZD_mem hk i _ y) (δ := 1/80) (by norm_num) (by norm_num) (sq_validD hk e μ p π)
  refine (measure_union_le _ _).trans ((add_le_add c1 c2).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

theorem sq_pair_power {h : ℕ} (e : k = 2 * h) {v₁ v₂ : ℝ}
    (h₁ : v₁ + (3/4 - -(3/10)) * Real.sqrt (Real.log (1/(1/40)) / (2*n)) + (3/4 - -(3/10)) * Real.sqrt (Real.log (1/(1/80)) / (2*n))
      + 2 * 2 * Real.log (1/(1/80)) / k < 0.2874)
    (h₂ : v₂ + (1 - -1) * Real.sqrt (Real.log (1/(1/40)) / (2*n)) + (1 - -1) * Real.sqrt (Real.log (1/(1/80)) / (2*n))
      + 2 * 6 * Real.log (1/(1/80)) / k < 0.0874) :
    ENNReal.ofReal 0.95 ≤ (Measure.pi fun _ : Fin n => law volume sqP sqπ)
      {w | v₁ < (sq_pair hk hkn (w, fun i => bit sqπ ((i:ℕ) / k) (w (Fin.castLE hkn i)))).1 ∧
        v₂ < (sq_pair hk hkn (w, fun i => bit sqπ ((i:ℕ) / k) (w (Fin.castLE hkn i)))).2} := by
  have hn : 0 < n := hk.trans_le hkn
  have p1 := sq_power (law volume sqP sqπ) (sq_SV_meas hk) (by norm_num) (sq_SV_mem hk e) hn hk (J := Fin.castLE hkn)
    (Z := fun i y => sq_ZV hk i (bit sqπ ((i:ℕ) / k) y) y) (by norm_num : (0:ℝ) < 2)
    (fun i y => sq_ZV_mem hk i _ y) (δ := 1/80) (fun i y => sq_ZV0 hk i y) (β := 1/40) (by norm_num) (by norm_num) (h₁.trans_le (sq_meanV hk e))
  have p2 := sq_power (law volume sqP sqπ) (sq_SD_meas (k := k)) (by norm_num) (sq_SD_mem hk e) hn hk (J := Fin.castLE hkn)
    (Z := fun i y => sZ k sq_θ i (bit sqπ ((i:ℕ) / k) y) y) (by norm_num : (0:ℝ) < 6)
    (fun i y => sq_ZD_mem hk i _ y) (δ := 1/80) (fun i y => sq_ZD0 i y) (β := 1/40) (by norm_num) (by norm_num) (h₂.trans_le (sq_meanD hk e))
  have h := (measure_union_le _ _).trans (add_le_add p1 p2)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h
  refine le_trans (ENNReal.ofReal_le_ofReal (by norm_num : (0.95:ℝ) ≤ 1 - (1/40 + 1/40))) (lo_compl _ (by norm_num) h fun w hw => ?_)
  obtain ⟨a, b⟩ := not_or.1 hw
  exact ⟨lt_of_not_ge a, lt_of_not_ge b⟩

end

theorem proposition5 : Proposition5 := by
  have hk : 0 < 4096 := by norm_num
  have hkn : 4096 ≤ 262144 := by norm_num
  refine ⟨sqQ, sqP, sqπ, sq_q_entries sq_ne48, sq_in sq_sgn0, sq_succ, le_trans (by norm_num) sq_valV, le_trans (by norm_num) sq_valD,
    sq_ordV, sq_ordD, fun U _ ζ _ L mL hon => sq_ordJ U ζ L mL hon, sched1 hkn, sq_pair hk hkn, sq_pair_meas hk hkn, fun μ _ p π => ?_, ?_⟩
  · exact sq_pair_honest hk hkn (h := 2048) (by norm_num) μ p π
  · refine sq_pair_power hk hkn (h := 2048) (by norm_num) ?_ ?_
    · have u := sq_u80 (b := 2) (by norm_num)
      have s1 := sq_s80
      have s2 := sq_s40
      norm_num at s1 s2 u ⊢; linarith
    · have u := sq_u80 (b := 6) (by norm_num)
      have s1 := sq_s80
      have s2 := sq_s40
      norm_num at s1 s2 u ⊢; linarith

end Full
