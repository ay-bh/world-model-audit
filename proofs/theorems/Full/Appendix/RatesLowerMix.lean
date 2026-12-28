import Full.Appendix.Procedures
import Full.Appendix.Runs
import Mathlib.Probability.Kernel.Representation

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def rl_coin : Measure Bool := (2:ℝ≥0∞)⁻¹ • Measure.count

theorem rl_coin_one (b : Bool) : rl_coin {b} = 2⁻¹ := by
  simp [rl_coin]

instance rl_coin_prob : IsProbabilityMeasure rl_coin := by
  constructor
  simp only [rl_coin, smul_apply, smul_eq_mul]
  rw [Measure.count_univ]
  simp [ENNReal.inv_mul_cancel]

theorem rl_coin_real (b : Bool) : rl_coin.real {b} = 1/2 := by
  simp [Measure.real, rl_coin_one]

theorem rl_signs (N : ℕ) : ∃ g : Fin N → unitInterval → Bool, (∀ j, Measurable (g j)) ∧
    (∀ j, unif.map (g j) = rl_coin) ∧ ∀ j k, j ≠ k → unif.map (fun x => (g j x, g k x)) = rl_coin.prod rl_coin := by
  obtain ⟨f, mf, hf⟩ := Measure.exists_measurable_map_eq (Measure.pi fun _ : Fin N => rl_coin)
  have me : ∀ j : Fin N, Measurable fun y : Fin N → Bool => y j := fun j => measurable_pi_apply j
  have ev : ∀ j : Fin N, (Measure.pi fun _ : Fin N => rl_coin).map (fun y => y j) = rl_coin := fun j =>
    (measurePreserving_eval (fun _ : Fin N => rl_coin) j).map_eq
  refine ⟨fun j x => f x j, fun j => (me j).comp mf, fun j => ?_, fun j k hjk => ?_⟩
  · rw [← ev j, ← hf, Measure.map_map (me j) mf]; rfl
  · have ind : iIndepFun (fun (c : Fin N) (a : Fin N → Bool) => a c) (Measure.pi fun _ : Fin N => rl_coin) :=
      iIndepFun_pi (X := fun _ u => u) fun _ => aemeasurable_id
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map (me j).aemeasurable (me k).aemeasurable).1 (ind.indepFun hjk)
    rw [ev j, ev k] at h2
    rw [← h2, ← hf, Measure.map_map ((me j).prodMk (me k)) mf]; rfl

theorem rl_mean_one {g : unitInterval → Bool} (mg : Measurable g) (hg : unif.map g = rl_coin) (F : Bool → ℝ) :
    ∫ x, F (g x) ∂unif = (F true + F false) / 2 := by
  have := integral_map (μ := unif) mg.aemeasurable (f := F) (measurable_of_countable F).aestronglyMeasurable
  rw [← this, hg, integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, rl_coin_real, smul_eq_mul]; ring

theorem rl_mean_two {g h : unitInterval → Bool} (mg : Measurable g) (mh : Measurable h)
    (hg : unif.map (fun x => (g x, h x)) = rl_coin.prod rl_coin) (F : Bool → Bool → ℝ) :
    ∫ x, F (g x) (h x) ∂unif = (F true true + F true false + F false true + F false false) / 4 := by
  have := integral_map (μ := unif) (mg.prodMk mh).aemeasurable (f := fun y : Bool × Bool => F y.1 y.2)
    (measurable_of_countable _).aestronglyMeasurable
  rw [← this, hg, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  have e : ∀ a b : Bool, (rl_coin.prod rl_coin).real {(a, b)} = 1/4 := fun a b => by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, rl_coin_real, rl_coin_real]; norm_num
  simp only [Fintype.sum_bool, e, smul_eq_mul]; ring

section types
variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

theorem rl_dens_lr {z₀ : Ω → ℝ} {z : Bool → Ω → ℝ} (z0 : ∀ w, 0 ≤ z₀ w) (ac : ∀ w, z₀ w = 0 → ∀ s, z s w = 0)
    {g : unitInterval → Bool} (mg : Measurable g) : (dens unif fun x w => ENNReal.ofReal (z (g x) w))
      = (dens unif fun _ w => ENNReal.ofReal (z₀ w)).withDensity fun y => ENNReal.ofReal (z (g y.1) y.2 / z₀ y.2) := by
  unfold dens
  have m1 : Measurable fun y : unitInterval × Ω => ENNReal.ofReal (z₀ y.2) :=
    ((measurable_of_countable z₀).comp measurable_snd).ennreal_ofReal
  have m2 : Measurable fun y : unitInterval × Ω => ENNReal.ofReal (z (g y.1) y.2 / z₀ y.2) :=
    (((measurable_of_countable fun q : Bool × Ω => z q.1 q.2 / z₀ q.2)).comp ((mg.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  rw [← withDensity_mul _ m1 m2]
  congr 1; funext y
  change ENNReal.ofReal (z (g y.1) y.2) = ENNReal.ofReal (z₀ y.2) * ENNReal.ofReal (z (g y.1) y.2 / z₀ y.2)
  rw [← ENNReal.ofReal_mul (z0 _)]
  by_cases h : z₀ y.2 = 0
  · rw [ac _ h, h, zero_mul]
  · rw [mul_div_cancel₀ _ h]

theorem rl_two_types {Θ : Type} {P : Θ → Measure (unitInterval × Ω)} {v : Θ → ℝ} {d : Θ} {α β e χ : ℝ} {n : ℕ}
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) {z₀ : Ω → ℝ} {z : Bool → Ω → ℝ} (z0 : ∀ w, 0 ≤ z₀ w) (z1 : ∑ w, z₀ w = 1)
    (zs : ∀ s w, 0 ≤ z s w) (ac : ∀ w, z₀ w = 0 → ∀ s, z s w = 0) (hd : P d = dens unif fun _ w => ENNReal.ofReal (z₀ w))
    (alt : ∀ g : unitInterval → Bool, Measurable g → unif.map g = rl_coin →
      ∃ θ, P θ = (dens unif fun x w => ENNReal.ofReal (z (g x) w)) ∧ v θ < v d - e)
    (chi : ∑ w, ((z true w + z false w) / 2) ^ 2 / z₀ w ≤ 1 + χ) (small : n * χ ≤ 1/4) (hα : 0 ≤ α) (hα' : α ≤ 1/4)
    (hβ' : β ≤ 1/4) : n ∉ Enough P v d α β e := by
  haveI := hP
  let G : Bool → Bool → ℝ := fun s r => ∑ w, z s w * z r w / z₀ w
  have G0 : ∀ s r, 0 ≤ G s r := fun s r => Finset.sum_nonneg fun w _ => div_nonneg (mul_nonneg (zs _ _) (zs _ _)) (z0 _)
  let Gd : ℝ := (G true true + G false false) / 2
  have Gd0 : 0 ≤ Gd := div_nonneg (add_nonneg (G0 _ _) (G0 _ _)) (by norm_num)
  have Ga : (G true true + G true false + G false true + G false false) / 4 ≤ 1 + χ := by
    refine le_trans (le_of_eq ?_) chi
    simp only [G]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  obtain ⟨N', hN'⟩ := exists_nat_gt (Gd ^ n / (3/10))
  let N := N' + 1
  have Np : (0:ℝ) < N := by positivity
  have hN : Gd ^ n / N ≤ 3/10 := by
    rw [div_le_iff₀ Np]
    rw [div_lt_iff₀ (by norm_num)] at hN'
    have : (N:ℝ) = N' + 1 := by simp [N]
    rw [this]; linarith
  obtain ⟨g, mg, hg1, hg2⟩ := rl_signs N
  choose θ hθ hv using fun j => alt (g j) (mg j) (hg1 j)
  haveI : IsProbabilityMeasure (uni N) := uni_prob (Nat.succ_pos _)
  let ℓ : Fin N → unitInterval × Ω → ℝ := fun j y => z (g j y.1) y.2 / z₀ y.2
  have mℓ : ∀ j, Measurable (ℓ j) := fun j =>
    ((measurable_of_countable fun q : Bool × Ω => z q.1 q.2 / z₀ q.2)).comp (((mg j).comp measurable_fst).prodMk measurable_snd)
  have ℓ0 : ∀ j y, 0 ≤ ℓ j y := fun j y => div_nonneg (zs _ _) (z0 _)
  have hdj : ∀ j, P (θ j) = (P d).withDensity fun y => ENNReal.ofReal (ℓ j y) := fun j => by
    rw [hθ, hd]; exact rl_dens_lr z0 ac (mg j)
  let B : ℝ := ∑ s : Bool, ∑ w, z s w / z₀ w
  have ℓB : ∀ j y, ℓ j y ≤ B := fun j y => by
    have h1 : z (g j y.1) y.2 / z₀ y.2 ≤ ∑ w, z (g j y.1) w / z₀ w :=
      Finset.single_le_sum (f := fun w => z (g j y.1) w / z₀ w) (fun w _ => div_nonneg (zs _ _) (z0 _)) (Finset.mem_univ _)
    exact h1.trans (Finset.single_le_sum (f := fun s => ∑ w, z s w / z₀ w)
      (fun s _ => Finset.sum_nonneg fun w _ => div_nonneg (zs _ _) (z0 _)) (Finset.mem_univ _))
  have iℓ : ∀ j, Integrable (ℓ j) (P d) := fun j => Integrable.of_bound (mℓ j).aestronglyMeasurable B (.of_forall fun y => by
    rw [Real.norm_of_nonneg (ℓ0 j y)]; exact ℓB j y)
  have bb : ∀ j k y, |ℓ j y * ℓ k y| ≤ B * B := fun j k y => by
    rw [abs_of_nonneg (mul_nonneg (ℓ0 j y) (ℓ0 k y))]
    exact mul_le_mul (ℓB j y) (ℓB k y) (ℓ0 k y) ((ℓ0 j y).trans (ℓB j y))
  have iℓℓ : ∀ j k, Integrable (fun y => ℓ j y * ℓ k y) (P d) := fun j k =>
    Integrable.of_bound ((mℓ j).mul (mℓ k)).aestronglyMeasurable (B * B) (.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact bb j k y)
  have hp : ∀ j, IsProbabilityMeasure ((P d).withDensity fun y => ENNReal.ofReal (ℓ j y)) := fun j => hdj j ▸ hP (θ j)
  have int1 : ∀ j, ∫ y, ℓ j y ∂(P d) = 1 := fun j => by
    have h1 : ∫⁻ y, ENNReal.ofReal (ℓ j y) ∂(P d) = 1 := by
      have : P (θ j) Set.univ = 1 := measure_univ
      rwa [hdj, withDensity_apply _ .univ, setLIntegral_univ] at this
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (ℓ0 j)) (mℓ j).aestronglyMeasurable, h1, ENNReal.toReal_one]
  have int2 : ∀ j k, ∫ y, ℓ j y * ℓ k y ∂(P d) = ∫ x, G (g j x) (g k x) ∂unif := fun j k => by
    rw [hd, dens_integral (g := fun y => ℓ j y * ℓ k y) (z := fun _ => z₀) unif (fun w => measurable_const) (fun _ w => z0 w) (fun _ => z1)
      ((mℓ j).mul (mℓ k)) (bb j k)]
    refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun w _ => ?_)
    change z₀ w * (z (g j x) w / z₀ w * (z (g k x) w / z₀ w)) = z (g j x) w * z (g k x) w / z₀ w
    by_cases h : z₀ w = 0
    · rw [h]; simp
    · field_simp
  have int2d : ∀ j, ∫ y, ℓ j y * ℓ j y ∂(P d) = Gd := fun j => by
    rw [int2, rl_mean_one (mg j) (hg1 j) fun s => G s s]
  have int2o : ∀ j k, j ≠ k → ∫ y, ℓ j y * ℓ k y ∂(P d) ≤ 1 + χ := fun j k h => by
    rw [int2, rl_mean_two (mg j) (mg k) (hg2 j k h) G]; exact Ga

  let Q := Measure.pi fun _ : Fin n => P d
  let Λj : Fin N → (Fin n → unitInterval × Ω) → ℝ := fun j w => ∏ i, ℓ j (w i)
  let Λ : (Fin n → unitInterval × Ω) → ℝ := fun w => (∑ j, Λj j w) / N
  have iΛj : ∀ j, Integrable (Λj j) Q := fun j => prod_int (P d) (iℓ j) n
  have iΛjk : ∀ j k, Integrable (fun w => Λj j w * Λj k w) Q := fun j k => by
    have e : (fun w => Λj j w * Λj k w) = fun w : Fin n → unitInterval × Ω => ∏ i, (fun y => ℓ j y * ℓ k y) (w i) := by
      funext w; exact Finset.prod_mul_distrib.symm
    rw [e]; exact prod_int (P d) (iℓℓ j k) n
  have mjk : ∀ j k, ∫ w, Λj j w * Λj k w ∂Q = (∫ y, ℓ j y * ℓ k y ∂(P d)) ^ n := fun j k => by
    have e : (fun w => Λj j w * Λj k w) = fun w : Fin n → unitInterval × Ω => ∏ i, (fun y => ℓ j y * ℓ k y) (w i) := by
      funext w; exact Finset.prod_mul_distrib.symm
    rw [e]; exact prod_mean (P d) (fun y => ℓ j y * ℓ k y) n
  have iΛ : Integrable Λ Q := (integrable_finsetSum _ fun j _ => iΛj j).div_const _
  have sqe : ∀ w, Λ w ^ 2 = (∑ j, ∑ k, Λj j w * Λj k w) / (N * N) := fun w => by
    simp only [Λ]; rw [div_pow, sq, Finset.sum_mul_sum, sq]
  have iS : Integrable (fun w => ∑ j, ∑ k, Λj j w * Λj k w) Q :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => iΛjk j k
  have iΛ2 : Integrable (fun w => Λ w ^ 2) Q := by simp_rw [sqe]; exact iS.div_const _
  have e1 : ∫ w, Λ w ∂Q = 1 := by
    simp only [Λ]
    rw [integral_div, integral_finsetSum _ fun j _ => iΛj j]
    have : ∀ j, ∫ w, Λj j w ∂Q = 1 := fun j => by
      have := prod_mean (P d) (ℓ j) n
      rw [int1, one_pow] at this; exact this
    simp_rw [this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self Np.ne'
  have ex : (1 + χ) ^ n ≤ 13/10 := by
    have h1 : 0 ≤ 1 + χ := (div_nonneg (add_nonneg (add_nonneg (add_nonneg (G0 _ _) (G0 _ _)) (G0 _ _)) (G0 _ _)) (by norm_num)).trans Ga
    calc (1 + χ) ^ n ≤ Real.exp χ ^ n := pow_le_pow_left₀ h1 (by linarith [Real.add_one_le_exp χ]) n
      _ = Real.exp (n * χ) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (1/4) := Real.exp_le_exp.2 small
      _ ≤ 13/10 := by
        have := Real.abs_exp_sub_one_sub_id_le (x := 1/4) (by rw [abs_of_pos] <;> norm_num)
        have h2 := (abs_le.1 this).2
        have h3 := Real.exp_bound' (x := 1/4) (n := 3) (by norm_num) (by norm_num) (by norm_num)
        refine h3.trans ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
  have e2 : ∫ w, Λ w ^ 2 ∂Q ≤ 1 + 16/25 := by
    simp_rw [sqe]
    rw [integral_div, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => iΛjk j k]
    have h1 : ∀ j, ∫ w, ∑ k, Λj j w * Λj k w ∂Q ≤ Gd ^ n + N * (13/10) := fun j => by
      rw [integral_finsetSum _ fun k _ => iΛjk j k]
      calc ∑ k, ∫ w, Λj j w * Λj k w ∂Q ≤ ∑ k, ((if k = j then Gd ^ n else 0) + 13/10) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [mjk]
            by_cases h : k = j
            · subst h; rw [int2d, ite_eq_left rfl]; linarith
            · rw [ite_eq_right h, zero_add]
              refine (pow_le_pow_left₀ (integral_nonneg fun y => mul_nonneg (ℓ0 _ _) (ℓ0 _ _)) (int2o j k (Ne.symm h)) n).trans ex
        _ = _ := by
            rw [Finset.sum_add_distrib]; simp
    calc (∑ j, ∫ w, ∑ k, Λj j w * Λj k w ∂Q) / (N * N) ≤ (∑ _j : Fin N, (Gd ^ n + N * (13/10))) / (N * N) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => h1 j) (by positivity)
      _ = Gd ^ n / N + 13/10 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ _ := by linarith
  refine not_enough (uni N) θ hP (δ := 2/5) (by norm_num) hα (by linarith) hv (fun E hE => ?_) fun E _ => measurable_of_finite _
  have key := chi_close Q iΛ iΛ2 e1 e2 hE
  have s4 : Real.sqrt (16/25) / 2 = 2/5 := by
    rw [show (16/25:ℝ) = (4/5)^2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [s4] at key
  have each : ∀ j, (Measure.pi fun _ : Fin n => P (θ j)) E = ENNReal.ofReal (∫ w in E, Λj j w ∂Q) := fun j => by
    haveI := hp j
    rw [hdj j]; exact prod_dens (P d) (mℓ j) (iℓ j) (ℓ0 j) hE
  have nn : ∀ j, 0 ≤ ∫ w in E, Λj j w ∂Q := fun j => setIntegral_nonneg hE fun w _ => Finset.prod_nonneg fun i _ => ℓ0 _ _
  have total : ∫⁻ j, (Measure.pi fun _ : Fin n => P (θ j)) E ∂(uni N) = ENNReal.ofReal (∫ w in E, Λ w ∂Q) := by
    simp_rw [each]
    simp only [Λ, uni]
    rw [lintegral_smul_measure, lintegral_count, tsum_fintype, integral_div, integral_finsetSum _ fun j _ => (iΛj j).integrableOn,
      ← ENNReal.ofReal_sum_of_nonneg fun j _ => nn j, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos Np, ENNReal.ofReal_natCast]
    rfl
  rw [total, ← ENNReal.ofReal_add (setIntegral_nonneg hE fun w _ => div_nonneg (Finset.sum_nonneg fun j _ =>
    Finset.prod_nonneg fun i _ => ℓ0 _ _) Np.le) (by norm_num), ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal key

end types
end Full
