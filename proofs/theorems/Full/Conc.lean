import Full.Power

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Topology

noncomputable section
namespace Full

variable {S : Type} [MeasurableSpace S]

def avg {n : ℕ} (f : S → ℝ) (w : Fin n → S) : ℝ := (∑ j, f (w j)) / n

theorem avg_meas {n : ℕ} {f : S → ℝ} (hf : Measurable f) : Measurable (avg (n := n) f) :=
  (Finset.measurable_fun_sum _ fun j _ => hf.comp (measurable_pi_apply j)).div_const _

theorem hoeffding (P : Measure S) [IsProbabilityMeasure P] {f : S → ℝ} (hf : Measurable f) {c : ℝ}
    (hc : 0 < c) (b : ∀ s, |f s| ≤ c) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P) {w | ∫ s, f s ∂P + t ≤ avg f w} ≤
      ENNReal.ofReal (Real.exp (-(n * t ^ 2) / (2 * c ^ 2))) := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hs : HasSubgaussianMGF (fun s => f s - ∫ s, f s ∂P) ((‖c - -c‖₊ / 2) ^ 2) P :=
    hasSubgaussianMGF_of_mem_Icc hf.aemeasurable (.of_forall fun s => abs_le.1 (b s))
  have hX : ∀ j : Fin n, HasSubgaussianMGF (fun w : Fin n → S => f (w j) - ∫ s, f s ∂P)
      ((‖c - -c‖₊ / 2) ^ 2) (Measure.pi fun _ : Fin n => P) := by
    intro j
    have e := measurePreserving_eval (fun _ : Fin n => P) j
    refine HasSubgaussianMGF.of_map (Y := fun w : Fin n → S => w j)
      (X := fun s => f s - ∫ s, f s ∂P) (measurable_pi_apply j).aemeasurable ?_
    rw [e.map_eq]; exact hs
  have ind : iIndepFun (fun (j : Fin n) (w : Fin n → S) => f (w j) - ∫ s, f s ∂P)
      (Measure.pi fun _ : Fin n => P) :=
    iIndepFun_pi (X := fun _ s => f s - ∫ s, f s ∂P) fun _ => (hf.sub_const _).aemeasurable
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind (s := Finset.univ) (fun j _ => hX j)
    (ε := n * t) (by positivity)
  have cc : ((‖c - -c‖₊ / 2) ^ 2 : ℝ≥0) = (⟨c, hc.le⟩ : ℝ≥0) ^ 2 := by
    congr 1; ext; push_cast
    rw [Real.norm_of_nonneg (by linarith)]
    change (c - -c) / 2 = c; ring
  rw [cc] at this
  have e1 : {w : Fin n → S | ∫ s, f s ∂P + t ≤ avg f w}
      = {w | (n:ℝ) * t ≤ ∑ j, (f (w j) - ∫ s, f s ∂P)} := by
    ext w
    simp only [Set.mem_ofPred_eq, avg]
    rw [le_div_iff₀ n0, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [e1, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (this.trans (le_of_eq ?_))
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  change -(n * t) ^ 2 / (2 * (n * c ^ 2)) = _
  field_simp

theorem infinitePi_first (P : Measure S) [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving (fun (w : ℕ → S) (j : Fin n) => w j) (Measure.infinitePi fun _ : ℕ => P)
      (Measure.pi fun _ : Fin n => P) := by
  refine ⟨Measurable.of_eval fun j => measurable_pi_apply _, ?_⟩
  have := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P) (f := fun j : Fin n => (j:ℕ))
    Fin.val_injective
  rw [Measure.infinitePi_eq_pi (ι := Fin n)] at this
  exact this

def dev (α : ℝ) (c : ℝ) (n : ℕ) : ℝ := Real.sqrt (2 * c ^ 2 * Real.log ((n+1)^3 / α) / n)

theorem dev_tendsto (α : ℝ) (hα : 0 < α) (c : ℝ) : Tendsto (dev α c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log ((n+1)^3 / α) / n) atTop (𝓝 0) := by
    have a : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / ((n:ℝ)+1)) atTop (𝓝 0) := by
      have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      exact this.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have b : Tendsto (fun n : ℕ => ((n:ℝ)+1) / n) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0:ℝ) < n := Nat.cast_pos.2 hn
      field_simp
    have d : Tendsto (fun n : ℕ => Real.log α / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have := ((a.mul b).const_mul 3).sub d
    simp only [mul_one, mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h0 : (0:ℝ) < n := Nat.cast_pos.2 hn
    rw [Real.log_div (by positivity) hα.ne', Real.log_pow]
    push_cast; field_simp
  have h2 := (h1.const_mul (2 * c^2)).sqrt
  simp only [mul_zero, Real.sqrt_zero] at h2
  exact h2.congr fun n => by unfold dev; congr 1; ring

theorem dev_exp {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n) :
    Real.exp (-(n * dev α c n ^ 2) / (2 * c ^ 2)) = α / (n+1)^3 := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  have h1 : 1 ≤ ((n:ℝ)+1)^3 / α := by
    rw [le_div_iff₀ hα, one_mul]
    exact hα1.trans (one_le_pow₀ (by linarith))
  have h2 : 0 ≤ Real.log (((n:ℝ)+1)^3 / α) := Real.log_nonneg h1
  unfold dev
  rw [Real.sq_sqrt (by positivity)]
  have : -(n * (2 * c ^ 2 * Real.log ((n+1)^3 / α) / n)) / (2 * c ^ 2) = Real.log (α / ((n:ℝ)+1)^3) := by
    rw [← inv_div (((n:ℝ)+1)^3) α, Real.log_inv]
    field_simp
  rw [this, Real.exp_log (by positivity)]

theorem rng_ne (n : ℕ) : (Finset.range (n+1)).Nonempty := ⟨0, by simp⟩

def best (f : ℕ → S → ℝ) (c : ℕ → ℝ) (α : ℝ) (n : ℕ) (w : Fin n → S) : ℝ :=
  if n = 0 then 0 else (Finset.range (n+1)).sup' (rng_ne n) fun i => avg (f i) w - dev α (c i) n

theorem best_meas {f : ℕ → S → ℝ} (hf : ∀ i, Measurable (f i)) (c : ℕ → ℝ) (α : ℝ) (n : ℕ) :
    Measurable (best f c α n) := by
  unfold best
  by_cases h : n = 0
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]
    have c1 : Continuous fun v : Finset.range (n+1) → ℝ =>
        (Finset.range (n+1)).attach.sup' (Finset.attach_nonempty_iff.2 (rng_ne n)) fun i => v i :=
      Continuous.finset_sup'_apply (Finset.attach_nonempty_iff.2 (rng_ne n)) fun i _ => continuous_apply i
    have e : (fun w : Fin n → S => (Finset.range (n+1)).sup' (rng_ne n) fun i => avg (f i) w - dev α (c i) n)
        = (fun v : Finset.range (n+1) → ℝ => (Finset.range (n+1)).attach.sup' (Finset.attach_nonempty_iff.2 (rng_ne n)) fun i => v i) ∘
          fun w i => avg (f i) w - dev α (c i) n := by
      funext w
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun i hi => Finset.le_sup' (fun i : Finset.range (n+1) => avg (f i) w - dev α (c i) n)
          (Finset.mem_attach _ ⟨i, hi⟩)
      · exact Finset.sup'_le (Finset.attach_nonempty_iff.2 (rng_ne n)) (fun i : Finset.range (n+1) => avg (f i) w - dev α (c i) n)
          fun i _ => Finset.le_sup' (fun i => avg (f i) w - dev α (c i) n) i.2
    rw [e]
    exact c1.measurable.comp (Measurable.of_eval fun i => (avg_meas (hf i)).sub_const _)

theorem best_honest (P : Measure S) [IsProbabilityMeasure P] {f : ℕ → S → ℝ} (hf : ∀ i, Measurable (f i))
    {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) (b : ∀ i s, |f i s| ≤ c i) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {B : ℝ} (hB : ∀ i, ∫ s, f i s ∂P ≤ B) (B0 : 0 ≤ B) (n : ℕ) :
    (Measure.pi fun _ : Fin n => P) {w | B < best f c α n w} ≤ ENNReal.ofReal (α / (n+1)^2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : {w : Fin 0 → S | B < best f c α 0 w} = ∅ := by
      ext w; simp [best, B0]
    rw [this, measure_empty]; exact zero_le
  have sub : {w : Fin n → S | B < best f c α n w} ⊆
      ⋃ i ∈ Finset.range (n+1), {w | ∫ s, f i s ∂P + dev α (c i) n ≤ avg (f i) w} := by
    intro w hw
    have hw' : B < best f c α n w := hw
    simp only [best, hn.ne', ite_false] at hw'
    obtain ⟨i, hi, h⟩ : ∃ i ∈ Finset.range (n+1), B < avg (f i) w - dev α (c i) n := by
      by_contra hc
      push Not at hc
      exact absurd (Finset.sup'_le (rng_ne n) (fun i => avg (f i) w - dev α (c i) n) hc) (not_le.2 hw')
    simp only [Set.mem_iUnion]
    refine ⟨i, hi, ?_⟩
    change ∫ s, f i s ∂P + dev α (c i) n ≤ avg (f i) w
    linarith [hB i]
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc _ ≤ ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (α / (n+1)^3) := Finset.sum_le_sum fun i _ => by
        rw [← dev_exp hα hα1 (hc i) hn]
        exact hoeffding P (hf i) (hc i) (b i) hn (Real.sqrt_nonneg _)
    _ = ENNReal.ofReal (α / (n+1)^2) := by
        rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul]
        congr 1
        rw [nsmul_eq_mul]; push_cast
        have : ((n:ℝ)+1) ≠ 0 := by positivity
        field_simp

theorem best_tendsto (P : Measure S) [IsProbabilityMeasure P] {f : ℕ → S → ℝ} (hf : ∀ i, Measurable (f i))
    {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) (b : ∀ i s, |f i s| ≤ c i) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {B : ℝ} (hB : ∀ i, ∫ s, f i s ∂P ≤ B) (B0 : 0 ≤ B) (sup : ∀ ε > 0, ∃ i, B - ε < ∫ s, f i s ∂P) :
    ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => best f c α n fun j : Fin n => w j) atTop (𝓝 B) := by

  have slln : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => P), ∀ i,
      Tendsto (fun n : ℕ => avg (f i) fun j : Fin n => w j) atTop (𝓝 (∫ s, f i s ∂P)) := by
    rw [ae_all_iff]
    intro i
    have ind : iIndepFun (fun (j : ℕ) (w : ℕ → S) => f i (w j)) (Measure.infinitePi fun _ : ℕ => P) :=
      iIndepFun_infinitePi (X := fun _ s => f i s) fun _ => hf i
    have pe := fun j => measurePreserving_eval_infinitePi (fun _ : ℕ => P) j
    have fi : Integrable (f i) P := Integrable.of_bound (hf i).aestronglyMeasurable (c i)
      (.of_forall fun s => b i s)
    have i0 : Integrable (fun w : ℕ → S => f i (w 0)) (Measure.infinitePi fun _ : ℕ => P) :=
      (pe 0).integrable_comp_of_integrable fi
    have id : ∀ j, IdentDistrib (fun w : ℕ → S => f i (w j)) (fun w => f i (w 0))
        (Measure.infinitePi fun _ : ℕ => P) (Measure.infinitePi fun _ : ℕ => P) := fun j => by
      have : IdentDistrib (fun w : ℕ → S => w j) (fun w => w 0)
          (Measure.infinitePi fun _ : ℕ => P) (Measure.infinitePi fun _ : ℕ => P) :=
        ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
          (pe j).map_eq.trans (pe 0).map_eq.symm⟩
      exact this.comp (hf i)
    have key := strong_law_ae_real (fun j (w : ℕ → S) => f i (w j)) i0
      (fun j k hjk => ind.indepFun hjk) id
    have e0 : ∫ w : ℕ → S, f i (w 0) ∂(Measure.infinitePi fun _ : ℕ => P) = ∫ s, f i s ∂P := by
      have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ => P) (φ := fun w : ℕ → S => w 0)
        (measurable_pi_apply 0).aemeasurable (f := f i) (hf i).aestronglyMeasurable
      rw [← h1]; exact congrArg (fun m => ∫ s, f i s ∂m) (pe 0).map_eq
    filter_upwards [key] with w hw
    rw [e0] at hw
    refine hw.congr fun n => ?_
    unfold avg; rw [Finset.sum_range]

  have bc : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ n : ℕ in atTop,
      w ∉ {w : ℕ → S | B < best f c α n fun j : Fin n => w j} := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (_root_.tsum_le_tsum fun n =>
      (le_of_eq ((infinitePi_first P n).measure_preimage (measurableSet_lt measurable_const
        (best_meas hf c α n)).nullMeasurableSet)).trans (best_honest P hf hc b hα hα1 hB B0 n)))
    have sm : Summable fun n : ℕ => α / ((n:ℝ)+1)^2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
      refine (this.mul_left α).congr fun n => ?_
      push_cast; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) sm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [slln, bc] with w h1 h2
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨i, hi⟩ := sup (ε/2) (by linarith)
  have t := (h1 i).sub (dev_tendsto α hα (c i))
  rw [sub_zero] at t
  have ev := t.eventually (lt_mem_nhds (show B - ε < ∫ s, f i s ∂P by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev.and (h2.and ((eventually_gt_atTop 0).and (eventually_ge_atTop i))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hN n hn.le
  have up : best f c α n (fun j : Fin n => w j) ≤ B := not_lt.1 a2
  have lo : avg (f i) (fun j : Fin n => w j) - dev α (c i) n ≤ best f c α n (fun j : Fin n => w j) := by
    simp only [best, a3.ne', ite_false]
    exact Finset.le_sup' (fun i => avg (f i) (fun j : Fin n => w j) - dev α (c i) n)
      (Finset.mem_range.2 (by omega))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem attains_of {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}
    {P : Measure 𝒳 → Dyn 𝒳 T → Pol 𝒳 T → Measure S} {W B : Measure 𝒳 → Dyn 𝒳 T → Pol 𝒳 T → ℝ}
    (hP : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T), IsProbabilityMeasure (P μ p π))
    {f : ℕ → S → ℝ} (hf : ∀ i, Measurable (f i)) {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) (b : ∀ i s, |f i s| ≤ c i)
    (valid : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (i : ℕ),
      ∫ s, f i s ∂(P μ p π) ≤ B μ p π)
    (tight : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T), ∀ ε > 0,
      ∃ i, B μ p π - ε < ∫ s, f i s ∂(P μ p π))
    (B0 : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T), 0 ≤ B μ p π)
    (hBW : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T), B μ p π ≤ W μ p π)
    {α : ℝ} (hα : 0 < α) : Attains α P W B := by
  have a0 : 0 < min α 1 := lt_min hα one_pos
  refine ⟨fun n => best f c (min α 1) n, fun n => best_meas hf c _ n, fun μ _ p π => ?_⟩
  have := hP μ p π
  refine ⟨fun n => ?_, best_tendsto _ hf hc b a0 (min_le_right _ _) (valid μ p π) (B0 μ p π) (tight μ p π)⟩
  refine (measure_mono fun w hw => lt_of_le_of_lt (hBW μ p π) hw).trans
    ((best_honest _ hf hc b a0 (min_le_right _ _) (valid μ p π) (B0 μ p π) n).trans
      (ENNReal.ofReal_le_ofReal ?_))
  refine (div_le_self a0.le ?_).trans (min_le_left _ _)
  exact one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

end Full
