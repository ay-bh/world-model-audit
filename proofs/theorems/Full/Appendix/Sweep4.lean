import Full.Conc

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Topology

noncomputable section
namespace Full

variable {S : Type} [MeasurableSpace S]

theorem sw_hoeff (P : Measure S) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {f : Fin n → S → ℝ} (hf : ∀ j, Measurable (f j)) {c : ℝ}
    (hc : 0 < c) (b : ∀ j s, |f j s| ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P) {w | (∑ j, ∫ s, f j s ∂P) / n + t ≤ (∑ j, f j (w j)) / n} ≤
      ENNReal.ofReal (Real.exp (-(n * t ^ 2) / (2 * c ^ 2))) := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hs : ∀ j, HasSubgaussianMGF (fun s => f j s - ∫ s, f j s ∂P) ((‖c - -c‖₊ / 2) ^ 2) P := fun j =>
    hasSubgaussianMGF_of_mem_Icc (hf j).aemeasurable (.of_forall fun s => abs_le.1 (b j s))
  have hX : ∀ j : Fin n, HasSubgaussianMGF (fun w : Fin n → S => f j (w j) - ∫ s, f j s ∂P)
      ((‖c - -c‖₊ / 2) ^ 2) (Measure.pi fun _ : Fin n => P) := by
    intro j
    have e := measurePreserving_eval (fun _ : Fin n => P) j
    refine HasSubgaussianMGF.of_map (Y := fun w : Fin n → S => w j)
      (X := fun s => f j s - ∫ s, f j s ∂P) (measurable_pi_apply j).aemeasurable ?_
    rw [e.map_eq]; exact hs j
  have ind : iIndepFun (fun (j : Fin n) (w : Fin n → S) => f j (w j) - ∫ s, f j s ∂P)
      (Measure.pi fun _ : Fin n => P) :=
    iIndepFun_pi (X := fun j s => f j s - ∫ s, f j s ∂P) fun j => ((hf j).sub_const _).aemeasurable
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind (s := Finset.univ) (fun j _ => hX j)
    (ε := n * t) (by positivity)
  have cc : ((‖c - -c‖₊ / 2) ^ 2 : ℝ≥0) = (⟨c, hc.le⟩ : ℝ≥0) ^ 2 := by
    congr 1; ext; push_cast
    rw [Real.norm_of_nonneg (by linarith)]
    change (c - -c) / 2 = c; ring
  rw [cc] at this
  have e1 : {w : Fin n → S | (∑ j, ∫ s, f j s ∂P) / n + t ≤ (∑ j, f j (w j)) / n}
      = {w | (n:ℝ) * t ≤ ∑ j, (f j (w j) - ∫ s, f j s ∂P)} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    have k : (∑ j, f j (w j)) - ∑ j, ∫ s, f j s ∂P - n * t = n * ((∑ j, f j (w j)) / n - ((∑ j, ∫ s, f j s ∂P) / n + t)) := by
      field_simp; ring
    rw [Finset.sum_sub_distrib, ← sub_nonneg (b := (n:ℝ) * t), k, mul_nonneg_iff_of_pos_left n0, sub_nonneg]
  rw [e1, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (this.trans (le_of_eq ?_))
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  change -(n * t) ^ 2 / (2 * (n * c ^ 2)) = _
  field_simp

def sw_best {n : ℕ} (f : ℕ → Fin n → S → ℝ) (d : ℝ) (w : Fin n → S) : ℝ :=
  max 0 ((Finset.range (n+1)).sup' (rng_ne n) fun i => (∑ j, f i j (w j)) / n - d)

theorem sw_best_meas {n : ℕ} {f : ℕ → Fin n → S → ℝ} (hf : ∀ i j, Measurable (f i j)) (d : ℝ) : Measurable (sw_best f d) := by
  refine measurable_const.max ?_
  exact Finset.measurable_range_sup'' (f := fun i (w : Fin n → S) => (∑ j, f i j (w j)) / n - d) fun i _ =>
    ((Finset.measurable_fun_sum _ fun j _ => (hf i j).comp (measurable_pi_apply j)).div_const _).sub_const _

section
variable (P : Measure S) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {f : ℕ → Fin n → S → ℝ} (hf : ∀ i j, Measurable (f i j))
  {c : ℝ} (hc : 0 < c) (b : ∀ i j s, |f i j s| ≤ c) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
include hn hf hc b hα hα1

theorem sw_tail (i : ℕ) : (Measure.pi fun _ : Fin n => P) {w | (∑ j, ∫ s, f i j s ∂P) / n + dev α c n ≤ (∑ j, f i j (w j)) / n}
    ≤ ENNReal.ofReal (α / (n+1)^3) := by
  rw [← dev_exp hα hα1 hc hn]
  exact sw_hoeff P hn (hf i) hc (b i) (Real.sqrt_nonneg _)

theorem sw_tail_low (i : ℕ) : (Measure.pi fun _ : Fin n => P) {w | (∑ j, f i j (w j)) / n ≤ (∑ j, ∫ s, f i j s ∂P) / n - dev α c n}
    ≤ ENNReal.ofReal (α / (n+1)^3) := by
  have := sw_tail P hn (f := fun i j s => -f i j s) (fun i j => (hf i j).neg) hc (fun i j s => by rw [abs_neg]; exact b i j s) hα hα1 i
  refine le_trans (le_of_eq ?_) this
  congr 1; ext w
  simp only [Set.mem_ofPred_eq, integral_neg, Finset.sum_neg_distrib, neg_div]
  constructor <;> intro h <;> linarith

theorem sw_best_honest {B : ℝ} (B0 : 0 ≤ B) (hB : ∀ i, (∑ j, ∫ s, f i j s ∂P) / n ≤ B) :
    (Measure.pi fun _ : Fin n => P) {w | B < sw_best f (dev α c n) w} ≤ ENNReal.ofReal (α / (n+1)^2) := by
  have sub : {w : Fin n → S | B < sw_best f (dev α c n) w} ⊆
      ⋃ i ∈ Finset.range (n+1), {w | (∑ j, ∫ s, f i j s ∂P) / n + dev α c n ≤ (∑ j, f i j (w j)) / n} := by
    intro w hw
    have hw' : B < sw_best f (dev α c n) w := hw
    obtain ⟨i, hi, h⟩ : ∃ i ∈ Finset.range (n+1), B < (∑ j, f i j (w j)) / n - dev α c n := by
      by_contra hc
      push Not at hc
      exact absurd (max_le B0 (Finset.sup'_le (rng_ne n) (fun i => (∑ j, f i j (w j)) / n - dev α c n) hc)) (not_le.2 hw')
    simp only [Set.mem_iUnion]
    refine ⟨i, hi, ?_⟩
    change (∑ j, ∫ s, f i j s ∂P) / n + dev α c n ≤ (∑ j, f i j (w j)) / n
    linarith [hB i]
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc _ ≤ ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (α / (n+1)^3) := Finset.sum_le_sum fun i _ =>
        sw_tail P hn hf hc b hα hα1 i
    _ = ENNReal.ofReal (α / (n+1)^2) := by
        rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul]
        congr 1
        rw [nsmul_eq_mul]; push_cast
        have : ((n:ℝ)+1) ≠ 0 := by positivity
        field_simp

end

theorem sw_summable (α : ℝ) (hα : 0 < α) {m : ℕ → ℝ≥0∞} (h : ∀ n, m n ≤ ENNReal.ofReal (α / ((n:ℝ)+1)^2)) : ∑' n, m n ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h)
  have sm : Summable fun n : ℕ => α / ((n:ℝ)+1)^2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    refine (this.mul_left α).congr fun n => ?_
    push_cast; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) sm]
  exact ENNReal.ofReal_ne_top

theorem sw_best_tendsto (P : Measure S) [IsProbabilityMeasure P] {f : (n : ℕ) → ℕ → Fin n → S → ℝ} (hf : ∀ n i j, Measurable (f n i j))
    {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) (b : ∀ n, 2 ≤ n → ∀ i j s, |f n i j s| ≤ c n) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hd : Tendsto (fun n => dev α (c n) n) atTop (𝓝 0)) {B : ℝ} (B0 : 0 ≤ B)
    (hB : ∀ n, 2 ≤ n → ∀ i, (∑ j, ∫ s, f n i j s ∂P) / n ≤ B)
    (sup : ∀ ε > 0, ∃ i, ∀ᶠ n : ℕ in atTop, B - ε < (∑ j, ∫ s, f n i j s ∂P) / n)
    {U : Type} [MeasurableSpace U] (Pr : Measure U) [IsProbabilityMeasure Pr] {w : (n : ℕ) → U → Fin n → S} (mw : ∀ n, Measurable (w n))
    (hw : ∀ n, Pr.map (w n) = Measure.pi fun _ : Fin n => P) {L : ℕ → U → ℝ}
    (hL : ∀ n, 2 ≤ n → ∀ u, L n u = sw_best (f n) (dev α (c n) n) (w n u)) :
    ∀ᵐ u ∂Pr, Tendsto (fun n => L n u) atTop (𝓝 B) := by
  have mavg : ∀ n i, Measurable fun w : Fin n → S => (∑ j, f n i j (w j)) / n := fun n i =>
    (Finset.measurable_fun_sum _ fun j _ => (hf n i j).comp (measurable_pi_apply j)).div_const _
  have up : ∀ᵐ u ∂Pr, ∀ᶠ n : ℕ in atTop, u ∉ {u | 2 ≤ n ∧ B < sw_best (f n) (dev α (c n) n) (w n u)} := by
    refine ae_eventually_notMem (sw_summable α hα fun n => ?_)
    by_cases h : 2 ≤ n
    · have e : {u | 2 ≤ n ∧ B < sw_best (f n) (dev α (c n) n) (w n u)} = w n ⁻¹' {x | B < sw_best (f n) (dev α (c n) n) x} := by
        ext u; simp [h]
      rw [e, ← Measure.map_apply (mw n) (measurableSet_lt measurable_const (sw_best_meas (hf n) _)), hw n]
      exact sw_best_honest P (by omega) (hf n) (hc n) (b n h) hα hα1 B0 (hB n h)
    · have e : {u | 2 ≤ n ∧ B < sw_best (f n) (dev α (c n) n) (w n u)} = ∅ := by ext u; simp [h]
      rw [e, measure_empty]; exact zero_le
  have lo : ∀ᵐ u ∂Pr, ∀ i, ∀ᶠ n : ℕ in atTop,
      u ∉ {u | 2 ≤ n ∧ (∑ j, f n i j (w n u j)) / n ≤ (∑ j, ∫ s, f n i j s ∂P) / n - dev α (c n) n} := by
    rw [ae_all_iff]; intro i
    refine ae_eventually_notMem (sw_summable α hα fun n => ?_)
    by_cases h : 2 ≤ n
    · have e : {u | 2 ≤ n ∧ (∑ j, f n i j (w n u j)) / n ≤ (∑ j, ∫ s, f n i j s ∂P) / n - dev α (c n) n}
          = w n ⁻¹' {x | (∑ j, f n i j (x j)) / n ≤ (∑ j, ∫ s, f n i j s ∂P) / n - dev α (c n) n} := by
        ext u; simp [h]
      rw [e, ← Measure.map_apply (mw n) (measurableSet_le (mavg n i) measurable_const), hw n]
      refine (sw_tail_low P (by omega) (hf n) (hc n) (b n h) hα hα1 i).trans (ENNReal.ofReal_le_ofReal ?_)
      have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      exact div_le_div_of_nonneg_left hα.le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    · have e : {u | 2 ≤ n ∧ (∑ j, f n i j (w n u j)) / n ≤ (∑ j, ∫ s, f n i j s ∂P) / n - dev α (c n) n} = ∅ := by ext u; simp [h]
      rw [e, measure_empty]; exact zero_le
  filter_upwards [up, lo] with u h1 h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i, hi⟩ := sup (ε/2) (by linarith)
  have ev := hd.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by linarith))
  filter_upwards [h1, h2 i, hi, ev, eventually_ge_atTop 2, eventually_ge_atTop i] with n a1 a2 a3 a4 a5 a6
  have a1' : ¬ (2 ≤ n ∧ B < sw_best (f n) (dev α (c n) n) (w n u)) := a1
  have a2' : ¬ (2 ≤ n ∧ (∑ j, f n i j (w n u j)) / n ≤ (∑ j, ∫ s, f n i j s ∂P) / n - dev α (c n) n) := a2
  push Not at a1' a2'
  have u1 := a1' a5
  have u2 := a2' a5
  have u3 : (∑ j, f n i j (w n u j)) / n - dev α (c n) n ≤ sw_best (f n) (dev α (c n) n) (w n u) :=
    (Finset.le_sup' (fun i => (∑ j, f n i j (w n u j)) / n - dev α (c n) n) (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
  rw [hL n a5 u, Real.dist_eq, abs_lt]
  constructor <;> linarith

end Full
