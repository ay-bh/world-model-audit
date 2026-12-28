import Full.Appendix.SupportCode
import Full.Appendix.SupportProb
import Full.Lower
import Full.Appendix.Defs

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def sbAvg {n : ℕ} (φ : 𝒳 × Path T → ℝ) (w : Fin n → 𝒳 × Path T) : ℝ := (∑ i, φ (w i)) / n

theorem sbAvg_meas {n : ℕ} {φ : 𝒳 × Path T → ℝ} (mφ : Measurable φ) : Measurable (sbAvg (n := n) φ) :=
  (Finset.measurable_fun_sum _ fun i _ => mφ.comp (measurable_pi_apply i)).div_const _

def sbF (S : Set (𝒳 × Path T)) (γ : Pol 𝒳 T) (k : ℕ) (i : Fin k) : Set ((𝒳 × Path T) × Bool) :=
  {y | y.1 ∉ S ∨ sbD γ y.1 < 1 / (k:ℝ) ^ 2 ∨ y.2 ≠ sbQ k i (sbD γ y.1)}

theorem sbF_meas {S : Set (𝒳 × Path T)} (hS : MeasurableSet S) (γ : Pol 𝒳 T) (k : ℕ) (i : Fin k) : MeasurableSet (sbF S γ k i) := by
  have m1 := (sbD_meas γ).comp (measurable_fst : Measurable fun y : (𝒳 × Path T) × Bool => y.1)
  exact (measurable_fst hS.compl).union ((measurableSet_lt m1 measurable_const).union
    (measurableSet_eq_fun measurable_snd ((sbQ_meas k i).comp m1)).compl)

def sbA (S : Set (𝒳 × Path T)) (γ π : Pol 𝒳 T) (k : ℕ) (i : Fin k) : Set (𝒳 × Path T) :=
  {y | (y, sbQ k i (sbD π y)) ∈ sbF S γ k i}

theorem sbA_meas {S : Set (𝒳 × Path T)} (hS : MeasurableSet S) (γ π : Pol 𝒳 T) (k : ℕ) (i : Fin k) : MeasurableSet (sbA S γ π k i) :=
  (measurable_id.prodMk ((sbQ_meas k i).comp (sbD_meas π))) (sbF_meas hS γ k i)

def sbX (S : Set (𝒳 × Path T)) (π γ : Pol 𝒳 T) (y : 𝒳 × Path T) : ℝ := 1 - S.indicator (fun _ => 1) y * (1 - sbR π γ y)

theorem sbX_meas {S : Set (𝒳 × Path T)} (hS : MeasurableSet S) (π γ : Pol 𝒳 T) : Measurable (sbX S π γ) :=
  measurable_const.sub ((measurable_const.indicator hS).mul (measurable_const.sub (sbR_meas π γ)))

theorem sbX_mem (S : Set (𝒳 × Path T)) (π γ : Pol 𝒳 T) (y : 𝒳 × Path T) : sbX S π γ y ∈ Set.Icc (0:ℝ) 1 := by
  have h := sbR_mem π γ y
  unfold sbX
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [Set.indicator_of_notMem hy]; norm_num

theorem sbX_mean {S : Set (𝒳 × Path T)} (hS : MeasurableSet S) (π γ : Pol 𝒳 T) {k : ℕ} (hk : 144 ≤ k)
    (P : Measure (𝒳 × Path T)) [IsProbabilityMeasure P] :
    ∫ y, sbX S π γ y ∂P ≤ (13 * ∑ i, P.real (sbA S γ π k i) + 12) / k := by
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let B : Set (𝒳 × Path T) := {y | y ∉ S ∨ sbD γ y < 1 / (k:ℝ) ^ 2}
  have mB : MeasurableSet B := hS.compl.union (measurableSet_lt (sbD_meas γ) measurable_const)
  have mA := sbA_meas hS γ π k
  have pt : ∀ y, sbX S π γ y ≤ B.indicator (fun _ => 1) y + (12 * ∑ i, (sbA S γ π k i).indicator (fun _ => 1) y + 12) / k := fun y => by
    have s0 : 0 ≤ ∑ i, (sbA S γ π k i).indicator (fun _ => (1:ℝ)) y :=
      Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hB : y ∈ B
    · rw [Set.indicator_of_mem hB]
      have : 0 ≤ (12 * ∑ i, (sbA S γ π k i).indicator (fun _ => (1:ℝ)) y + 12) / k := by positivity
      linarith [(sbX_mem S π γ y).2]
    · rw [Set.indicator_of_notMem hB, zero_add]
      have h1 : ¬ (y ∉ S ∨ sbD γ y < 1 / (k:ℝ) ^ 2) := hB
      push Not at h1
      have h2 : sbX S π γ y = sbR π γ y := by unfold sbX; rw [Set.indicator_of_mem h1.1]; ring
      rw [h2]
      refine (sb_code hk (sbD_nonneg π y) (sbD_le_one π y) h1.2).trans ?_
      refine div_le_div_of_nonneg_right ?_ kp.le
      have cnt : (sbC k (sbD π y) (sbD γ y) : ℝ) ≤ ∑ i, (sbA S γ π k i).indicator (fun _ => (1:ℝ)) y := by
        unfold sbC
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hi
        · rw [Set.indicator_of_mem (show y ∈ sbA S γ π k i from Or.inr (Or.inr hi))]
        · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      linarith
  have iA : ∀ i, Integrable ((sbA S γ π k i).indicator fun _ => (1:ℝ)) P := fun i => (integrable_const 1).indicator (mA i)
  have iB : Integrable (B.indicator fun _ => (1:ℝ)) P := (integrable_const 1).indicator mB
  have iS : Integrable (fun y => ∑ i, (sbA S γ π k i).indicator (fun _ => (1:ℝ)) y) P := integrable_finsetSum _ fun i _ => iA i
  have i3 : Integrable (fun y => (12 * ∑ i, (sbA S γ π k i).indicator (fun _ => (1:ℝ)) y + 12) / k) P :=
    ((iS.const_mul 12).add (integrable_const _)).div_const _
  have h1 := integral_mono (Integrable.of_bound (sbX_meas hS π γ).aestronglyMeasurable 1 (.of_forall fun y => by
    rw [Real.norm_of_nonneg (sbX_mem S π γ y).1]; exact (sbX_mem S π γ y).2)) (iB.add i3) pt
  refine h1.trans ?_
  have e1 : ∀ A : Set (𝒳 × Path T), MeasurableSet A → ∫ y, A.indicator (fun _ => (1:ℝ)) y ∂P = P.real A := fun A hA => by
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have e2 : ∫ y, (B.indicator (fun _ => (1:ℝ)) y + (12 * ∑ i, (sbA S γ π k i).indicator (fun _ => (1:ℝ)) y + 12) / k) ∂P
      = P.real B + (12 * ∑ i, P.real (sbA S γ π k i) + 12) / k := by
    rw [integral_add iB i3, integral_div, integral_add (iS.const_mul 12) (integrable_const _), integral_const_mul,
      integral_finsetSum _ fun i _ => iA i, e1 B mB]
    simp_rw [e1 _ (mA _)]
    simp
  change ∫ y, (B.indicator (fun _ => (1:ℝ)) y + (12 * ∑ i, (sbA S γ π k i).indicator (fun _ => (1:ℝ)) y + 12) / k) ∂P ≤ _
  rw [e2]
  have h2 : k * P.real B ≤ ∑ i, P.real (sbA S γ π k i) := by
    have : ∑ _i : Fin k, P.real B ≤ ∑ i, P.real (sbA S γ π k i) := Finset.sum_le_sum fun i _ =>
      measureReal_mono fun y hy => hy.elim Or.inl fun h => Or.inr (Or.inl h)
    simpa using this
  have h3 : P.real B ≤ (∑ i, P.real (sbA S γ π k i)) / k := by rw [le_div_iff₀ kp]; linarith
  refine (add_le_add_left h3 _).trans (le_of_eq ?_)
  ring

open Classical in

def sbL (S : Set (𝒳 × Path T)) (γ : Pol 𝒳 T) (φ : 𝒳 × Path T → ℝ) (dev K : ℝ) {n k : ℕ} (hk : k ≤ n)
    (z : (Fin n → 𝒳 × Path T) × (Fin k → Bool)) : ℝ :=
  if ∃ i : Fin k, (z.1 (i.castLE hk), z.2 i) ∈ sbF S γ k i then 0 else max 0 (sbAvg φ z.1 - dev - K / k)

theorem sbL_meas {S : Set (𝒳 × Path T)} (hS : MeasurableSet S) (γ : Pol 𝒳 T) {φ : 𝒳 × Path T → ℝ} (mφ : Measurable φ)
    (dev K : ℝ) {n k : ℕ} (hk : k ≤ n) : Measurable (sbL S γ φ dev K hk) := by
  unfold sbL
  refine Measurable.ite ?_ measurable_const (measurable_const.max ((((sbAvg_meas mφ).comp measurable_fst).sub_const _).sub_const _))
  have e : {z : (Fin n → 𝒳 × Path T) × (Fin k → Bool) | ∃ i : Fin k, (z.1 (i.castLE hk), z.2 i) ∈ sbF S γ k i}
      = ⋃ i : Fin k, (fun z => (z.1 (i.castLE hk), z.2 i)) ⁻¹' sbF S γ k i := by ext z; simp
  rw [e]
  exact .iUnion fun i => (((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
    (sbF_meas hS γ k i)

end Full
