import Full.Appendix.LossMean
import Full.Appendix.LossConf

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree} {s : Start 𝒳} {μ : Measure 𝒳}

theorem lo_base (s : Start 𝒳) (μ : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure (s.law μ)] : Nonempty (Base s μ) := by
  obtain ⟨a, b, ma, mb, a0, b0, e1, e2⟩ := pair_base μ (s.law μ)
  exact ⟨⟨μ + s.law μ, inferInstance, a, b, ma, mb, a0, b0, e1, e2⟩⟩

section score
variable (hs : s.Prob) (q : Dyn 𝒳 T) (γ : Pol 𝒳 T) {f : 𝒳 × Path T → ℝ} (mf : Measurable f) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
include hs mf hf

theorem lo_price : Measurable (price' s q γ f) ∧ (∀ x, price' s q γ f x ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
      ∫ y, price' s q γ f y.1 ∂law μ p π = ∫ y, f y ∂law (s.law μ) q γ := by
  cases s with
  | generated ν =>
    have := hs ν rfl
    refine ⟨measurable_const, fun x => ⟨integral_nonneg fun y => (hf y).1, ?_⟩, fun μ _ p π => ?_⟩
    · have := integral_mono (unit_int mf hf (law ν q γ)) (integrable_const (1:ℝ)) fun y => (hf y).2
      change ∫ y, f y ∂law ν q γ ≤ 1
      simpa using this
    · change ∫ _y, (∫ y, f y ∂law ν q γ) ∂law μ p π = ∫ y, f y ∂law ν q γ
      simp
  | recorded =>
    have mp : Measurable (price' .recorded q γ f) := by
      change Measurable fun x => ∑ w, mass (q.tab x) (γ.tab x) w * f (x, w)
      exact Finset.measurable_fun_sum _ fun w _ => (q.mass_meas γ w).mul (slice_meas mf w)
    have bp : ∀ x, price' .recorded q γ f x ∈ Set.Icc (0:ℝ) 1 := fun x => by
      change ∑ w, mass (q.tab x) (γ.tab x) w * f (x, w) ∈ Set.Icc (0:ℝ) 1
      have m0 := mass_nonneg (q.rows x) (γ.rows x)
      refine ⟨Finset.sum_nonneg fun w _ => mul_nonneg (m0 w) (hf _).1, ?_⟩
      rw [← mass_sum T _ _ (q.rows x) (γ.rows x)]
      exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (m0 w) (hf _).2
    refine ⟨mp, bp, fun μ _ p π => ?_⟩
    have e1 := int_law μ p π (g := fun y : 𝒳 × Path T => price' .recorded q γ f y.1) (mp.comp measurable_fst) (c := 1) fun y => unit_abs (bp y.1)
    change _ = ∫ y, f y ∂law μ q γ
    rw [e1, int_law μ q γ mf (c := 1) fun y => unit_abs (hf y)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ∑ w, mass (p.tab x) (π.tab x) w * price' .recorded q γ f x = ∑ w, mass (q.tab x) (γ.tab x) w * f (x, w)
    rw [← Finset.sum_mul, mass_sum T _ _ (p.rows x) (π.rows x), one_mul]; rfl

variable {k : ℕ} (g : Grid k)

def lo_S (s : Start 𝒳) (q : Dyn 𝒳 T) (γ : Pol 𝒳 T) (f : 𝒳 × Path T → ℝ) (g : Grid k) (y : 𝒳 × Path T) : ℝ :=
  f y * (Dprod γ y / g.up (Dprod γ y)) - price' s q γ f y.1

theorem lo_Sm : Measurable (lo_S s q γ f g) :=
  (mf.mul ((lo_Dm γ).div (g.lo_upm γ))).sub ((lo_price hs q γ mf hf).1.comp measurable_fst)

theorem lo_Sb (y : 𝒳 × Path T) : lo_S s q γ f g y ∈ Set.Icc (-1:ℝ) 1 := by
  have r1 := lo_ratio γ g y
  have h1 : 0 ≤ f y * (Dprod γ y / g.up (Dprod γ y)) := mul_nonneg (hf y).1 r1.1
  have h2 : f y * (Dprod γ y / g.up (Dprod γ y)) ≤ 1 := Full.mul_le_one' (hf y).2 r1.1 r1.2
  have h3 := (lo_price hs q γ mf hf).2.1 y.1
  unfold lo_S
  exact ⟨by linarith [h3.2], by linarith [h3.1]⟩

theorem lo_corrected (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    ∫ y, lo_S s q γ f g y ∂law μ p π - meanCharge g μ p π γ f = Jf g s q μ p π γ f := by
  have r1 := lo_ratio γ g
  have r2 := lo_ratio2 π γ g
  have m1 : Measurable fun y => f y * (Dprod γ y / g.up (Dprod γ y)) := mf.mul ((lo_Dm γ).div (g.lo_upm γ))
  have m2 : Measurable fun y => f y * (Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y))) :=
    mf.mul ((lo_Dm γ).div ((g.lo_upm π).max (g.lo_upm γ)))
  have i1 : Integrable (fun y => f y * (Dprod γ y / g.up (Dprod γ y))) (law μ p π) :=
    unit_int m1 (fun y => ⟨mul_nonneg (hf y).1 (r1 y).1, Full.mul_le_one' (hf y).2 (r1 y).1 (r1 y).2⟩) _
  have i2 : Integrable (fun y => f y * (Dprod γ y / max (g.up (Dprod π y)) (g.up (Dprod γ y)))) (law μ p π) :=
    unit_int m2 (fun y => ⟨mul_nonneg (hf y).1 (r2 y).1, Full.mul_le_one' (hf y).2 (r2 y).1 (r2 y).2⟩) _
  obtain ⟨mp, bp, ep⟩ := lo_price hs q γ mf hf
  have i3 : Integrable (fun y : 𝒳 × Path T => price' s q γ f y.1) (law μ p π) := unit_int (mp.comp measurable_fst) (fun y => bp y.1) _
  rw [lo_charge_mean p π γ mf hf g, integral_sub i1 i2]
  unfold lo_S Jf
  rw [integral_sub i1 i3, ep]; ring

end score

theorem lo_sqrt {L m : ℝ} (hm : 0 < m) : (1 - -1) * Real.sqrt (L / (2*m)) = Real.sqrt (2 * L / m) := by
  have e : 2 * L / m = 2 ^ 2 * (L / (2*m)) := by field_simp
  rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring

theorem lo_compl {Y : Type*} [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] {A B : Set Y} {β : ℝ} (hβ : 0 ≤ β)
    (h : P A ≤ ENNReal.ofReal β) (hB : ∀ y, y ∉ A → y ∈ B) : ENNReal.ofReal (1 - β) ≤ P B := by
  have h1 : (1:ℝ≥0∞) ≤ P B + P A := by
    have h2 : P Set.univ ≤ P (B ∪ A) := measure_mono fun y _ => by
      by_cases hy : y ∈ A
      · exact Or.inr hy
      · exact Or.inl (hB y hy)
    rw [measure_univ] at h2
    exact h2.trans (measure_union_le _ _)
  rw [ENNReal.ofReal_sub _ hβ, ENNReal.ofReal_one]
  exact tsub_le_iff_right.2 (h1.trans (add_le_add_right h _))

theorem lo_halves {α : ℝ} (hα : 0 ≤ α) : ENNReal.ofReal α = ENNReal.ofReal (α/2) + ENNReal.ofReal (α/2) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

theorem corollary1 : Corollary1 := by
  intro 𝒳 _ T s hs q γ f mf hf m k hk g J hJ b hb hcap α β hα α1 hβ β1 μ _ p π L P τ
  have := lo_law_prob hs μ
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (J ⟨0, hk⟩).2
  have m0 : (0:ℝ) < m := Nat.cast_pos.2 hm
  have k0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  let Z : Fin k → 𝒳 × Path T → ℝ := fun i y => g.charge i (f y) (Dprod γ y) (bit π (g.t i.castSucc) y)
  have mZ : ∀ i, Measurable (Z i) := fun i => lo_chm π γ mf g i
  have hZ : ∀ i y, Z i y ∈ Set.Icc 0 b := fun i y => ⟨g.lo_charge0 i (hf y).1 _, (g.lo_charge_le i (hf y).1 _).trans (hcap i y)⟩
  have mS := lo_Sm hs q γ mf hf g
  have bS := lo_Sb hs q γ mf hf g
  set ES := ∫ y, lo_S s q γ f g y ∂law μ p π with hES
  have eJ : ES - meanCharge g μ p π γ f = Jf g s q μ p π γ f := lo_corrected hs q γ mf hf g μ p π
  have eM : meanCharge g μ p π γ f = (∑ i, ∫ y, Z i y ∂law μ p π) / k := rfl
  let U : (Fin m → 𝒳 × Path T) → ℝ := fun w => if b = 0 then 0 else lo_U k b (α/2) fun i => Z i (w (J i))
  have eL : ∀ w, L w = max 0 ((∑ i, lo_S s q γ f g (w i)) / m - Real.sqrt (2 * Real.log (2/α) / m) - U w) := fun w => rfl
  have la : 0 ≤ Real.log (2/α) := Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith)
  have lb : 0 ≤ Real.log (2/β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have ia : 1 / (α/2) = 2/α := one_div_div _ _
  have ib : 1 / (β/2) = 2/β := one_div_div _ _

  have zero : b = 0 → (∑ i, ∫ y, Z i y ∂law μ p π) / k = 0 := fun h0 => by
    have : ∀ i y, Z i y = 0 := fun i y => le_antisymm (by have := (hZ i y).2; rwa [h0] at this) (hZ i y).1
    simp [this]
  constructor
  ·
    have JV : Jf g s q μ p π γ f ≤ V s q μ p π := by
      obtain ⟨B⟩ := lo_base s μ
      obtain ⟨h1, h2, h3, h4, _⟩ := proposition3 𝒳 T s hs q μ B p π γ f mf hf k g
      linarith
    have b1 := lo_hoeff (law μ p π) mS (by norm_num : (-1:ℝ) < 1) bS hm (half_pos hα) (by linarith)
    rw [ia, lo_sqrt m0] at b1
    have b2 : P {w | U w < (∑ i, ∫ y, Z i y ∂law μ p π) / k} ≤ ENNReal.ofReal (α/2) := by
      by_cases h0 : b = 0
      · have : {w | U w < (∑ i, ∫ y, Z i y ∂law μ p π) / k} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun w hw => ?_
          have hw' : U w < (∑ i, ∫ y, Z i y ∂law μ p π) / k := hw
          rw [zero h0] at hw'; simp only [U, h0, ite_true] at hw'; exact lt_irrefl _ hw'
        rw [this, measure_empty]; exact zero_le
      · have eU : ∀ w, U w = lo_U k b (α/2) fun i => Z i (w (J i)) := fun w => by simp only [U, h0, ite_false]
        simp_rw [eU]
        exact lo_upper (law μ p π) hJ hk mZ (lt_of_le_of_ne hb (Ne.symm h0)) hZ (half_pos hα)
    rw [lo_halves hα.le]
    refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans (add_le_add b1 b2))
    by_contra hc
    obtain ⟨c1, c2⟩ := not_or.1 hc
    have c1' : ¬ ES + Real.sqrt (2 * Real.log (2/α) / m) ≤ (∑ i, lo_S s q γ f g (w i)) / m := c1
    have c2' : ¬ U w < (∑ i, ∫ y, Z i y ∂law μ p π) / k := c2
    push Not at c1' c2'
    have hw' : V s q μ p π < L w := hw
    rw [eL] at hw'
    refine absurd hw' (not_lt.2 (max_le (tv_nonneg _ _) ?_))
    rw [eM] at eJ
    linarith
  ·
    intro B Λ
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := proposition3 𝒳 T s hs q μ B p π γ f mf hf k g
    have b1 := lo_hoeff' (law μ p π) mS (by norm_num : (-1:ℝ) < 1) bS hm (half_pos hβ) (by linarith)
    rw [ib, lo_sqrt m0] at b1
    set W := (∑ i, ∫ y, Z i y ∂law μ p π) / k with hW
    have e1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have W0 : 0 ≤ W := div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun y => (hZ i y).1) k0.le
    have b2 : P {w | 2 * ((Real.exp 1 - 1) * W) + 2 * b * (Real.log (2/α) + Real.log (2/β)) / k < U w} ≤ ENNReal.ofReal (β/2) := by
      by_cases h0 : b = 0
      · have : {w | 2 * ((Real.exp 1 - 1) * W) + 2 * b * (Real.log (2/α) + Real.log (2/β)) / k < U w} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun w hw => ?_
          have hw' : 2 * ((Real.exp 1 - 1) * W) + 2 * b * (Real.log (2/α) + Real.log (2/β)) / k < U w := hw
          rw [show W = 0 from zero h0] at hw'
          simp only [U, h0, ite_true, mul_zero, zero_mul, zero_div, add_zero] at hw'; exact lt_irrefl _ hw'
        rw [this, measure_empty]; exact zero_le
      · have b0 : 0 < b := lt_of_le_of_ne hb (Ne.symm h0)
        have b3 := lo_mean_upper (law μ p π) hJ hk mZ b0 hZ (half_pos hβ)
        rw [ib] at b3
        refine (measure_mono fun w hw => ?_).trans b3
        have hw' : 2 * ((Real.exp 1 - 1) * W) + 2 * b * (Real.log (2/α) + Real.log (2/β)) / k < U w := hw
        have eU : U w = lo_U k b (α/2) fun i => Z i (w (J i)) := by simp only [U, h0, ite_false]
        have h9 := lo_U_le b0 hk (δ := α/2) (z := fun i => Z i (w (J i))) fun i => hZ i _
        rw [ia] at h9
        rw [eU] at hw'
        change (Real.exp 1 - 1) * W + b * Real.log (2/β) / k ≤ (∑ i, Z i (w (J i))) / k
        have e2 : 2 * b * (Real.log (2/α) + Real.log (2/β)) / k = 2 * b * Real.log (2/α) / k + 2 * (b * Real.log (2/β) / k) := by ring
        rw [e2] at hw'
        linarith
    have b4 := (measure_union_le _ _).trans (add_le_add b1 b2)
    rw [← lo_halves hβ.le] at b4
    refine lo_compl P hβ.le b4 fun w hw => ?_
    obtain ⟨c1, c2⟩ := not_or.1 hw
    have c1' : ¬ (∑ i, lo_S s q γ f g (w i)) / m ≤ ES - Real.sqrt (2 * Real.log (2/β) / m) := c1
    have c2' : ¬ 2 * ((Real.exp 1 - 1) * W) + 2 * b * (Real.log (2/α) + Real.log (2/β)) / k < U w := c2
    push Not at c1' c2'
    change V s q μ p π - L w ≤ _
    have c3 : (∑ i, lo_S s q γ f g (w i)) / m - Real.sqrt (2 * Real.log (2/α) / m) - U w ≤ L w := by rw [eL]; exact le_max_right _ _
    rw [eM] at eJ
    have h8' : W ≤ τ + Λ * g.gap := h8
    have h9 := mul_le_mul_of_nonneg_left h8' e1
    have h10 : 2 * (Real.exp 1 - 1) * (τ + Λ * g.gap) = 2 * ((Real.exp 1 - 1) * (τ + Λ * g.gap)) := by ring
    rw [h10]
    linarith

end Full
