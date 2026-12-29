import Full.Appendix.AgreementTally
import Full.Appendix.AgreementTight

/-! Recover trajectory error using an aggregate count of matching draws. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def ta_H (j : ℝ) (φ : TaRef 𝒳 T) (y : 𝒳 × Run1 T) : ℝ :=
  φ.f y.1 (Aug.run T y.2) - j * ta_pen T (φ.u y.1) y.2

def ta_c (T : Tree) (N : ℕ) (j : ℝ) : ℝ := Fintype.card (Path T) * Real.sqrt (2 ^ N / j)

def ta_B (T : Tree) (j : ℝ) : ℝ := 1 + j * (3 * Fintype.card (TaEnt T))

section
variable {φ : TaRef 𝒳 T} (mφ : Measurable φ) (hφ : ∀ y, φ y ∈ Set.Icc (0:ℝ) 1) {j : ℝ} (hj : 0 < j)

include mφ in
theorem ta_H_meas (j : ℝ) : Measurable (ta_H j φ) :=
  meas_uncurry (f := fun x (a : Run1 T) => φ.f x (Aug.run T a) - j * ta_pen T (φ.u x) a) fun a =>
    (TaRef.f_meas mφ _).sub (((ta_pen_meas T a).comp (TaRef.u_meas mφ)).const_mul j)

include hφ hj in
theorem ta_H_abs (y : 𝒳 × Run1 T) : |ta_H j φ y| ≤ ta_B T j := by
  have h1 : φ.f y.1 (Aug.run T y.2) ∈ Set.Icc (0:ℝ) 1 := hφ _
  have h2 := ta_pen_abs T (φ.u y.1) (fun e => hφ _) y.2
  have h3 : ∑ e, φ.u y.1 e ≤ Fintype.card (TaEnt T) := by
    calc _ ≤ ∑ _e : TaEnt T, (1:ℝ) := Finset.sum_le_sum fun e _ => (hφ (y.1, Sum.inr e)).2
      _ = _ := by simp
  have h4 := abs_le.1 (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 3)))
  have h5 := mul_le_mul_of_nonneg_left h4.1 hj.le
  have h6 := mul_le_mul_of_nonneg_left h4.2 hj.le
  unfold ta_H ta_B
  exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩

include mφ hφ hj in

theorem ta_H_mean {N : ℕ} (hN : 1 ≤ N) (hT : ∀ w, steps T w ≤ N) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (q : Dyn 𝒳 T)
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    Integrable (fun y : 𝒳 × (Run1 T × Bool) => ta_H j φ (y.1, y.2.1) - j * N * (y.2.2.toNat : ℝ)) (tallyLaw N μ p π q) ∧
      ∫ y : 𝒳 × (Run1 T × Bool), (ta_H j φ (y.1, y.2.1) - j * N * (y.2.2.toNat : ℝ)) ∂(tallyLaw N μ p π q) =
        ∫ x, ta_R j p π q φ x ∂μ := by
  have := ta_prob hN hT p π q μ
  have m1 : Measurable fun y : 𝒳 × (Run1 T × Bool) => ta_H j φ (y.1, y.2.1) - j * N * (y.2.2.toNat : ℝ) :=
    ((ta_H_meas mφ j).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (((measurable_from_top (f := fun b : Bool => (b.toNat : ℝ))).comp (measurable_snd.comp measurable_snd)).const_mul _)
  have b1 : ∀ y : 𝒳 × (Run1 T × Bool), |ta_H j φ (y.1, y.2.1) - j * N * (y.2.2.toNat : ℝ)| ≤ ta_B T j + j * N := fun y => by
    refine (abs_sub _ _).trans (add_le_add (ta_H_abs hφ hj _) ?_)
    have n0 : (0:ℝ) ≤ j * N := by positivity
    rw [abs_mul, abs_of_nonneg n0]
    refine mul_le_of_le_one_right n0 ?_
    cases y.2.2 <;> simp
  refine ⟨Integrable.of_bound m1.aestronglyMeasurable _ (.of_forall b1), ?_⟩
  rw [ta_integral hN hT p π q μ m1 b1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact ta_point hN p π q x (φ.f x) (φ.u x) j
end

theorem ta_int3 {S : Type*} [MeasurableSpace S] {m : Measure S} [IsProbabilityMeasure m] {a b : S → ℝ}
    (ia : Integrable a m) (ib : Integrable b m) (c : ℝ) : ∫ s, (a s - b s - c) ∂m = ∫ s, a s ∂m - ∫ s, b s ∂m - c := by
  have h1 : ∫ s, (a s - b s - c) ∂m = ∫ s, (a s - b s) ∂m - ∫ _s, c ∂m := integral_sub (ia.sub ib) (integrable_const c)
  rw [h1, integral_sub ia ib]; simp

theorem ta_c_tendsto (T : Tree) (N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ta_c T N ((n:ℝ) + 1) < ε := by
  have h1 : Tendsto (fun n : ℕ => (2:ℝ) ^ N / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 := (h1.sqrt).const_mul (Fintype.card (Path T) : ℝ)
  rw [Real.sqrt_zero, mul_zero] at h2
  exact (h2.eventually (gt_mem_nhds hε)).exists

theorem theorem12 : Theorem12 := by
  intro 𝒳 _ _ T N hN hT
  obtain ⟨φ, mφ, bφ, dφ⟩ := exists_library (𝒳 × (Path T ⊕ TaEnt T))
  let j : ℕ → ℝ := fun i => (i.unpair.1 : ℝ) + 1
  have hj : ∀ i, 0 < j i := fun i => by positivity
  have bit1 : ∀ (i : ℕ) (b : Bool), |j i * N * (b.toNat : ℝ)| ≤ j i * N := fun i b => by
    have n0 : (0:ℝ) ≤ j i * N := mul_nonneg (hj i).le (Nat.cast_nonneg _)
    rw [abs_mul, abs_of_nonneg n0]
    refine mul_le_of_le_one_right n0 ?_
    cases b <;> simp
  have c0 : ∀ i, 0 ≤ ta_c T N (j i) := fun i => by unfold ta_c; positivity
  have B0 : ∀ i, 0 < ta_B T (j i) + Fintype.card (Path T) + ta_c T N (j i) + j i * N := fun i => by
    have h1 := hj i; have h2 := c0 i
    unfold ta_B; positivity
  have bound : ∀ i (y : 𝒳 × Run1 T) (x : 𝒳) (b : Bool),
      |ta_H (j i) (φ i.unpair.2) y - ta_Q (φ i.unpair.2) x - ta_c T N (j i) - j i * N * (b.toNat : ℝ)| ≤
        ta_B T (j i) + Fintype.card (Path T) + ta_c T N (j i) + j i * N := fun i y x b => by
    have h1 := abs_le.1 (ta_H_abs (bφ i.unpair.2) (hj i) y)
    have h2 := abs_le.1 (ta_Q_abs (bφ i.unpair.2) x)
    have h3 := abs_le.1 (bit1 i b)
    have h4 := c0 i
    exact abs_le.2 ⟨by linarith, by linarith⟩

  have pick : ∀ (μ ν : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (p : Dyn 𝒳 T) (π : Pol 𝒳 T)
      (q : Dyn 𝒳 T), ∀ ε > 0, ∃ i, tv (law μ p π) (law ν q π) - ε <
        ∫ x, ta_R (j i) p π q (φ i.unpair.2) x ∂μ - ∫ x, ta_Q (φ i.unpair.2) x ∂ν - ta_c T N (j i) := by
    intro μ ν _ _ p π q ε hε
    obtain ⟨n, hn⟩ := ta_c_tendsto T N (half_pos hε)
    obtain ⟨m, v, hm, mv, hv, h⟩ := ta_tight (j := (n:ℝ) + 1) (by positivity) μ ν p π q
    obtain ⟨i, hi⟩ := dφ m v mv hv (ε/2) (half_pos hε)
    refine ⟨Nat.pair n i, ?_⟩
    simp only [j, Nat.unpair_pair]
    linarith [h (φ i) (mφ i) (bφ i)]
  constructor
  · have mean : ∀ (θ : Dyn 𝒳 T × World 𝒳 T) i, ∫ s : 𝒳 × (Run1 T × Bool),
        ((ta_H (j i) (φ i.unpair.2) (s.1, s.2.1) - ta_Q (φ i.unpair.2) s.1 - ta_c T N (j i)) -
          j i * N * (s.2.2.toNat : ℝ)) ∂(tallyLaw N θ.2.1.1 θ.2.2.1 θ.2.2.2 θ.1) =
        ∫ x, ta_R (j i) θ.2.2.1 θ.2.2.2 θ.1 (φ i.unpair.2) x ∂θ.2.1.1 - ∫ x, ta_Q (φ i.unpair.2) x ∂θ.2.1.1 -
          ta_c T N (j i) := by
      rintro ⟨q, ⟨μ, hμ⟩, p, π⟩ i
      have := ta_prob hN hT p π q μ
      obtain ⟨i1, e1⟩ := ta_H_mean (mφ i.unpair.2) (bφ i.unpair.2) (hj i) hN hT p π q μ
      have mQ := ta_Q_meas (mφ i.unpair.2)
      have e2 := ta_integral_start hN hT p π q μ mQ (ta_Q_abs (bφ i.unpair.2))
      have i2 : Integrable (fun y : 𝒳 × (Run1 T × Bool) => ta_Q (φ i.unpair.2) y.1) (tallyLaw N μ p π q) :=
        Integrable.of_bound (mQ.comp measurable_fst).aestronglyMeasurable _ (.of_forall fun y => ta_Q_abs (bφ i.unpair.2) y.1)
      have e : ∀ s : 𝒳 × (Run1 T × Bool), (ta_H (j i) (φ i.unpair.2) (s.1, s.2.1) - ta_Q (φ i.unpair.2) s.1 - ta_c T N (j i)) -
          j i * N * (s.2.2.toNat : ℝ) = ((ta_H (j i) (φ i.unpair.2) (s.1, s.2.1) - j i * N * (s.2.2.toNat : ℝ)) -
            ta_Q (φ i.unpair.2) s.1) - ta_c T N (j i) := fun s => by ring
      simp only [e]
      refine (ta_int3 i1 i2 _).trans ?_
      rw [e1, e2]
    refine ta_tally (fun θ => ?_) (fun θ => tv_nonneg _ _) (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd)
      (g := fun i r => ta_H (j i) (φ i.unpair.2) r - ta_Q (φ i.unpair.2) r.1 - ta_c T N (j i))
      (fun i => ((ta_H_meas (mφ _) _).sub ((ta_Q_meas (mφ _)).comp measurable_fst)).sub_const _)
      (κ := fun i => j i * N) (c := fun i => ta_B T (j i) + Fintype.card (Path T) + ta_c T N (j i) + j i * N)
      B0 (fun i s => bound i (s.1, s.2.1) s.1 s.2.2) (fun θ i => ?_) (fun θ ε hε => ?_)
    · have := θ.2.1.2
      exact ta_prob hN hT _ _ _ _
    · have := θ.2.1.2
      exact (mean θ i).le.trans (ta_valid (mφ _) (bφ _) hT (hj i) θ.2.1.1 θ.2.1.1 θ.2.2.1 θ.2.2.2 θ.1)
    · have := θ.2.1.2
      obtain ⟨i, hi⟩ := pick θ.2.1.1 θ.2.1.1 θ.2.2.1 θ.2.2.2 θ.1 ε hε
      exact ⟨i, lt_of_lt_of_eq hi (mean θ i).symm⟩
  · have mean : ∀ (θ : {ν : Measure 𝒳 // IsProbabilityMeasure ν} × Dyn 𝒳 T × World 𝒳 T) i,
        ∫ s : (𝒳 × (Run1 T × Bool)) × 𝒳,
        ((ta_H (j i) (φ i.unpair.2) (s.1.1, s.1.2.1) - ta_Q (φ i.unpair.2) s.2 - ta_c T N (j i)) -
          j i * N * (s.1.2.2.toNat : ℝ)) ∂((tallyLaw N θ.2.2.1.1 θ.2.2.2.1 θ.2.2.2.2 θ.2.1).prod θ.1.1) =
        ∫ x, ta_R (j i) θ.2.2.2.1 θ.2.2.2.2 θ.2.1 (φ i.unpair.2) x ∂θ.2.2.1.1 - ∫ x, ta_Q (φ i.unpair.2) x ∂θ.1.1 -
          ta_c T N (j i) := by
      rintro ⟨⟨ν, hν⟩, q, ⟨μ, hμ⟩, p, π⟩ i
      have := ta_prob hN hT p π q μ
      obtain ⟨i1, e1⟩ := ta_H_mean (mφ i.unpair.2) (bφ i.unpair.2) (hj i) hN hT p π q μ
      have i2 := ta_Q_int (mφ i.unpair.2) (bφ i.unpair.2) ν
      have e : ∀ s : (𝒳 × (Run1 T × Bool)) × 𝒳, (ta_H (j i) (φ i.unpair.2) (s.1.1, s.1.2.1) - ta_Q (φ i.unpair.2) s.2 - ta_c T N (j i)) -
          j i * N * (s.1.2.2.toNat : ℝ) = ((ta_H (j i) (φ i.unpair.2) (s.1.1, s.1.2.1) - j i * N * (s.1.2.2.toNat : ℝ)) -
            ta_Q (φ i.unpair.2) s.2) - ta_c T N (j i) := fun s => by ring
      simp only [e]
      have k1 := i1.comp_fst ν
      have k2 := i2.comp_snd (tallyLaw N μ p π q)
      refine (ta_int3 k1 k2 _).trans ?_
      rw [integral_fun_fst (fun y : 𝒳 × (Run1 T × Bool) => ta_H (j i) (φ i.unpair.2) (y.1, y.2.1) - j i * N * (y.2.2.toNat : ℝ)),
        integral_fun_snd, e1]
      simp
    refine ta_tally (fun θ => ?_) (fun θ => tv_nonneg _ _)
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
      (g := fun i r => ta_H (j i) (φ i.unpair.2) r.1 - ta_Q (φ i.unpair.2) r.2 - ta_c T N (j i))
      (fun i => (((ta_H_meas (mφ _) _).comp measurable_fst).sub ((ta_Q_meas (mφ _)).comp measurable_snd)).sub_const _)
      (κ := fun i => j i * N) (c := fun i => ta_B T (j i) + Fintype.card (Path T) + ta_c T N (j i) + j i * N)
      B0 (fun i s => bound i (s.1.1, s.1.2.1) s.2 s.1.2.2) (fun θ i => ?_) (fun θ ε hε => ?_)
    · have := θ.1.2; have := θ.2.2.1.2
      have := ta_prob hN hT θ.2.2.2.1 θ.2.2.2.2 θ.2.1 θ.2.2.1.1
      infer_instance
    · have := θ.1.2; have := θ.2.2.1.2
      exact (mean θ i).le.trans (ta_valid (mφ _) (bφ _) hT (hj i) θ.2.2.1.1 θ.1.1 θ.2.2.2.1 θ.2.2.2.2 θ.2.1)
    · have := θ.1.2; have := θ.2.2.1.2
      obtain ⟨i, hi⟩ := pick θ.2.2.1.1 θ.1.1 θ.2.2.2.1 θ.2.2.2.2 θ.2.1 ε hε
      exact ⟨i, lt_of_lt_of_eq hi (mean θ i).symm⟩

end Full
