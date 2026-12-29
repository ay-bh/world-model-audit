import Full.Attain
import Full.Grid
import Full.Cheb
import Full.Basic

/-! Coverage and power of the one-bit audit with the pilot estimates held fixed. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

-- Algorithm 1 uses the tuple ((payoff F, fitted action product G), (offset c, bound b)).
abbrev Par (T : Tree) := ((Path T → ℝ) × (Path T → ℝ)) × (ℝ × ℝ)

def sS (m : ℕ) (θ : Par T) (y : 𝒳 × Path T) : ℝ := θ.1.1 y.2 * (θ.1.2 y.2 / up m (θ.1.2 y.2))

def sZ (m : ℕ) (θ : Par T) (j : ℕ) (χ : Bool) (y : 𝒳 × Path T) : ℝ := θ.1.1 y.2 * (m * chg m (θ.1.2 y.2) j χ)

section
variable {ι : Type} [Fintype ι] {m : ℕ}

def rep (α : ℝ) (J : Fin m → ι) (θ : Par T) (y : ι → 𝒳 × Path T) (χ : Fin m → Bool) : ℝ :=
  max 0 ((∑ i, sS m θ (y i)) / Fintype.card ι - θ.2.2 * Real.sqrt (1 / (α / 2 * Fintype.card ι)) - θ.2.1
    - (2 * ∑ j : Fin m, sZ m θ j (χ j) (y (J j)) + 4 * θ.2.2 / (α / 2)) / m)

end

theorem up_meas (m : ℕ) : Measurable (up m) := by
  have : Measurable fun d : ℝ => ((⌈(m:ℝ) * d⌉₊ : ℕ) : ℝ) :=
    measurable_from_nat.comp (Nat.measurable_ceil.comp (measurable_const.mul measurable_id))
  exact this.div_const _

theorem chg_meas (m j : ℕ) : Measurable fun q : ℝ × Bool => chg m q.1 j q.2 := by
  unfold chg
  refine Measurable.ite ?_ (measurable_fst.mul_const _) measurable_const
  exact (measurable_snd (measurableSet_singleton true)).inter (measurableSet_le measurable_fst measurable_const)

theorem at_path (T : Tree) : Measurable fun q : (Path T → ℝ) × Path T => q.1 q.2 :=
  measurable_from_prod_countable_left fun w => measurable_pi_apply w

theorem sS_meas (m : ℕ) : Measurable fun q : Par T × (𝒳 × Path T) => sS m q.1 q.2 := by
  have hF : Measurable fun q : Par T × (𝒳 × Path T) => q.1.1.1 q.2.2 :=
    (at_path T).comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd))
  have hG : Measurable fun q : Par T × (𝒳 × Path T) => q.1.1.2 q.2.2 :=
    (at_path T).comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd))
  exact hF.mul (hG.div ((up_meas m).comp hG))

theorem sZ_meas (m j : ℕ) : Measurable fun q : (Par T × (𝒳 × Path T)) × Bool => sZ m q.1.1 j q.2 q.1.2 := by
  have hF : Measurable fun q : (Par T × (𝒳 × Path T)) × Bool => q.1.1.1.1 q.1.2.2 :=
    (at_path T).comp ((measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hG : Measurable fun q : (Par T × (𝒳 × Path T)) × Bool => q.1.1.1.2 q.1.2.2 :=
    (at_path T).comp ((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  exact hF.mul (((chg_meas m j).comp (hG.prodMk measurable_snd)).const_mul _)

section
variable {ι : Type} [Fintype ι] {m : ℕ}

abbrev Inp (𝒳 : Type) (T : Tree) (ι : Type) (m : ℕ) := (Par T × (ι → 𝒳 × Path T)) × (Fin m → Bool)

theorem rep_meas1 (i : ι) : Measurable fun q : Inp 𝒳 T ι m => sS m q.1.1 (q.1.2 i) := by
  have h1 : Measurable fun q : Inp 𝒳 T ι m => q.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun q : Inp 𝒳 T ι m => q.1.2 i := (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  have h := (sS_meas (𝒳 := 𝒳) (T := T) m).comp (h1.prodMk h2)
  exact h

theorem rep_meas2 (J : Fin m → ι) (j : Fin m) : Measurable fun q : Inp 𝒳 T ι m => sZ m q.1.1 j (q.2 j) (q.1.2 (J j)) := by
  have h1 : Measurable fun q : Inp 𝒳 T ι m => q.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun q : Inp 𝒳 T ι m => q.1.2 (J j) := (measurable_pi_apply (J j)).comp (measurable_snd.comp measurable_fst)
  have h3 : Measurable fun q : Inp 𝒳 T ι m => q.2 j := (measurable_pi_apply j).comp measurable_snd
  have h := (sZ_meas (𝒳 := 𝒳) (T := T) m j).comp ((h1.prodMk h2).prodMk h3)
  exact h

theorem rep_meas (α : ℝ) (J : Fin m → ι) : Measurable fun q : Inp 𝒳 T ι m => rep α J q.1.1 q.1.2 q.2 := by
  have m1 : Measurable fun q : Inp 𝒳 T ι m => ∑ i, sS m q.1.1 (q.1.2 i) := Finset.measurable_fun_sum _ fun i _ => rep_meas1 i
  have m2 : Measurable fun q : Inp 𝒳 T ι m => ∑ j : Fin m, sZ m q.1.1 j (q.2 j) (q.1.2 (J j)) :=
    Finset.measurable_fun_sum _ fun j _ => rep_meas2 J j
  have mc : Measurable fun q : Inp 𝒳 T ι m => q.1.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have mb : Measurable fun q : Inp 𝒳 T ι m => q.1.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  unfold rep
  exact measurable_const.max ((((m1.div_const _).sub (mb.mul_const _)).sub mc).sub
    (((m2.const_mul 2).add ((mb.const_mul 4).div_const _)).div_const _))

end

structure ValidFor (W : Target 𝒳 T) (θ : Par T) : Prop where
  b0 : 0 < θ.2.2
  G0 : ∀ w, 0 < θ.1.2 w
  G1 : ∀ w, θ.1.2 w ≤ 1
  F0 : ∀ w, 0 ≤ θ.1.1 w
  FG : ∀ w, θ.1.1 w ≤ θ.2.2 * θ.1.2 w
  ineq : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (M : 𝒳 → Path T → ℝ),
    (∀ w, Measurable fun x => M x w) →
    (∀ x w, 0 ≤ M x w ∧ M x w ≤ fac true T (π.tab x) w ∧ M x w ≤ θ.1.2 w) →
      ∫ x, ∑ w, fac false T (p.tab x) w * (θ.1.1 w * M x w) ∂μ - θ.2.1 ≤ W μ p π

namespace ValidFor
variable {W : Target 𝒳 T} {θ : Par T} (h : ValidFor W θ)
include h

theorem Fb (w : Path T) : θ.1.1 w ≤ θ.2.2 :=
  (h.FG w).trans (mul_le_of_le_one_right h.b0.le (h.G1 w))

theorem sS_nonneg {m : ℕ} (hm : 0 < m) (y : 𝒳 × Path T) : 0 ≤ sS m θ y :=
  mul_nonneg (h.F0 _) (ratio_unit hm (h.G0 _)).1
theorem sS_le {m : ℕ} (hm : 0 < m) (y : 𝒳 × Path T) : sS m θ y ≤ θ.2.2 :=
  (mul_le_of_le_one_right (h.F0 _) (ratio_unit hm (h.G0 _)).2).trans (h.Fb _)
theorem sZ_nonneg (m : ℕ) (j : ℕ) (χ : Bool) (y : 𝒳 × Path T) : 0 ≤ sZ m θ j χ y :=
  mul_nonneg (h.F0 _) (mul_nonneg (Nat.cast_nonneg _) (chg_nonneg m (h.G0 _) _ _))
theorem sZ_le {m : ℕ} (hm : 0 < m) (j : ℕ) (χ : Bool) (y : 𝒳 × Path T) : sZ m θ j χ y ≤ θ.2.2 := by
  have c0 : 0 ≤ (m:ℝ) * chg m (θ.1.2 y.2) j χ := mul_nonneg (Nat.cast_nonneg _) (chg_nonneg m (h.G0 _) _ _)
  calc sZ m θ j χ y ≤ (θ.2.2 * θ.1.2 y.2) * (m * chg m (θ.1.2 y.2) j χ) := mul_le_mul_of_nonneg_right (h.FG _) c0
    _ = θ.2.2 * (m * chg m (θ.1.2 y.2) j χ * θ.1.2 y.2) := by ring
    _ ≤ θ.2.2 := mul_le_of_le_one_right h.b0.le (chg_le hm (h.G0 _) _ _)

end ValidFor

def tZ (m : ℕ) (θ : Par T) (π : Pol 𝒳 T) (j : ℕ) (y : 𝒳 × Path T) : ℝ := sZ m θ j (bit π (j / m) y) y

theorem bit_meas (π : Pol 𝒳 T) (t : ℝ) : Measurable (bit π t) := by
  have mD : Measurable fun y : 𝒳 × Path T => fac true T (π.tab y.1) y.2 :=
    meas_uncurry (f := fun x w => fac true T (π.tab x) w) fun w => (fac_meas true T w).comp π.meas
  have ms : MeasurableSet {y : 𝒳 × Path T | t < fac true T (π.tab y.1) y.2} := measurableSet_lt measurable_const mD
  unfold bit
  exact measurable_to_bool (by
    have : (fun y : 𝒳 × Path T => decide (t < fac true T (π.tab y.1) y.2)) ⁻¹' {true} = {y | t < fac true T (π.tab y.1) y.2} := by
      ext y; simp
    rw [this]; exact ms)

theorem tZ_meas (m : ℕ) (θ : Par T) (π : Pol 𝒳 T) (j : ℕ) : Measurable (tZ m θ π j) := by
  have h1 : Measurable fun y : 𝒳 × Path T => (θ, y) := measurable_const.prodMk measurable_id
  have h := (sZ_meas (𝒳 := 𝒳) (T := T) m j).comp (h1.prodMk (bit_meas π (j / m)))
  exact h

theorem sS_meas' (m : ℕ) (θ : Par T) : Measurable (sS (𝒳 := 𝒳) m θ) := by
  have h1 : Measurable fun y : 𝒳 × Path T => (θ, y) := measurable_const.prodMk measurable_id
  have h := (sS_meas (𝒳 := 𝒳) (T := T) m).comp h1
  exact h

theorem ValidFor.tZ_nonneg {W : Target 𝒳 T} {θ : Par T} (h : ValidFor W θ) (m : ℕ) (π : Pol 𝒳 T) (j : ℕ) (y : 𝒳 × Path T) :
    0 ≤ tZ m θ π j y := h.sZ_nonneg m _ _ y
theorem ValidFor.tZ_le {W : Target 𝒳 T} {θ : Par T} (h : ValidFor W θ) {m : ℕ} (hm : 0 < m) (π : Pol 𝒳 T) (j : ℕ)
    (y : 𝒳 × Path T) : tZ m θ π j y ≤ θ.2.2 := h.sZ_le hm _ _ y
theorem ValidFor.tZ_int {W : Target 𝒳 T} {θ : Par T} (h : ValidFor W θ) {m : ℕ} (hm : 0 < m) (π : Pol 𝒳 T) (j : ℕ)
    (P : Measure (𝒳 × Path T)) [IsFiniteMeasure P] : Integrable (tZ m θ π j) P :=
  Integrable.of_bound (tZ_meas m θ π j).aestronglyMeasurable θ.2.2
    (.of_forall fun y => by rw [Real.norm_of_nonneg (h.tZ_nonneg m π j y)]; exact h.tZ_le hm π j y)

def corr (m : ℕ) (θ : Par T) (π : Pol 𝒳 T) (y : 𝒳 × Path T) : ℝ :=
  θ.1.1 y.2 * (θ.1.2 y.2 / max (up m (fac true T (π.tab y.1) y.2)) (up m (θ.1.2 y.2)))

theorem corr_eq {W : Target 𝒳 T} {θ : Par T} (h : ValidFor W θ) {m : ℕ} (hm : 0 < m) (π : Pol 𝒳 T) (y : 𝒳 × Path T) :
    sS m θ y - (∑ j : Fin m, tZ m θ π j y) / m = corr m θ π y := by
  have m0 : (0:ℝ) < m := Nat.cast_pos.2 hm
  have h1 := grid_eq hm (h.G0 y.2) (fac_le_one true T _ (π.rows y.1) y.2)
  have h2 : (∑ j : Fin m, tZ m θ π j y) / m = θ.1.1 y.2 *
      ∑ i ∈ Finset.range m, chg m (θ.1.2 y.2) i (decide ((i:ℝ) / m < fac true T (π.tab y.1) y.2)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => chg m (θ.1.2 y.2) i (decide ((i:ℝ) / m < fac true T (π.tab y.1) y.2))) m,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold tZ sZ bit; field_simp
  rw [h2]; unfold corr; rw [← h1]; unfold sS; ring

theorem corr_meas (m : ℕ) (θ : Par T) (π : Pol 𝒳 T) : Measurable (corr m θ π) := by
  have mD : Measurable fun y : 𝒳 × Path T => fac true T (π.tab y.1) y.2 :=
    meas_uncurry (f := fun x w => fac true T (π.tab x) w) fun w => (fac_meas true T w).comp π.meas
  have hF : Measurable fun y : 𝒳 × Path T => θ.1.1 y.2 := (measurable_of_countable θ.1.1).comp measurable_snd
  have hG : Measurable fun y : 𝒳 × Path T => θ.1.2 y.2 := (measurable_of_countable θ.1.2).comp measurable_snd
  have h1 : Measurable fun y : 𝒳 × Path T => up m (fac true T (π.tab y.1) y.2) := (up_meas m).comp mD
  have h2 : Measurable fun y : 𝒳 × Path T => up m (θ.1.2 y.2) := (up_meas m).comp hG
  exact hF.mul (hG.div (h1.max h2))

theorem corr_abs {W : Target 𝒳 T} {θ : Par T} (h : ValidFor W θ) {m : ℕ} (hm : 0 < m) (π : Pol 𝒳 T) (y : 𝒳 × Path T) :
    |corr m θ π y| ≤ θ.2.2 := by
  have w0 := up_pos hm (h.G0 y.2)
  have w1 : 0 < max (up m (fac true T (π.tab y.1) y.2)) (up m (θ.1.2 y.2)) := lt_max_of_lt_right w0
  unfold corr
  rw [abs_of_nonneg (mul_nonneg (h.F0 _) (div_nonneg (h.G0 _).le w1.le))]
  refine (mul_le_of_le_one_right (h.F0 _) ?_).trans (h.Fb _)
  exact (div_le_one w1).2 ((le_up hm _).trans (le_max_right _ _))

def mS (m : ℕ) (θ : Par T) (P : Measure (𝒳 × Path T)) : ℝ := ∫ y, sS m θ y ∂P

def mZ (m : ℕ) (θ : Par T) (π : Pol 𝒳 T) (P : Measure (𝒳 × Path T)) : ℝ := ∑ j : Fin m, ∫ y, tZ m θ π j y ∂P

theorem corrected_le {W : Target 𝒳 T} {θ : Par T} (h : ValidFor W θ) {m : ℕ} (hm : 0 < m) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (p : Dyn 𝒳 T) (π : Pol 𝒳 T) : mS m θ (law μ p π) - mZ m θ π (law μ p π) / m - θ.2.1 ≤ W μ p π := by
  have iS : Integrable (sS m θ) (law μ p π) := Integrable.of_bound (sS_meas' m θ).aestronglyMeasurable θ.2.2
    (.of_forall fun y => by rw [Real.norm_of_nonneg (h.sS_nonneg hm y)]; exact h.sS_le hm y)
  have iZ : ∀ j : Fin m, Integrable (tZ m θ π j) (law μ p π) := fun j => h.tZ_int hm π j _
  have mM : ∀ w, Measurable fun x => fac true T (π.tab x) w * (θ.1.2 w / max (up m (fac true T (π.tab x) w)) (up m (θ.1.2 w))) := fun w => by
    have mD : Measurable fun x => fac true T (π.tab x) w := (fac_meas true T w).comp π.meas
    have mU : Measurable fun x => up m (fac true T (π.tab x) w) := (up_meas m).comp mD
    exact mD.mul ((mU.max measurable_const).const_div _)
  refine le_trans (le_of_eq ?_) (h.ineq μ p π _ mM fun x w => weight_le hm (h.G0 w) (fac_nonneg true T _ (π.rows x) w))
  congr 1
  have e1 : mZ m θ π (law μ p π) / m = ∫ y, (∑ j : Fin m, tZ m θ π j y) / m ∂(law μ p π) := by
    unfold mZ
    rw [integral_div, integral_finsetSum (f := fun (j : Fin m) y => tZ m θ π j y) _ fun j _ => iZ j]
  have iZs : Integrable (fun y => (∑ j : Fin m, tZ m θ π j y) / m) (law μ p π) :=
    (integrable_finsetSum _ fun j _ => iZ j).div_const _
  have e2 : mS m θ (law μ p π) - mZ m θ π (law μ p π) / m = ∫ y, corr m θ π y ∂(law μ p π) := by
    rw [e1]; unfold mS
    rw [← integral_sub iS iZs]
    exact integral_congr_ae (.of_forall fun y => corr_eq h hm π y)
  rw [e2, int_law μ p π (corr_meas m θ π) (corr_abs h hm π)]
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun w _ => ?_)
  unfold corr mass; ring

section
variable {ι : Type} [Fintype ι] {m : ℕ}

open Classical in

def pl (θ : Par T) (π : Pol 𝒳 T) (J : Fin m → ι) (i : ι) (y : 𝒳 × Path T) : ℝ :=
  ∑ j : Fin m, if J j = i then tZ m θ π j y else 0

theorem pl_sum (θ : Par T) (π : Pol 𝒳 T) (J : Fin m → ι) (y : ι → 𝒳 × Path T) :
    ∑ i, pl θ π J i (y i) = ∑ j : Fin m, tZ m θ π j (y (J j)) := by
  classical
  unfold pl
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq]; simp

theorem pl_meas (θ : Par T) (π : Pol 𝒳 T) (J : Fin m → ι) (i : ι) : Measurable (pl θ π J i) := by
  classical
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  by_cases h : J j = i
  · simp only [h, ite_true]; exact tZ_meas m θ π j
  · simp only [h, ite_false]; exact measurable_const

variable {W : Target 𝒳 T} {θ : Par T} (h : ValidFor W θ)
include h

theorem pl_nonneg (π : Pol 𝒳 T) (J : Fin m → ι) (i : ι) (y : 𝒳 × Path T) : 0 ≤ pl θ π J i y := by
  classical
  exact Finset.sum_nonneg fun j _ => by split_ifs; exacts [h.tZ_nonneg m π _ y, le_rfl]

theorem pl_le (hm : 0 < m) (π : Pol 𝒳 T) {J : Fin m → ι} (hJ : Function.Injective J) (i : ι) (y : 𝒳 × Path T) :
    pl θ π J i y ≤ θ.2.2 := by
  classical
  unfold pl
  by_cases hi : ∃ j, J j = i
  · obtain ⟨j, hj⟩ := hi
    rw [Finset.sum_eq_single j (fun j' _ hj' => by
      have : ¬ J j' = i := fun e => hj' (hJ (e.trans hj.symm))
      simp only [this, ite_false]) (fun hn => absurd (Finset.mem_univ j) hn)]
    simp only [hj, ite_true]; exact h.tZ_le hm π _ y
  · push Not at hi
    rw [Finset.sum_eq_zero fun j _ => by simp only [hi j, ite_false]]; exact h.b0.le

theorem pl_mean (hm : 0 < m) (π : Pol 𝒳 T) (J : Fin m → ι) (P : Measure (𝒳 × Path T)) [IsProbabilityMeasure P] :
    ∑ i, ∫ y, pl θ π J i y ∂P = mZ m θ π P := by
  classical
  have iZ : ∀ j : Fin m, ∀ i, Integrable (fun y => if J j = i then tZ m θ π j y else 0) P := fun j i => by
    by_cases hi : J j = i
    · simp only [hi, ite_true]; exact h.tZ_int hm π j P
    · simp only [hi, ite_false]; exact integrable_zero _ _ _
  unfold pl mZ
  have e : ∀ i, ∫ y, (∑ j : Fin m, if J j = i then tZ m θ π j y else 0) ∂P = ∑ j : Fin m, if J j = i then ∫ y, tZ m θ π j y ∂P else 0 := fun i => by
    rw [integral_finsetSum (f := fun (j : Fin m) y => if J j = i then tZ m θ π j y else 0) _ fun j _ => iZ j i]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : J j = i
    · simp only [hi, ite_true]
    · simp only [hi, ite_false, integral_zero]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq]; simp

theorem core_honest [Nonempty ι] (hm : 0 < m) {J : Fin m → ι} (hJ : Function.Injective J) (W0 : ∀ μ p π, 0 ≤ W μ p π) {α : ℝ}
    (hα : 0 < α) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    (Measure.pi fun _ : ι => law μ p π) {y | W μ p π < rep α J θ y fun j => bit π (j / m) (y (J j))} ≤ ENNReal.ofReal α := by
  have m0 : (0:ℝ) < m := Nat.cast_pos.2 hm
  have h1 := cheb_avg (ι := ι) (law μ p π) (sS_meas' m θ) h.b0
    (fun y => by rw [abs_of_nonneg (h.sS_nonneg hm y)]; exact h.sS_le hm y) (half_pos hα)
  have h2 := cheb_upper (ι := ι) (law μ p π) (g := pl θ π J) (pl_meas θ π J) h.b0 (pl_nonneg h π J) (pl_le h hm π hJ) (half_pos hα)
  have e : ENNReal.ofReal α = ENNReal.ofReal (α/2) + ENNReal.ofReal (α/2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [e]
  refine (measure_mono fun y hy => ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
  by_contra hc
  have hc' := (not_or.1 hc)
  have c1 : ¬ θ.2.2 * Real.sqrt (1 / (α / 2 * Fintype.card ι)) ≤ |(∑ i, sS m θ (y i)) / Fintype.card ι - mS m θ (law μ p π)| := hc'.1
  have c2 : ¬ 2 * ∑ i, pl θ π J i (y i) + 4 * θ.2.2 / (α / 2) < ∑ i, ∫ y, pl θ π J i y ∂(law μ p π) := hc'.2
  rw [pl_sum, pl_mean h hm] at c2
  push Not at c1 c2
  have c3 := (abs_lt.1 c1).2
  have key := corrected_le h hm μ p π
  have hy' : W μ p π < rep α J θ y fun j => bit π (j / m) (y (J j)) := hy
  refine absurd hy' (not_lt.2 ?_)
  unfold rep
  refine max_le (W0 _ _ _) (le_trans ?_ key)
  have c4 : mZ m θ π (law μ p π) / m ≤ (2 * ∑ j : Fin m, sZ m θ j (bit π (j / m) (y (J j))) (y (J j)) + 4 * θ.2.2 / (α / 2)) / m :=
    div_le_div_of_nonneg_right c2 m0.le
  linarith

theorem core_power [Nonempty ι] (hm : 0 < m) {J : Fin m → ι} (hJ : Function.Injective J) {α δ : ℝ} (hδ : 0 < δ)
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    (Measure.pi fun _ : ι => law μ p π) {y | rep α J θ y (fun j => bit π (j / m) (y (J j))) <
      mS m θ (law μ p π) - θ.2.1 - θ.2.2 * Real.sqrt (1 / (α / 2 * Fintype.card ι)) - θ.2.2 * Real.sqrt (1 / (δ / 2 * Fintype.card ι))
        - (2 * (mZ m θ π (law μ p π) / (δ / 2)) + 4 * θ.2.2 / (α / 2)) / m} ≤ ENNReal.ofReal δ := by
  have m0 : (0:ℝ) < m := Nat.cast_pos.2 hm
  have h1 := cheb_avg (ι := ι) (law μ p π) (sS_meas' m θ) h.b0
    (fun y => by rw [abs_of_nonneg (h.sS_nonneg hm y)]; exact h.sS_le hm y) (half_pos hδ)
  have h2 := markov_sum (ι := ι) (law μ p π) (g := pl θ π J) (pl_meas θ π J) (pl_nonneg h π J) (pl_le h hm π hJ) (half_pos hδ)
  have e : ENNReal.ofReal δ = ENNReal.ofReal (δ/2) + ENNReal.ofReal (δ/2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [e]
  refine (measure_mono fun y hy => ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
  by_contra hc
  have hc' := (not_or.1 hc)
  have c1 : ¬ θ.2.2 * Real.sqrt (1 / (δ / 2 * Fintype.card ι)) ≤ |(∑ i, sS m θ (y i)) / Fintype.card ι - mS m θ (law μ p π)| := hc'.1
  have c2 : ¬ (∑ i, ∫ y, pl θ π J i y ∂(law μ p π)) / (δ / 2) < ∑ i, pl θ π J i (y i) := hc'.2
  rw [pl_sum, pl_mean h hm] at c2
  push Not at c1 c2
  have c3 := (abs_lt.1 c1).1
  have hy' : rep α J θ y (fun j => bit π (j / m) (y (J j))) < mS m θ (law μ p π) - θ.2.1
      - θ.2.2 * Real.sqrt (1 / (α / 2 * Fintype.card ι)) - θ.2.2 * Real.sqrt (1 / (δ / 2 * Fintype.card ι))
        - (2 * (mZ m θ π (law μ p π) / (δ / 2)) + 4 * θ.2.2 / (α / 2)) / m := hy
  refine absurd hy' (not_lt.2 ?_)
  unfold rep
  refine le_trans ?_ (le_max_right _ _)
  have c4 : (2 * ∑ j : Fin m, sZ m θ j (bit π (j / m) (y (J j))) (y (J j)) + 4 * θ.2.2 / (α / 2)) / m
      ≤ (2 * (mZ m θ π (law μ p π) / (δ / 2)) + 4 * θ.2.2 / (α / 2)) / m := by
    refine div_le_div_of_nonneg_right ?_ m0.le
    have : ∑ j : Fin m, sZ m θ j (bit π (j / m) (y (J j))) (y (J j)) ≤ mZ m θ π (law μ p π) / (δ / 2) := c2
    linarith
  linarith

end

end Full
