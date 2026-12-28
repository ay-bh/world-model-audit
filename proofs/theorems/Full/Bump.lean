import Full.Basic
import Full.Library

open MeasureTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

variable {m : ℕ}

def sg (b : Bool) : ℝ := if b then 1 else -1

def sC (c : Fin m → Bool) (z : Fin m → ℝ) : ℝ := ∑ j, Real.exp (-(8 * m) * (sg (c j) * (z j - 1/2)))

def bmp (c : Fin m → Bool) (z : Fin m → ℝ) : ℝ := Real.smoothTransition (2 - 2 * sC c z)

def cellOf (z : Fin m → ℝ) : Fin m → Bool := fun j => decide (1/2 < z j)

theorem sC_off {c : Fin m → Bool} {z : Fin m → ℝ} (h : c ≠ cellOf z) : 1 ≤ sC c z := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have h1 : sg (c j) * (z j - 1/2) ≤ 0 := by
    unfold cellOf at hj
    cases hc : c j <;> rw [hc] at hj <;> unfold sg
    · have : 1/2 < z j := by by_contra hn; exact hj (by simpa using hn)
      simp only [Bool.false_eq_true, ite_false]; linarith
    · have : ¬ 1/2 < z j := fun hn => hj (by simpa using hn)
      push Not at this
      simp only [ite_true]; linarith
  have h2 : 1 ≤ Real.exp (-(8 * m) * (sg (c j) * (z j - 1/2))) := by
    refine Real.one_le_exp ?_
    have h8 : (0:ℝ) ≤ 8 * m := by positivity
    have := mul_nonneg h8 (neg_nonneg.2 h1)
    linarith
  exact h2.trans (Finset.single_le_sum (f := fun j => Real.exp (-(8 * m) * (sg (c j) * (z j - 1/2)))) (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j))

theorem bmp_unit (c : Fin m → Bool) (z) : bmp c z ∈ Set.Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem bmp_off {c : Fin m → Bool} {z : Fin m → ℝ} (h : c ≠ cellOf z) : bmp c z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [sC_off h])

theorem bmp_on {c : Fin m → Bool} {z : Fin m → ℝ} (h : sC c z ≤ 1/2) : bmp c z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem sC_smooth (c : Fin m → Bool) : ContDiff ℝ (⊤ : ℕ∞) (sC c) := by
  unfold sC
  refine ContDiff.sum fun j _ => Real.contDiff_exp.comp ?_
  have h : ContDiff ℝ (⊤ : ℕ∞) fun z : Fin m → ℝ => z j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).contDiff
  exact contDiff_const.mul (contDiff_const.mul (h.sub contDiff_const))

theorem bmp_smooth (c : Fin m → Bool) : ContDiff ℝ (⊤ : ℕ∞) (bmp c) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (sC_smooth c)))

theorem trans_deriv : ∃ K : ℝ, 1 ≤ K ∧ ∀ y ≤ (2:ℝ), |deriv Real.smoothTransition y| ≤ K ∧ (y ≤ 0 → deriv Real.smoothTransition y = 0) := by
  have c1 : Continuous (deriv Real.smoothTransition) := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn c1.continuousOn
  have z : ∀ y ≤ (0:ℝ), deriv Real.smoothTransition y = 0 := fun y hy => by
    refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.smoothTransition.zero_of_nonpos hy]; exact Real.smoothTransition.nonneg x
  refine ⟨max 1 K, le_max_left _ _, fun y hy => ⟨?_, z y⟩⟩
  rcases le_total y 0 with h | h
  · rw [z y h, abs_zero]; exact zero_le_one.trans (le_max_left _ _)
  · exact (hK y ⟨h, hy⟩).trans (le_max_right _ _)

def seg (x y : Fin m → ℝ) (τ : ℝ) : Fin m → ℝ := fun j => x j + τ * (y j - x j)

theorem bmp_line {K : ℝ} (hK : 1 ≤ K) (hd : ∀ y ≤ (2:ℝ), |deriv Real.smoothTransition y| ≤ K ∧ (y ≤ 0 → deriv Real.smoothTransition y = 0))
    (c : Fin m → Bool) (x y : Fin m → ℝ) {D : ℝ} (hD : ∀ j, |y j - x j| ≤ D) (τ : ℝ) :
    ∃ s', HasDerivAt (fun τ => bmp c (seg x y τ)) s' τ ∧ |s'| ≤ 16 * K * m * D ∧ (c ≠ cellOf (seg x y τ) → s' = 0) := by
  by_cases hm : m = 0
  · subst hm
    have e : (fun τ => bmp c (seg x y τ)) = fun _ => bmp c (seg x y τ) := by
      funext τ'; exact congrArg (bmp c) (Subsingleton.elim _ _)
    exact ⟨0, by rw [e]; exact hasDerivAt_const _ _, by simp, fun _ => rfl⟩
  have D0 : 0 ≤ D := (abs_nonneg _).trans (hD ⟨0, Nat.pos_of_ne_zero hm⟩)
  set z := seg x y τ with hz
  let ds : ℝ := ∑ j, Real.exp (-(8 * m) * (sg (c j) * (z j - 1/2))) * (-(8 * m) * (sg (c j) * (y j - x j)))
  have h1 : HasDerivAt (fun τ => sC c (seg x y τ)) ds τ := by
    unfold sC
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.exp ?_
    have h0 : HasDerivAt (fun τ => seg x y τ j) (y j - x j) τ := by
      have := ((hasDerivAt_id τ).mul_const (y j - x j)).const_add (x j)
      simpa [seg] using this
    exact ((h0.sub_const (1/2)).const_mul (sg (c j))).const_mul (-(8 * (m:ℝ)))
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - 2 * sC c z)) (2 - 2 * sC c z) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have h3 : HasDerivAt (fun τ => 2 - 2 * sC c (seg x y τ)) (-(2 * ds)) τ := by
    simpa using (h1.const_mul 2).const_sub 2
  have h4 : HasDerivAt (fun τ => bmp c (seg x y τ)) (deriv Real.smoothTransition (2 - 2 * sC c z) * -(2 * ds)) τ :=
    HasDerivAt.comp (h₂ := Real.smoothTransition) τ h2 h3
  have s0 : 0 ≤ sC c z := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have hy2 : 2 - 2 * sC c z ≤ 2 := by linarith
  refine ⟨_, h4, ?_, fun hc => by rw [(hd _ hy2).2 (by linarith [sC_off hc]), zero_mul]⟩
  by_cases hs : 1 ≤ sC c z
  · rw [(hd _ hy2).2 (by linarith), zero_mul, abs_zero]; positivity
  push Not at hs
  have b1 : |ds| ≤ 8 * m * D := by
    have t : ∀ j, |Real.exp (-(8 * m) * (sg (c j) * (z j - 1/2))) * (-(8 * m) * (sg (c j) * (y j - x j)))|
        ≤ Real.exp (-(8 * m) * (sg (c j) * (z j - 1/2))) * (8 * m * D) := fun j => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have a1 : |sg (c j)| = 1 := by unfold sg; split_ifs <;> simp
      rw [abs_mul, abs_mul, a1, one_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 8 * m by positivity)]
      exact mul_le_mul_of_nonneg_left (hD j) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => t j).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) hs.le
  rw [abs_mul, abs_neg, abs_mul, abs_two]
  calc |deriv Real.smoothTransition (2 - 2 * sC c z)| * (2 * |ds|) ≤ K * (2 * (8 * m * D)) :=
        mul_le_mul (hd _ hy2).1 (by linarith) (by positivity) (by linarith)
    _ = 16 * K * m * D := by ring

def pt (x : Cub m) : Fin m → ℝ := fun i => x i

def amp (x : Cub m) : ℝ := bmp (cellOf (pt x)) (pt x)

theorem amp_unit (x : Cub m) : amp x ∈ Set.Icc (0:ℝ) 1 := bmp_unit _ _

theorem row_smooth {K L : ℝ} (hK : 1 ≤ K) (hd : ∀ y ≤ (2:ℝ), |deriv Real.smoothTransition y| ≤ K ∧ (y ≤ 0 → deriv Real.smoothTransition y = 0))
    (hL : 0 ≤ L) (hLK : L * (16 * K) ≤ 10/3) (r : ℝ) (c1 c2 c4 : (Fin m → Bool) → ℝ) (h : ∀ c, |c1 c| + 2 * |c2 c| + 4 * |c4 c| ≤ L) :
    SmoothFun m (10 * m / 3) fun x : Cub m =>
      r + (c1 (cellOf (pt x)) * amp x + c2 (cellOf (pt x)) * amp x ^ 2 + c4 (cellOf (pt x)) * amp x ^ 4) := by
  let φ : (Fin m → Bool) → (Fin m → ℝ) → ℝ := fun c z => c1 c * bmp c z + c2 c * bmp c z ^ 2 + c4 c * bmp c z ^ 4
  let G : (Fin m → ℝ) → ℝ := fun z => r + ∑ c, φ c z
  have off : ∀ c z, c ≠ cellOf z → φ c z = 0 := fun c z hc => by simp only [φ, bmp_off hc]; ring
  have eG : ∀ x : Cub m, r + (c1 (cellOf (pt x)) * amp x + c2 (cellOf (pt x)) * amp x ^ 2 + c4 (cellOf (pt x)) * amp x ^ 4) = G (pt x) := fun x => by
    simp only [G]
    rw [Finset.sum_eq_single (cellOf (pt x)) (fun c _ hc => off c _ hc) (fun h => absurd (Finset.mem_univ _) h)]; rfl
  refine ⟨⟨G, ?_, eG⟩, fun x y => ?_⟩
  · refine contDiff_const.add (ContDiff.sum fun c _ => ?_)
    have := bmp_smooth c
    exact ((contDiff_const.mul this).add (contDiff_const.mul (this.pow 2))).add (contDiff_const.mul (this.pow 4))
  · beta_reduce
    rw [eG, eG, abs_sub_comm]
    set D := dist x y
    have D0 : 0 ≤ D := dist_nonneg
    have hD : ∀ j, |pt y j - pt x j| ≤ D := fun j => by
      rw [abs_sub_comm]; exact dist_le_pi_dist x y j
    have key : ∀ τ : ℝ, ∃ s', HasDerivAt (fun τ => G (seg (pt x) (pt y) τ)) s' τ ∧ |s'| ≤ L * (16 * K * m * D) := fun τ => by
      choose s hs1 hs2 hs3 using fun c => bmp_line hK hd c (pt x) (pt y) hD τ
      set z := seg (pt x) (pt y) τ with hz
      let ψ : (Fin m → Bool) → ℝ := fun c => c1 c * s c + c2 c * (2 * bmp c z ^ 1 * s c) + c4 c * (4 * bmp c z ^ 3 * s c)
      refine ⟨∑ c, ψ c, ?_, ?_⟩
      · refine HasDerivAt.const_add r (HasDerivAt.fun_sum fun c _ => ?_)
        have p2 := (hs1 c).pow 2
        have p4 := (hs1 c).pow 4
        exact (((hs1 c).const_mul (c1 c)).add (p2.const_mul (c2 c))).add (p4.const_mul (c4 c))
      · rw [Finset.sum_eq_single (cellOf z) (fun c _ hc => by simp only [ψ, hs3 c hc]; ring) (fun h => absurd (Finset.mem_univ _) h)]
        set c := cellOf z
        obtain ⟨b0, b1⟩ := bmp_unit c z
        have e : ψ c = (c1 c + c2 c * (2 * bmp c z) + c4 c * (4 * bmp c z ^ 3)) * s c := by simp only [ψ]; ring
        rw [e, abs_mul]
        refine mul_le_mul ?_ (hs2 c) (abs_nonneg _) hL
        refine le_trans ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) (le_trans ?_ (h c))
        have q2 : |c2 c * (2 * bmp c z)| ≤ 2 * |c2 c| := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * bmp c z)]; nlinarith [abs_nonneg (c2 c)]
        have q4 : |c4 c * (4 * bmp c z ^ 3)| ≤ 4 * |c4 c| := by
          have b3 : bmp c z ^ 3 ≤ 1 := pow_le_one₀ b0 b1
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * bmp c z ^ 3)]; nlinarith [abs_nonneg (c4 c)]
        linarith
    choose g hg1 hg2 using key
    have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun τ => G (seg (pt x) (pt y) τ)) (f' := g) (C := L * (16 * K * m * D))
      (fun τ _ => (hg1 τ).hasDerivWithinAt) (fun τ _ => hg2 τ)
    have e0 : seg (pt x) (pt y) 0 = pt x := by funext j; simp [seg]
    have e1 : seg (pt x) (pt y) 1 = pt y := by funext j; simp [seg]
    beta_reduce at this
    rw [e0, e1, Real.norm_eq_abs] at this
    refine this.trans ?_
    have : L * (16 * K * m * D) = L * (16 * K) * (m * D) := by ring
    rw [this]
    calc L * (16 * K) * (m * D) ≤ 10/3 * (m * D) := mul_le_mul_of_nonneg_right hLK (by positivity)
      _ = 10 * m / 3 * D := by ring

theorem SmoothFun.meas {Λ : ℝ} {g : Cub m → ℝ} (h : SmoothFun m Λ g) : Measurable g := by
  obtain ⟨⟨G, hG, e⟩, _⟩ := h
  have : g = fun x : Cub m => G fun i => x i := funext e
  rw [this]
  exact (hG.continuous.comp (continuous_pi fun i => continuous_subtypeVal.comp (continuous_apply i))).measurable

theorem smooth_const (r : ℝ) : SmoothFun m (10 * m / 3) fun _ => r :=
  ⟨⟨fun _ => r, contDiff_const, fun _ => rfl⟩, fun x y => by simp only [sub_self, abs_zero]; positivity⟩

theorem cell_meas : Measurable fun x : Cub m => cellOf (pt x) := by
  refine Measurable.of_eval fun j => ?_
  have h : Measurable fun x : Cub m => ((x j : unitInterval) : ℝ) := measurable_subtypeVal.comp (measurable_pi_apply j)
  refine measurable_to_bool ?_
  have e : (fun x : Cub m => cellOf (pt x) j) ⁻¹' {true} = {x | 1/2 < ((x j : unitInterval) : ℝ)} := by ext x; simp [cellOf, pt]
  rw [e]; exact measurableSet_lt measurable_const h

theorem cell_vol (c : Fin m → Bool) : (volume : Measure (Cub m)) {x | cellOf (pt x) = c} = ENNReal.ofReal ((1/2) ^ m) := by
  have e : {x : Cub m | cellOf (pt x) = c} = Set.univ.pi fun j => {y : unitInterval | decide (1/2 < (y:ℝ)) = c j} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]; exact funext_iff
  have half : (1/2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have v : ∀ b : Bool, (volume : Measure unitInterval) {y | decide (1/2 < (y:ℝ)) = b} = ENNReal.ofReal (1/2) := fun b => by
    cases b
    · have : {y : unitInterval | decide (1/2 < (y:ℝ)) = false} = Set.Iic ⟨1/2, half⟩ := by
        ext y; simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, not_lt]; exact Iff.rfl
      rw [this, unitInterval.volume_Iic]
    · have : {y : unitInterval | decide (1/2 < (y:ℝ)) = true} = Set.Ioi ⟨1/2, half⟩ := by
        ext y; simp only [Set.mem_ofPred_eq, decide_eq_true_eq]; exact Iff.rfl
      rw [this, unitInterval.volume_Ioi]; congr 1; norm_num
  rw [e, volume_pi, Measure.pi_pi]
  simp_rw [v]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by norm_num)]

end Full
