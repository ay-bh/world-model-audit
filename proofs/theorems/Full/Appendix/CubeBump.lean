import Full.Appendix.CubeRamp

open MeasureTheory
open scoped BigOperators Topology ContDiff

noncomputable section
namespace Full

variable {m : ℕ}

def sqL : ℝ := 2 ^ 30
theorem sqL_pos : 0 < sqL := by unfold sqL; positivity

def sq_S (c : Fin m → Bool) (z : Fin m → ℝ) : ℝ := ∑ j, Real.exp (-sqL * (sg (c j) * (z j - 1/2)))

def sq_m (c : Fin m → Bool) (z : Fin m → ℝ) : ℝ := -(Real.log (sq_S c z) / sqL)

def sq_b (c : Fin m → Bool) (z : Fin m → ℝ) : ℝ := sq_ramp (sq_m c z)

theorem sq_S_pos (hm : m ≠ 0) (c : Fin m → Bool) (z : Fin m → ℝ) : 0 < sq_S c z :=
  Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩

theorem sq_S_off {c : Fin m → Bool} {z : Fin m → ℝ} (h : c ≠ cellOf z) : 1 ≤ sq_S c z := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have h1 : sg (c j) * (z j - 1/2) ≤ 0 := by
    unfold cellOf at hj
    cases hc : c j <;> rw [hc] at hj <;> unfold sg
    · have : 1/2 < z j := by by_contra hn; exact hj (by simpa using hn)
      simp only [Bool.false_eq_true, ite_false]; linarith
    · have : ¬ 1/2 < z j := fun hn => hj (by simpa using hn)
      push Not at this
      simp only [ite_true]; linarith
  have h2 : 1 ≤ Real.exp (-sqL * (sg (c j) * (z j - 1/2))) := by
    refine Real.one_le_exp ?_
    have := mul_nonneg sqL_pos.le (neg_nonneg.2 h1)
    linarith
  exact h2.trans (Finset.single_le_sum (f := fun j => Real.exp (-sqL * (sg (c j) * (z j - 1/2)))) (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j))

theorem sq_m_off {c : Fin m → Bool} {z : Fin m → ℝ} (h : c ≠ cellOf z) : sq_m c z ≤ 0 :=
  neg_nonpos.2 (div_nonneg (Real.log_nonneg (sq_S_off h)) sqL_pos.le)

theorem sq_b_unit (c : Fin m → Bool) (z) : sq_b c z ∈ Set.Icc (0:ℝ) 1 := ⟨sq_ramp_nonneg _, sq_ramp_le_one _⟩

theorem sq_b_off {c : Fin m → Bool} {z : Fin m → ℝ} (h : c ≠ cellOf z) : sq_b c z = 0 := sq_ramp_left (sq_m_off h)

theorem sq_b_smooth (hm : m ≠ 0) (c : Fin m → Bool) : ContDiff ℝ ∞ (sq_b c) := by
  have h1 : ContDiff ℝ ∞ (sq_S c) := by
    unfold sq_S
    refine ContDiff.sum fun j _ => Real.contDiff_exp.comp ?_
    have h : ContDiff ℝ ∞ fun z : Fin m → ℝ => z j :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).contDiff
    exact contDiff_const.mul (contDiff_const.mul (h.sub contDiff_const))
  exact sq_ramp_smooth.comp ((h1.log fun z => (sq_S_pos hm c z).ne').div_const _).neg

theorem sq_line (hm : m ≠ 0) (c : Fin m → Bool) (x y : Fin m → ℝ) {D : ℝ} (hD : ∀ j, |y j - x j| ≤ D) (τ : ℝ) :
    ∃ s', HasDerivAt (fun τ => sq_b c (seg x y τ)) s' τ ∧ |s'| ≤ 512 * D ∧ (c ≠ cellOf (seg x y τ) → s' = 0) := by
  have D0 : 0 ≤ D := (abs_nonneg _).trans (hD ⟨0, Nat.pos_of_ne_zero hm⟩)
  have L0 := sqL_pos
  set z := seg x y τ with hz
  have S0 := sq_S_pos hm c z
  let ds : ℝ := ∑ j, Real.exp (-sqL * (sg (c j) * (z j - 1/2))) * (-sqL * (sg (c j) * (y j - x j)))
  have h1 : HasDerivAt (fun τ => sq_S c (seg x y τ)) ds τ := by
    unfold sq_S
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.exp ?_
    have h0 : HasDerivAt (fun τ => seg x y τ j) (y j - x j) τ := by
      have := ((hasDerivAt_id τ).mul_const (y j - x j)).const_add (x j)
      simpa [seg] using this
    exact ((h0.sub_const (1/2)).const_mul (sg (c j))).const_mul (-sqL)
  have h3 : HasDerivAt (fun τ => sq_m c (seg x y τ)) (-(ds / sq_S c z / sqL)) τ :=
    ((h1.log S0.ne').div_const _).neg
  have h4 : HasDerivAt (fun τ => sq_b c (seg x y τ)) (sq_rho (sq_m c z) * -(ds / sq_S c z / sqL)) τ :=
    HasDerivAt.comp (h₂ := sq_ramp) τ (sq_ramp_deriv _) h3
  refine ⟨_, h4, ?_, fun hc => by rw [sq_rho_left (sq_m_off hc), zero_mul]⟩
  have b1 : |ds| ≤ sq_S c z * (sqL * D) := by
    have t : ∀ j, |Real.exp (-sqL * (sg (c j) * (z j - 1/2))) * (-sqL * (sg (c j) * (y j - x j)))|
        ≤ Real.exp (-sqL * (sg (c j) * (z j - 1/2))) * (sqL * D) := fun j => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have a1 : |sg (c j)| = 1 := by unfold sg; split_ifs <;> simp
      rw [abs_mul, abs_mul, a1, one_mul, abs_neg, abs_of_pos L0]
      exact mul_le_mul_of_nonneg_left (hD j) L0.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => t j).trans ?_)
    rw [← Finset.sum_mul]; exact le_rfl
  have b2 : |-(ds / sq_S c z / sqL)| ≤ D := by
    rw [abs_neg, abs_div, abs_div, abs_of_pos S0, abs_of_pos L0, div_div, div_le_iff₀ (mul_pos S0 L0)]
    linarith
  rw [abs_mul, abs_of_nonneg (sq_rho_mem _).1]
  exact mul_le_mul (sq_rho_mem _).2 b2 (abs_nonneg _) (by norm_num)

def sq_a (x : Cub m) : ℝ := sq_b (cellOf (pt x)) (pt x)

theorem sq_a_unit (x : Cub m) : sq_a x ∈ Set.Icc (0:ℝ) 1 := sq_b_unit _ _

theorem sq_row (hm : m ≠ 0) {L : ℝ} (hL : 0 ≤ L) (r : ℝ) (c1 c2 c4 : (Fin m → Bool) → ℝ) (h : ∀ c, |c1 c| + 2 * |c2 c| + 4 * |c4 c| ≤ L) :
    SmoothFun m (512 * L) fun x : Cub m =>
      r + (c1 (cellOf (pt x)) * sq_a x + c2 (cellOf (pt x)) * sq_a x ^ 2 + c4 (cellOf (pt x)) * sq_a x ^ 4) := by
  let φ : (Fin m → Bool) → (Fin m → ℝ) → ℝ := fun c z => c1 c * sq_b c z + c2 c * sq_b c z ^ 2 + c4 c * sq_b c z ^ 4
  let G : (Fin m → ℝ) → ℝ := fun z => r + ∑ c, φ c z
  have off : ∀ c z, c ≠ cellOf z → φ c z = 0 := fun c z hc => by simp only [φ, sq_b_off hc]; ring
  have eG : ∀ x : Cub m, r + (c1 (cellOf (pt x)) * sq_a x + c2 (cellOf (pt x)) * sq_a x ^ 2 + c4 (cellOf (pt x)) * sq_a x ^ 4) = G (pt x) := fun x => by
    simp only [G]
    rw [Finset.sum_eq_single (cellOf (pt x)) (fun c _ hc => off c _ hc) (fun h => absurd (Finset.mem_univ _) h)]; rfl
  refine ⟨⟨G, ?_, eG⟩, fun x y => ?_⟩
  · refine contDiff_const.add (ContDiff.sum fun c _ => ?_)
    have := sq_b_smooth hm c
    exact ((contDiff_const.mul this).add (contDiff_const.mul (this.pow 2))).add (contDiff_const.mul (this.pow 4))
  · beta_reduce
    rw [eG, eG, abs_sub_comm]
    set D := dist x y
    have D0 : 0 ≤ D := dist_nonneg
    have hD : ∀ j, |pt y j - pt x j| ≤ D := fun j => by
      rw [abs_sub_comm]; exact dist_le_pi_dist x y j
    have key : ∀ τ : ℝ, ∃ s', HasDerivAt (fun τ => G (seg (pt x) (pt y) τ)) s' τ ∧ |s'| ≤ L * (512 * D) := fun τ => by
      choose s hs1 hs2 hs3 using fun c => sq_line hm c (pt x) (pt y) hD τ
      set z := seg (pt x) (pt y) τ with hz
      let ψ : (Fin m → Bool) → ℝ := fun c => c1 c * s c + c2 c * (2 * sq_b c z ^ 1 * s c) + c4 c * (4 * sq_b c z ^ 3 * s c)
      refine ⟨∑ c, ψ c, ?_, ?_⟩
      · refine HasDerivAt.const_add r (HasDerivAt.fun_sum fun c _ => ?_)
        have p2 := (hs1 c).pow 2
        have p4 := (hs1 c).pow 4
        exact (((hs1 c).const_mul (c1 c)).add (p2.const_mul (c2 c))).add (p4.const_mul (c4 c))
      · rw [Finset.sum_eq_single (cellOf z) (fun c _ hc => by simp only [ψ, hs3 c hc]; ring) (fun h => absurd (Finset.mem_univ _) h)]
        set c := cellOf z
        obtain ⟨b0, b1⟩ := sq_b_unit c z
        have e : ψ c = (c1 c + c2 c * (2 * sq_b c z) + c4 c * (4 * sq_b c z ^ 3)) * s c := by simp only [ψ]; ring
        rw [e, abs_mul]
        refine mul_le_mul ?_ (hs2 c) (abs_nonneg _) hL
        refine le_trans ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) (le_trans ?_ (h c))
        have q2 : |c2 c * (2 * sq_b c z)| ≤ 2 * |c2 c| := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * sq_b c z)]; nlinarith [abs_nonneg (c2 c)]
        have q4 : |c4 c * (4 * sq_b c z ^ 3)| ≤ 4 * |c4 c| := by
          have b3 : sq_b c z ^ 3 ≤ 1 := pow_le_one₀ b0 b1
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * sq_b c z ^ 3)]; nlinarith [abs_nonneg (c4 c)]
        linarith
    choose g hg1 hg2 using key
    have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun τ => G (seg (pt x) (pt y) τ)) (f' := g) (C := L * (512 * D))
      (fun τ _ => (hg1 τ).hasDerivWithinAt) (fun τ _ => hg2 τ)
    have e0 : seg (pt x) (pt y) 0 = pt x := by funext j; simp [seg]
    have e1 : seg (pt x) (pt y) 1 = pt y := by funext j; simp [seg]
    beta_reduce at this
    rw [e0, e1, Real.norm_eq_abs] at this
    exact this.trans (le_of_eq (by ring))

theorem sq_const {Λ : ℝ} (hΛ : 0 ≤ Λ) (r : ℝ) : SmoothFun m Λ fun _ => r :=
  ⟨⟨fun _ => r, contDiff_const, fun _ => rfl⟩, fun x y => by simp only [sub_self, abs_zero]; positivity⟩

end Full
