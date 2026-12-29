import Full.PairPt

/-! Recover trajectory error from independent pairs of runs with a shared start. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] {T : Tree}

attribute [local irreducible] pcost pval ker sqd

abbrev Guess (𝒳 : Type) (T : Tree) := 𝒳 × (Path T × Bool) → ℝ
def Guess.g (φ : Guess 𝒳 T) (x : 𝒳) (w : Path T) : ℝ := φ (x, (w, false))
def Guess.a (φ : Guess 𝒳 T) (x : 𝒳) (w : Path T) : ℝ := φ (x, (w, true))

def pc (M : ℝ) (q : Dyn 𝒳 T) (φ : Guess 𝒳 T) (x : 𝒳) : ℝ := pcost M (fac false T (q.tab x)) (φ.g x) (φ.a x)

def charge : Start 𝒳 → (𝒳 → ℝ) → 𝒳 → ℝ
  | .generated ν, c, _ => ∫ x, c x ∂ν
  | .recorded, c, x => c x

def pairScore (s : Start 𝒳) (M : ℝ) (q : Dyn 𝒳 T) (φ : Guess 𝒳 T) (y : 𝒳 × (Path T × Path T)) : ℝ :=
  φ.g y.1 y.2.1 - M * ker (φ.a y.1) y.2.1 y.2.2 - charge s (pc M q φ) y.1

section
variable {M : ℝ} (hM : 0 ≤ M) (q : Dyn 𝒳 T) {φ : Guess 𝒳 T} (mφ : Measurable φ) (hφ : ∀ y, φ y ∈ Set.Icc (0:ℝ) 1)

include mφ in
theorem Guess.g_meas (w : Path T) : Measurable fun x => φ.g x w := slice_meas mφ (w, false)
include mφ in
theorem Guess.a_meas (w : Path T) : Measurable fun x => φ.a x w := slice_meas mφ (w, true)

include mφ in
theorem pc_meas : Measurable (pc M q φ) := by
  have h1 : Measurable fun x => fac false T (q.tab x) := Measurable.of_eval (fac_rule_meas q)
  have h2 : Measurable fun x => φ.g x := Measurable.of_eval (Guess.g_meas mφ)
  have h3 : Measurable fun x => φ.a x := Measurable.of_eval (Guess.a_meas mφ)
  have h := (pcost_meas (T := T) M).comp (h1.prodMk (h2.prodMk h3))
  exact h

include hM hφ in
theorem pc_mem (x : 𝒳) : pc M q φ x ∈ Set.Icc (0:ℝ) 1 := pcost_mem hM (q.rows x) (fun w => hφ _) _

theorem charge_int (s : Start 𝒳) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (c : 𝒳 → ℝ) :
    ∫ x, charge s c x ∂μ = ∫ x, c x ∂(s.law μ) := by
  cases s with
  | generated ν => simp [charge, Start.law]
  | recorded => rfl

theorem charge_meas (s : Start 𝒳) {c : 𝒳 → ℝ} (mc : Measurable c) : Measurable (charge s c) := by
  cases s with
  | generated ν => exact measurable_const
  | recorded => exact mc

theorem charge_mem (s : Start 𝒳) (hs : ∀ ν, s = .generated ν → IsProbabilityMeasure ν) {c : 𝒳 → ℝ} (mc : Measurable c)
    (hc : ∀ x, c x ∈ Set.Icc (0:ℝ) 1) (x : 𝒳) : charge s c x ∈ Set.Icc (0:ℝ) 1 := by
  cases s with
  | generated ν =>
    have := hs ν rfl
    exact ⟨integral_nonneg fun x => (hc x).1, (integral_mono (unit_int mc hc ν) (integrable_const (1:ℝ))
      fun x => (hc x).2).trans (by simp)⟩
  | recorded => exact hc x

include mφ in
theorem ker_meas (w₁ w₂ : Path T) : Measurable fun x => ker (φ.a x) w₁ w₂ := by
  unfold ker
  exact Finset.measurable_fun_sum _ fun w _ => (measurable_const.sub (Guess.a_meas mφ w)).mul
    (measurable_const.sub (Guess.a_meas mφ w))

include mφ in
theorem pairScore_slice (s : Start 𝒳) (r : Path T × Path T) : Measurable fun x => pairScore s M q φ (x, r) :=
  ((Guess.g_meas mφ r.1).sub ((ker_meas mφ r.1 r.2).const_mul M)).sub (charge_meas s (pc_meas q mφ))

include mφ in
theorem pairScore_meas (s : Start 𝒳) : Measurable (pairScore s M q φ) :=
  meas_uncurry (f := fun x r => pairScore s M q φ (x, r)) (pairScore_slice q mφ s)

include hM mφ hφ in
theorem pairScore_abs (s : Start 𝒳) (hs : ∀ ν, s = .generated ν → IsProbabilityMeasure ν) (y : 𝒳 × (Path T × Path T)) :
    |pairScore s M q φ y| ≤ 2 + M * Fintype.card (Path T) := by
  have h1 : φ.g y.1 y.2.1 ∈ Set.Icc (0:ℝ) 1 := hφ _
  have h2 := charge_mem s hs (pc_meas (M := M) q mφ) (pc_mem hM q hφ) y.1
  have h3 := abs_le.1 (ker_abs (a := φ.a y.1) (fun w => hφ _) y.2.1 y.2.2)
  have h4 := mul_le_mul_of_nonneg_left h3.1 hM
  have h5 := mul_le_mul_of_nonneg_left h3.2 hM
  unfold pairScore
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
end

theorem pair_dens_meas (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (r : Path T × Path T) :
    Measurable fun x => mass (p.tab x) (π.tab x) r.1 * mass (p.tab x) (π.tab x) r.2 :=
  (p.mass_meas π r.1).mul (p.mass_meas π r.2)

instance pair_prob (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    IsProbabilityMeasure (pairLaw μ p π) := by
  constructor
  unfold pairLaw
  rw [dens_univ _ fun r => (pair_dens_meas p π r).ennreal_ofReal]
  have : ∀ x, ∑ r : Path T × Path T,
      ENNReal.ofReal (mass (p.tab x) (π.tab x) r.1 * mass (p.tab x) (π.tab x) r.2) = 1 := fun x => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (mass_nonneg (p.rows x) (π.rows x) r.1)
      (mass_nonneg (p.rows x) (π.rows x) r.2), Fintype.sum_prod_type]
    simp only
    rw [← Finset.sum_mul_sum, mass_sum _ _ _ (p.rows x) (π.rows x), one_mul, ENNReal.ofReal_one]
  simp [this]

theorem pairScore_mean (s : Start 𝒳) (hs : ∀ ν, s = .generated ν → IsProbabilityMeasure ν) {M : ℝ} (hM : 0 ≤ M)
    (q : Dyn 𝒳 T) {φ : Guess 𝒳 T} (mφ : Measurable φ) (hφ : ∀ y, φ y ∈ Set.Icc (0:ℝ) 1) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    Integrable (fun x => ∑ w, mass (p.tab x) (π.tab x) w * φ.g x w - M * sqd (mass (p.tab x) (π.tab x)) (φ.a x)) μ ∧
    ∫ y, pairScore s M q φ y ∂(pairLaw μ p π) =
      ∫ x, (∑ w, mass (p.tab x) (π.tab x) w * φ.g x w - M * sqd (mass (p.tab x) (π.tab x)) (φ.a x)) ∂μ
        - ∫ x, pc M q φ x ∂(s.law μ) := by
  have z0 := fun x => mass_nonneg (p.rows x) (π.rows x)
  have z1 := fun x => mass_sum _ _ _ (p.rows x) (π.rows x)
  have zl := fun x => mass_le_one (p.rows x) (π.rows x)
  have mz := p.mass_meas π
  have pt : ∀ x, ∑ r : Path T × Path T, mass (p.tab x) (π.tab x) r.1 * mass (p.tab x) (π.tab x) r.2 *
      pairScore s M q φ (x, r) = (∑ w, mass (p.tab x) (π.tab x) w * φ.g x w -
        M * sqd (mass (p.tab x) (π.tab x)) (φ.a x)) - charge s (pc M q φ) x := by
    intro x
    have e : ∀ r : Path T × Path T, mass (p.tab x) (π.tab x) r.1 * mass (p.tab x) (π.tab x) r.2 *
        pairScore s M q φ (x, r) = mass (p.tab x) (π.tab x) r.1 * φ.g x r.1 * mass (p.tab x) (π.tab x) r.2
        - M * (mass (p.tab x) (π.tab x) r.1 * mass (p.tab x) (π.tab x) r.2 * ker (φ.a x) r.1 r.2)
        - charge s (pc M q φ) x * (mass (p.tab x) (π.tab x) r.1 * mass (p.tab x) (π.tab x) r.2) := fun r => by
      unfold pairScore; ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ker_mean (z1 x)]
    have s1 : ∑ r : Path T × Path T, mass (p.tab x) (π.tab x) r.1 * φ.g x r.1 * mass (p.tab x) (π.tab x) r.2
        = ∑ w, mass (p.tab x) (π.tab x) w * φ.g x w := by
      rw [Fintype.sum_prod_type]; simp only
      simp_rw [← Finset.mul_sum, z1 x, mul_one]
    have s2 : ∑ r : Path T × Path T, mass (p.tab x) (π.tab x) r.1 * mass (p.tab x) (π.tab x) r.2 = 1 := by
      rw [Fintype.sum_prod_type]; simp only
      simp_rw [← Finset.mul_sum, z1 x, mul_one]
      exact z1 x
    rw [s1, s2, mul_one]
  have ms : Measurable fun x => sqd (mass (p.tab x) (π.tab x)) (φ.a x) := by
    unfold sqd
    exact Finset.measurable_fun_sum _ fun w _ => ((mz w).sub (Guess.a_meas mφ w)).pow_const 2
  have i1 : Integrable (fun x => ∑ w, mass (p.tab x) (π.tab x) w * φ.g x w) μ :=
    fiber_int μ mz z0 zl (Guess.g_meas mφ) fun x w => unit_abs (hφ _)
  have i2 : Integrable (fun x => M * sqd (mass (p.tab x) (π.tab x)) (φ.a x)) μ := by
    refine (Integrable.of_bound ms.aestronglyMeasurable (Fintype.card (Path T)) (.of_forall fun x => ?_)).const_mul M
    rw [Real.norm_of_nonneg (sqd_nonneg _ _)]
    refine (sqd_le (fun w => ⟨z0 x w, zl x w⟩) fun w => hφ _).trans ?_
    calc _ ≤ ∑ _w : Path T, (1:ℝ) := Finset.sum_le_sum fun w _ => (diff_unit (hφ _) ⟨z0 x w, zl x w⟩).2
      _ = _ := by simp
  have i3 : Integrable (charge s (pc M q φ)) μ :=
    unit_int (charge_meas s (pc_meas q mφ)) (charge_mem s hs (pc_meas q mφ) (pc_mem hM q hφ)) μ
  refine ⟨i1.sub i2, ?_⟩
  unfold pairLaw
  rw [int_dens μ (pair_dens_meas p π) (fun x r => mul_nonneg (z0 x r.1) (z0 x r.2)) (integrable_const (1:ℝ))
    (fun x r => mul_le_one_real (zl x r.1) (z0 x r.2) (zl x r.2)) (pairScore_meas q mφ s) (pairScore_abs hM q mφ hφ s hs)]
  simp_rw [pt]
  rw [← charge_int s μ]
  exact integral_sub (i1.sub i2) i3

theorem start_prob' (s : Start 𝒳) (hs : ∀ ν, s = .generated ν → IsProbabilityMeasure ν) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (s.law μ) := by
  cases s with
  | generated ν => exact hs ν rfl
  | recorded => assumption

theorem pairScore_valid (s : Start 𝒳) (hs : ∀ ν, s = .generated ν → IsProbabilityMeasure ν) {M : ℝ} (hM : 0 ≤ M)
    (q : Dyn 𝒳 T) {φ : Guess 𝒳 T} (mφ : Measurable φ) (hφ : ∀ y, φ y ∈ Set.Icc (0:ℝ) 1) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    ∫ y, pairScore s M q φ y ∂(pairLaw μ p π) ≤ V s q μ p π := by
  have hν := start_prob' s hs μ
  obtain ⟨i1, e⟩ := pairScore_mean s hs hM q mφ hφ μ p π
  rw [e]
  have z0 := fun x => mass_nonneg (p.rows x) (π.rows x)
  have z1 := fun x => mass_sum _ _ _ (p.rows x) (π.rows x)
  have zl := fun x => mass_le_one (p.rows x) (π.rows x)
  let h : 𝒳 → ℝ := fun x => disc M (φ.a x) (p.tab x, π.tab x)
  have mh : Measurable h := by
    have ms : Measurable fun x => sqd (mass (p.tab x) (π.tab x)) (φ.a x) := by
      unfold sqd
      exact Finset.measurable_fun_sum _ fun w _ => ((p.mass_meas π w).sub (Guess.a_meas mφ w)).pow_const 2
    exact (measurable_const.sub (ms.const_mul M)).max measurable_const
  have h01 : ∀ x, h x ∈ Set.Icc (0:ℝ) 1 := fun x => ⟨disc_nonneg _ _ _, disc_le_one hM _ _⟩
  let G : 𝒳 × Path T → ℝ := fun y => φ.g y.1 y.2 * h y.1
  have mG : Measurable G := meas_uncurry (f := fun x w => φ.g x w * h x) fun w => (Guess.g_meas mφ w).mul mh
  have hG : ∀ y, G y ∈ Set.Icc (0:ℝ) 1 := fun y =>
    ⟨mul_nonneg (hφ _).1 (h01 _).1, mul_le_one_real (hφ _).2 (h01 _).1 (h01 _).2⟩
  refine le_trans ?_ (test_le_tv (law μ p π) (law (s.law μ) q π) mG hG)
  rw [int_law μ p π mG fun y => unit_abs (hG y), int_law (s.law μ) q π mG fun y => unit_abs (hG y)]
  have j1 := fiber_int μ (g := fun x w => G (x, w)) (p.mass_meas π) z0 zl (fun w => slice_meas mG w)
    fun x w => unit_abs (hG (x, w))
  have j2 := fiber_int (s.law μ) (g := fun x w => G (x, w)) (q.mass_meas π) (fun x => mass_nonneg (q.rows x) (π.rows x))
    (fun x => mass_le_one (q.rows x) (π.rows x)) (fun w => slice_meas mG w) fun x w => unit_abs (hG (x, w))
  refine sub_le_sub (integral_mono i1 j1 fun x => ?_) (integral_mono j2
    (unit_int (pc_meas q mφ) (pc_mem hM q hφ) _) fun x => ?_)
  · have e1 : ∑ w, mass (p.tab x) (π.tab x) w * G (x, w) = (∑ w, mass (p.tab x) (π.tab x) w * φ.g x w) * h x := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by simp only [G]; ring
    change ∑ w, mass (p.tab x) (π.tab x) w * φ.g x w - M * sqd (mass (p.tab x) (π.tab x)) (φ.a x)
      ≤ ∑ w, mass (p.tab x) (π.tab x) w * G (x, w)
    rw [e1]
    have a0 : 0 ≤ ∑ w, mass (p.tab x) (π.tab x) w * φ.g x w :=
      Finset.sum_nonneg fun w _ => mul_nonneg (z0 x w) (hφ _).1
    have a1 : ∑ w, mass (p.tab x) (π.tab x) w * φ.g x w ≤ 1 := by
      rw [← z1 x]; exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (z0 x w) (hφ _).2
    have a2 : 1 - M * sqd (mass (p.tab x) (π.tab x)) (φ.a x) ≤ h x := le_max_left _ _
    have a3 : 0 ≤ M * sqd (mass (p.tab x) (π.tab x)) (φ.a x) := mul_nonneg hM (sqd_nonneg _ _)
    nlinarith [mul_le_mul_of_nonneg_left a2 a0, mul_le_mul_of_nonneg_right a1 a3]
  · have e1 : ∑ w, mass (q.tab x) (π.tab x) w * G (x, w)
        = pval M (fac false T (q.tab x)) (φ.g x) (φ.a x) (p.tab x, π.tab x) := by
      unfold pval
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by simp only [G, mass, h]; ring
    change ∑ w, mass (q.tab x) (π.tab x) w * G (x, w) ≤ _
    rw [e1]
    exact pval_le hM (q.rows x) (fun w => hφ _) _ ⟨p.rows x, π.rows x⟩

theorem best_event (μ ν : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    ∃ g : 𝒳 × Path T → ℝ, Measurable g ∧ (∀ y, g y ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x w, g (x, w) ≠ 0 → 0 < mass (p.tab x) (π.tab x) w) ∧
      tv (law μ p π) (law ν q π) = ∫ x, ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) ∂μ
        - ∫ x, ∑ w, mass (q.tab x) (π.tab x) w * g (x, w) ∂ν := by
  classical
  obtain ⟨s, r, ms, mr, s0, r0, es, er⟩ := pair_base μ ν
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = μ + ν := ⟨_, rfl⟩
  rw [← hκ] at es er
  have : IsFiniteMeasure κ := by rw [hκ]; infer_instance
  obtain ⟨is, s1⟩ := density_integrable κ ms s0 es
  obtain ⟨ir, r1⟩ := density_integrable κ mr r0 er
  have eV := tv_local κ ms mr s0 r0 is ir (s1.trans r1.symm) p q π π
  rw [← es, ← er] at eV
  let g : 𝒳 × Path T → ℝ := fun y =>
    if r y.1 * mass (q.tab y.1) (π.tab y.1) y.2 < s y.1 * mass (p.tab y.1) (π.tab y.1) y.2 then 1 else 0
  have mg : Measurable g := by
    refine meas_uncurry (f := fun x w => if r x * mass (q.tab x) (π.tab x) w < s x * mass (p.tab x) (π.tab x) w
      then (1:ℝ) else 0) fun w => ?_
    exact Measurable.ite (measurableSet_lt (mr.mul (q.mass_meas π w)) (ms.mul (p.mass_meas π w)))
      measurable_const measurable_const
  have hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1 := fun y => by simp only [g]; split_ifs <;> simp
  refine ⟨g, mg, hg, fun x w h => ?_, ?_⟩
  · have h1 : r x * mass (q.tab x) (π.tab x) w < s x * mass (p.tab x) (π.tab x) w := by
      by_contra hc; exact h (ite_eq_right hc)
    have h2 := mul_nonneg (r0 x) (mass_nonneg (q.rows x) (π.rows x) w)
    refine lt_of_le_of_ne (mass_nonneg (p.rows x) (π.rows x) w) fun h0 => ?_
    rw [← h0, mul_zero] at h1; linarith
  · have mm : ∀ p : Dyn 𝒳 T, Measurable fun x => ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) := fun p =>
      Finset.measurable_fun_sum _ fun w _ => (p.mass_meas π w).mul (slice_meas mg w)
    have hm : ∀ (p : Dyn 𝒳 T) x, ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) ∈ Set.Icc (0:ℝ) 1 := fun p x => by
      have z0 := mass_nonneg (p.rows x) (π.rows x)
      refine ⟨Finset.sum_nonneg fun w _ => mul_nonneg (z0 w) (hg (x, w)).1, ?_⟩
      rw [← mass_sum _ _ _ (p.rows x) (π.rows x)]
      exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (z0 w) (hg (x, w)).2
    have e1 : ∫ x, ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) ∂μ
        = ∫ x, s x * ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) ∂κ := by
      conv_lhs => rw [es]
      exact int_density κ ms s0 _
    have e2 : ∫ x, ∑ w, mass (q.tab x) (π.tab x) w * g (x, w) ∂ν
        = ∫ x, r x * ∑ w, mass (q.tab x) (π.tab x) w * g (x, w) ∂κ := by
      conv_lhs => rw [er]
      exact int_density κ mr r0 _
    have wt : ∀ {u g : 𝒳 → ℝ}, Measurable u → (∀ x, 0 ≤ u x) → Integrable u κ → Measurable g →
        (∀ x, g x ∈ Set.Icc (0:ℝ) 1) → Integrable (fun x => u x * g x) κ := fun mu u0 iu mg hg =>
      iu.mono' (mu.mul mg).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (u0 x) (hg x).1)]
        exact mul_le_of_le_one_right (u0 x) (hg x).2)
    rw [eV, e1, e2, ← integral_sub (wt ms s0 is (mm p) (hm p)) (wt mr r0 ir (mm q) (hm q))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ftv _ _ = s x * ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) - r x * ∑ w, mass (q.tab x) (π.tab x) w * g (x, w)
    unfold ftv
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : r x * mass (q.tab x) (π.tab x) w < s x * mass (p.tab x) (π.tab x) w
    · have : g (x, w) = 1 := ite_eq_left h
      rw [this, max_eq_left (by linarith)]; ring
    · have : g (x, w) = 0 := ite_eq_right h
      rw [this, max_eq_right (by linarith)]; ring

theorem pc_tends (ν : Measure 𝒳) [IsProbabilityMeasure ν] (q p : Dyn 𝒳 T) (π : Pol 𝒳 T) {v : Guess 𝒳 T}
    (mv : Measurable v) (hv : ∀ y, v y ∈ Set.Icc (0:ℝ) 1) (va : ∀ x, v.a x = mass (p.tab x) (π.tab x))
    (vg : ∀ x w, v.g x w ≠ 0 → 0 < mass (p.tab x) (π.tab x) w) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∫ x, pc N q v x ∂ν ≤ ∫ x, ∑ w, mass (q.tab x) (π.tab x) w * v.g x w ∂ν + ε := by
  set D : 𝒳 → ℝ := fun x => ∑ w, mass (q.tab x) (π.tab x) w * v.g x w with hD
  have iD : Integrable D ν := fiber_int ν (q.mass_meas π) (fun x => mass_nonneg (q.rows x) (π.rows x))
    (fun x => mass_le_one (q.rows x) (π.rows x)) (Guess.g_meas mv) fun x w => unit_abs (hv _)
  have ip : ∀ N : ℕ, Integrable (pc (N:ℝ) q v) ν := fun N =>
    unit_int (pc_meas q mv) (pc_mem (Nat.cast_nonneg N) q hv) ν
  have dom : Filter.Tendsto (fun N : ℕ => ∫ x, max (pc (N:ℝ) q v x - D x) 0 ∂ν) Filter.atTop (𝓝 (∫ _x, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 1 + |D x|)
      (fun N => ((ip N).sub iD).pos_part.1) ((integrable_const _).add iD.abs) (fun N => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      have h1 := (pc_mem (Nat.cast_nonneg N) q hv x).2
      have h2 := neg_abs_le (D x); have h3 := abs_nonneg (D x)
      exact max_le (by linarith) (by linarith)
    · rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨M₀, _, h⟩ := pcost_limit (q.rows x) (p.rows x) (π.rows x) (g := v.g x) (fun w => hv _) (vg x) (half_pos hη)
      obtain ⟨N₀, hN⟩ := exists_nat_ge M₀
      refine ⟨N₀, fun N hNN => ?_⟩
      have h1 := h N (hN.trans (by exact_mod_cast hNN))
      rw [← va x] at h1
      have h2 : pc (N:ℝ) q v x ≤ D x + η/2 := h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
      exact max_lt (by linarith) hη
  rw [integral_zero] at dom
  obtain ⟨N, hN⟩ := (dom.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, ?_⟩
  have h1 : ∫ x, pc (N:ℝ) q v x ∂ν - ∫ x, D x ∂ν ≤ ∫ x, max (pc (N:ℝ) q v x - D x) 0 ∂ν := by
    rw [← integral_sub (ip N) iD]
    exact integral_mono ((ip N).sub iD) ((ip N).sub iD).pos_part fun x => le_max_left _ _
  linarith

theorem pairScore_tight (s : Start 𝒳) (hs : ∀ ν, s = .generated ν → IsProbabilityMeasure ν) (q : Dyn 𝒳 T)
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (m : Measure (𝒳 × (Path T × Bool))) (v : Guess 𝒳 T), IsFiniteMeasure m ∧ Measurable v ∧
      (∀ y, v y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ φ : Guess 𝒳 T, Measurable φ → (∀ y, φ y ∈ Set.Icc (0:ℝ) 1) →
        V s q μ p π - ε - ∫ y, |φ y - v y| ∂m ≤ ∫ y, pairScore s N q φ y ∂(pairLaw μ p π) := by
  have hν := start_prob' s hs μ
  obtain ⟨g, mg, hg, gz, eV⟩ := best_event μ (s.law μ) q p π
  have z0 := fun x => mass_nonneg (p.rows x) (π.rows x)
  have zl := fun x => mass_le_one (p.rows x) (π.rows x)
  let v : Guess 𝒳 T := fun y => if y.2.2 then mass (p.tab y.1) (π.tab y.1) y.2.1 else g (y.1, y.2.1)
  have mv : Measurable v := by
    refine meas_uncurry (f := fun x (r : Path T × Bool) => if r.2 then mass (p.tab x) (π.tab x) r.1 else g (x, r.1)) ?_
    rintro ⟨w, b⟩
    cases b
    · exact slice_meas mg w
    · exact p.mass_meas π w
  have hv : ∀ y, v y ∈ Set.Icc (0:ℝ) 1 := by
    rintro ⟨x, w, b⟩
    cases b
    · exact hg (x, w)
    · exact ⟨z0 x w, zl x w⟩
  obtain ⟨N, hN⟩ := pc_tends (s.law μ) q p π mv hv (fun x => rfl) (fun x w h => gz x w h) hε
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  let K : ℝ := 1 + 2 * N
  have K0 : 0 ≤ K := by positivity
  have fin : ∀ ρ : Measure 𝒳, IsProbabilityMeasure ρ →
      IsFiniteMeasure (dens ρ fun (_ : 𝒳) (_ : Path T × Bool) => ENNReal.ofReal K) := fun ρ _ =>
    dens_finite ρ (fun _ => measurable_const) (fun _ _ => le_rfl)
  have f1 := fin μ inferInstance
  have f2 := fin (s.law μ) hν
  refine ⟨N, (dens μ fun _ _ => ENNReal.ofReal K) + dens (s.law μ) fun _ _ => ENNReal.ofReal K, v, inferInstance,
    mv, hv, fun φ mφ hφ => ?_⟩
  have mD : Measurable fun y => |φ y - v y| := (mφ.sub mv).abs
  have hD : ∀ y, |φ y - v y| ∈ Set.Icc (0:ℝ) 1 := fun y => diff_unit (hφ y) (hv y)
  have iD : ∀ ρ : Measure 𝒳, IsProbabilityMeasure ρ → Integrable (fun x => ∑ r : Path T × Bool, K * |φ (x, r) - v (x, r)|) ρ :=
    fun ρ _ => fiber_int ρ (z := fun _ _ => K) (g := fun x r => |φ (x, r) - v (x, r)|) (fun _ => measurable_const) (fun _ _ => K0) (fun _ _ => le_rfl)
      (fun r => slice_meas mD r) fun x r => unit_abs (hD (x, r))
  rw [integral_add_measure (unit_int mD hD _) (unit_int mD hD _),
    int_dens μ (fun _ => measurable_const) (fun _ _ => K0) (integrable_const K) (fun _ _ => le_rfl) mD fun y => unit_abs (hD y),
    int_dens (s.law μ) (fun _ => measurable_const) (fun _ _ => K0) (integrable_const K) (fun _ _ => le_rfl) mD fun y => unit_abs (hD y)]
  obtain ⟨i1, e⟩ := pairScore_mean s hs N0 q mφ hφ μ p π
  rw [e]

  have parts : ∀ x, ∑ w, |φ.g x w - v.g x w| + ∑ w, |φ.a x w - v.a x w| = ∑ r : Path T × Bool, |φ (x, r) - v (x, r)| := by
    intro x
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_bool, add_comm]; rfl
  have n1 : ∀ x, 0 ≤ ∑ w, |φ.g x w - v.g x w| := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n2 : ∀ x, 0 ≤ ∑ w, |φ.a x w - v.a x w| := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∫ x, ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) ∂μ - ∫ x, ∑ r : Path T × Bool, K * |φ (x, r) - v (x, r)| ∂μ
      ≤ ∫ x, (∑ w, mass (p.tab x) (π.tab x) w * φ.g x w - N * sqd (mass (p.tab x) (π.tab x)) (φ.a x)) ∂μ := by
    have j := fiber_int μ (g := fun x w => g (x, w)) (p.mass_meas π) z0 zl (fun w => slice_meas mg w)
      fun x w => unit_abs (hg (x, w))
    rw [← integral_sub j (iD μ inferInstance)]
    refine integral_mono (j.sub (iD μ inferInstance)) i1 fun x => ?_
    change ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) - ∑ r : Path T × Bool, K * |φ (x, r) - v (x, r)| ≤
      ∑ w, mass (p.tab x) (π.tab x) w * φ.g x w - N * sqd (mass (p.tab x) (π.tab x)) (φ.a x)
    rw [← Finset.mul_sum, ← parts x]
    have a1 := sqd_le (z := mass (p.tab x) (π.tab x)) (a := φ.a x) (fun w => ⟨z0 x w, zl x w⟩) fun w => hφ _
    have a2 : ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) ≤ ∑ w, mass (p.tab x) (π.tab x) w * φ.g x w
        + ∑ w, |φ.g x w - v.g x w| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have b1 := neg_abs_le (φ.g x w - v.g x w); have b2 := abs_nonneg (φ.g x w - v.g x w)
      have b3 : v.g x w = g (x, w) := rfl
      rw [b3] at b1 b2 ⊢
      nlinarith [mul_le_mul_of_nonneg_left b1 (z0 x w), mul_le_mul_of_nonneg_right (zl x w) b2]
    have a3 : ∑ w, |φ.a x w - mass (p.tab x) (π.tab x) w| = ∑ w, |φ.a x w - v.a x w| := rfl
    rw [a3] at a1
    have a4 := mul_le_mul_of_nonneg_left a1 N0
    simp only [K]
    nlinarith [n1 x, n2 x, mul_nonneg N0 (n1 x), mul_nonneg N0 (n2 x)]
  have h2 : ∫ x, pc (N:ℝ) q φ x ∂(s.law μ) ≤ ∫ x, pc (N:ℝ) q v x ∂(s.law μ)
      + ∫ x, ∑ r : Path T × Bool, K * |φ (x, r) - v (x, r)| ∂(s.law μ) := by
    have j := unit_int (pc_meas q mv) (pc_mem N0 q hv) (s.law μ)
    rw [← integral_add j (iD _ hν)]
    refine integral_mono (unit_int (pc_meas q mφ) (pc_mem N0 q hφ) _) (j.add (iD _ hν)) fun x => ?_
    change pc (N:ℝ) q φ x ≤ pc (N:ℝ) q v x + ∑ r : Path T × Bool, K * |φ (x, r) - v (x, r)|
    rw [← Finset.mul_sum, ← parts x]
    refine (pcost_lip N0 (q.rows x) (g := φ.g x) (g' := v.g x) (a := φ.a x) (a' := v.a x) (fun w => hφ _) (fun w => hv _)
      (fun w => hφ _) fun w => hv _).trans ?_
    refine add_le_add_right ?_ _
    simp only [K]
    nlinarith [n1 x, n2 x, mul_nonneg N0 (n1 x), mul_nonneg N0 (n2 x)]
  have h3 : V s q μ p π = _ := eV
  have h4 : ∫ x, ∑ w, mass (q.tab x) (π.tab x) w * v.g x w ∂(s.law μ)
      = ∫ x, ∑ w, mass (q.tab x) (π.tab x) w * g (x, w) ∂(s.law μ) := rfl
  rw [h4] at hN
  linarith

theorem pairsAttained : PairsAttained := by
  intro 𝒳 _ _ T s hs q α hα
  obtain ⟨φ, mφ, bφ, dφ⟩ := exists_library (𝒳 × (Path T × Bool))
  refine attains_of (fun μ _ p π => pair_prob μ p π)
    (f := fun i => pairScore s (i.unpair.1 : ℕ) q (φ i.unpair.2)) (fun i => pairScore_meas q (mφ _) s)
    (c := fun i => 2 + (i.unpair.1 : ℕ) * Fintype.card (Path T)) (fun i => by positivity)
    (fun i => pairScore_abs (Nat.cast_nonneg _) q (mφ _) (bφ _) s hs)
    (fun μ _ p π i => pairScore_valid s hs (Nat.cast_nonneg _) q (mφ _) (bφ _) μ p π) (fun μ _ p π ε hε => ?_)
    (fun μ _ p π => tv_nonneg _ _) (fun μ _ p π => le_rfl) hα
  obtain ⟨N, m, v, hm, mv, hv, h⟩ := pairScore_tight s hs q μ p π (half_pos hε)
  obtain ⟨i, hi⟩ := dφ m v mv hv (ε/2) (half_pos hε)
  refine ⟨Nat.pair N i, ?_⟩
  simp only [Nat.unpair_pair]
  linarith [h (φ i) (mφ i) (bφ i)]

end Full
