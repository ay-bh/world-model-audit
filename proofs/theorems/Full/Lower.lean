import Full.Attain
import Full.Power
import Full.Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem pow_small {a ρ : ℝ} (a0 : 0 ≤ a) (h : a ≤ 1 + ρ ^ 2) {n : ℕ} (small : n * ρ ^ 2 ≤ 1/10) :
    a ^ n ≤ 1 + 1/9 := by
  calc a ^ n ≤ (1 + ρ^2)^n := pow_le_pow_left₀ a0 h n
    _ ≤ Real.exp (ρ^2) ^ n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (ρ^2)]) n
    _ = Real.exp (n * ρ^2) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (1/10) := Real.exp_le_exp.2 small
    _ ≤ 1 + 1/9 := by
        have := Real.one_sub_le_exp_neg (1/10)
        have h2 : Real.exp (-(1/10)) * Real.exp (1/10) = 1 := by rw [← Real.exp_add]; simp
        have h3 := Real.exp_pos (1/10)
        nlinarith

theorem moment_close {Y : Type*} [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] {Λ : Y → ℝ}
    (iΛ : Integrable Λ P) (iΛ2 : Integrable (fun w => Λ w ^ 2) P) (e1 : ∫ w, Λ w ∂P = 1)
    (e2 : ∫ w, Λ w ^ 2 ∂P ≤ 1 + 1/9) {A : Set Y} : P.real A ≤ (∫ w in A, Λ w ∂P) + 1/3 := by
  have e3 : P.real A = ∫ _w in A, (1:ℝ) ∂P := by simp
  rw [e3, ← sub_le_iff_le_add', ← integral_sub (integrable_const 1).integrableOn iΛ.integrableOn]
  have i5 : Integrable (fun w => (Λ w - 1)^2 * (3/2) + 1/6) P := by
    have : Integrable (fun w => (Λ w - 1)^2) P := by
      have e : (fun w => (Λ w - 1)^2) = fun w => Λ w ^ 2 - 2 * Λ w + 1 := by funext w; ring
      rw [e]; exact (iΛ2.sub (iΛ.const_mul 2)).add (integrable_const 1)
    exact (this.mul_const _).add (integrable_const _)
  calc ∫ w in A, (1 - Λ w) ∂P
      ≤ ∫ w in A, ((Λ w - 1)^2 * (3/2) + 1/6) ∂P :=
        integral_mono ((integrable_const 1).integrableOn.sub iΛ.integrableOn) i5.integrableOn fun w => by
          change 1 - Λ w ≤ (Λ w - 1)^2 * (3/2) + 1/6
          nlinarith [sq_nonneg (3 * (Λ w - 1) + 1)]
    _ ≤ ∫ w, ((Λ w - 1)^2 * (3/2) + 1/6) ∂P :=
        setIntegral_le_integral i5 (.of_forall fun w => by change (0:ℝ) ≤ _; positivity)
    _ ≤ 1/3 := by
        have e : (fun w => (Λ w - 1)^2 * (3/2) + 1/6) = fun w => (3/2) * Λ w ^ 2 - 3 * Λ w + 5/3 := by
          funext w; ring
        have i6 : Integrable (fun w => (3/2) * Λ w ^ 2) P := iΛ2.const_mul _
        have i7 : Integrable (fun w => 3 * Λ w) P := iΛ.const_mul _
        have i8 : Integrable (fun w => (3/2) * Λ w ^ 2 - 3 * Λ w) P := i6.sub i7
        rw [e, integral_add i8 (integrable_const _), integral_sub i6 i7, integral_const_mul, integral_const_mul, e1]
        simp only [integral_const, probReal_univ, one_smul]; linarith

theorem sq_moment {R : Type} [MeasurableSpace R] (P : Measure R) [IsProbabilityMeasure P] {ℓ : R → ℝ}
    (mℓ : Measurable ℓ) {ρ : ℝ} (hρ : ∀ y, |ℓ y - 1| ≤ ρ) (iℓ : Integrable ℓ P) (h1 : ∫ y, ℓ y ∂P = 1) :
    ∫ y, ℓ y ^ 2 ∂P ≤ 1 + ρ ^ 2 := by
  have e : ∀ y, ℓ y ^ 2 = 2 * ℓ y - 1 + (ℓ y - 1)^2 := fun y => by ring
  have b : ∀ y, (ℓ y - 1)^2 ≤ ρ^2 := fun y => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hρ y) 2
  have i3 : Integrable (fun y => (ℓ y - 1)^2) P :=
    Integrable.of_bound ((mℓ.sub_const 1).pow_const 2).aestronglyMeasurable (ρ^2) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact b y)
  have i4 : Integrable (fun y => 2 * ℓ y - 1) P := (iℓ.const_mul 2).sub (integrable_const 1)
  have b3 : ∫ y, (ℓ y - 1)^2 ∂P ≤ ρ^2 :=
    (integral_mono i3 (integrable_const (ρ^2)) b).trans (by simp)
  simp_rw [e]
  rw [integral_add i4 i3, integral_sub (iℓ.const_mul 2) (integrable_const 1), integral_const_mul, h1]
  simp only [integral_const, probReal_univ, one_smul]; linarith

theorem prod_mean {R : Type} [MeasurableSpace R] (P : Measure R) [IsProbabilityMeasure P] (g : R → ℝ) (n : ℕ) :
    ∫ w, ∏ i, g (w i) ∂(Measure.pi fun _ : Fin n => P) = (∫ y, g y ∂P) ^ n := by
  have h := integral_fintype_prod_eq_prod (ι := Fin n) (𝕜 := ℝ) (μ := fun _ => P) (fun _ => g)
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem prod_int {R : Type} [MeasurableSpace R] (P : Measure R) [IsProbabilityMeasure P] {g : R → ℝ}
    (hg : Integrable g P) (n : ℕ) : Integrable (fun w : Fin n → R => ∏ i, g (w i)) (Measure.pi fun _ : Fin n => P) :=
  Integrable.fintype_prod (𝕜 := ℝ) (μ := fun _ => P) (f := fun _ => g) fun _ => hg

theorem prod_dens {R : Type} [MeasurableSpace R] (P : Measure R) [IsProbabilityMeasure P] {ℓ : R → ℝ}
    (mℓ : Measurable ℓ) (iℓ : Integrable ℓ P) (ℓ0 : ∀ y, 0 ≤ ℓ y)
    [IsProbabilityMeasure (P.withDensity fun y => ENNReal.ofReal (ℓ y))] {n : ℕ} {A : Set (Fin n → R)}
    (hA : MeasurableSet A) : (Measure.pi fun _ : Fin n => P.withDensity fun y => ENNReal.ofReal (ℓ y)) A
      = ENNReal.ofReal (∫ w in A, ∏ i, ℓ (w i) ∂(Measure.pi fun _ : Fin n => P)) := by
  rw [pi_withDensity P mℓ.ennreal_ofReal, withDensity_apply _ hA,
    ofReal_integral_eq_lintegral_ofReal (prod_int P iℓ n).integrableOn
      (.of_forall fun w => Finset.prod_nonneg fun i _ => ℓ0 _)]
  refine lintegral_congr fun w => ?_
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => ℓ0 _).symm

theorem pi_close {R : Type} [MeasurableSpace R] (P : Measure R) [IsProbabilityMeasure P] {ℓ : R → ℝ}
    (mℓ : Measurable ℓ) {ρ : ℝ} (hρ : ∀ y, |ℓ y - 1| ≤ ρ) (ℓ0 : ∀ y, 0 ≤ ℓ y) (h1 : ∫ y, ℓ y ∂P = 1) {n : ℕ}
    (small : n * ρ ^ 2 ≤ 1/10) {A : Set (Fin n → R)} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin n => P) A ≤
      (Measure.pi fun _ : Fin n => P.withDensity fun y => ENNReal.ofReal (ℓ y)) A + ENNReal.ofReal (1/3) := by
  have iℓ : Integrable ℓ P := Integrable.of_bound mℓ.aestronglyMeasurable (1 + ρ) (.of_forall fun y => by
    have h := abs_le.1 (hρ y)
    rw [Real.norm_of_nonneg (ℓ0 y)]; linarith)
  have iℓ2 : Integrable (fun y => ℓ y ^ 2) P :=
    Integrable.of_bound (mℓ.pow_const 2).aestronglyMeasurable ((1 + ρ)^2) (.of_forall fun y => by
      have h := abs_le.1 (hρ y)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (ℓ0 y) (by linarith) 2)
  have hp : IsProbabilityMeasure (P.withDensity fun y => ENNReal.ofReal (ℓ y)) := by
    constructor
    rw [withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal iℓ (.of_forall ℓ0), h1,
      ENNReal.ofReal_one]
  have es : (fun w : Fin n → R => (∏ i, ℓ (w i)) ^ 2) = fun w => ∏ i, ℓ (w i) ^ 2 := by
    funext w; exact (Finset.prod_pow _ _ _).symm
  have iΛ2 : Integrable (fun w : Fin n → R => (∏ i, ℓ (w i)) ^ 2) (Measure.pi fun _ : Fin n => P) := by
    rw [es]; exact prod_int P (g := fun y => ℓ y ^ 2) iℓ2 n
  have e1 : ∫ w, ∏ i, ℓ (w i) ∂(Measure.pi fun _ : Fin n => P) = 1 := by
    rw [prod_mean, h1, one_pow]
  have e2 : ∫ w, (∏ i, ℓ (w i)) ^ 2 ∂(Measure.pi fun _ : Fin n => P) ≤ 1 + 1/9 := by
    rw [es, prod_mean P (fun y => ℓ y ^ 2) n]
    exact pow_small (integral_nonneg fun y => sq_nonneg _) (sq_moment P mℓ hρ iℓ h1) small
  have key := moment_close _ (prod_int P iℓ n) iΛ2 e1 e2 (A := A)
  rw [prod_dens P mℓ iℓ ℓ0 hA, ← ENNReal.ofReal_add
    (setIntegral_nonneg hA fun w _ => Finset.prod_nonneg fun i _ => ℓ0 _) (by norm_num), ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal key

theorem audit_close {R A : Type} [MeasurableSpace R] [MeasurableSpace A] {n k : ℕ} (𝒜 : Audit R A n k) (P : Measure R)
    [IsProbabilityMeasure P] {ℓ : R → ℝ} (mℓ : Measurable ℓ) {ρ : ℝ} (hρ : ∀ y, |ℓ y - 1| ≤ ρ) (ℓ0 : ∀ y, 0 ≤ ℓ y)
    (h1 : ∫ y, ℓ y ∂P = 1) (small : n * ρ ^ 2 ≤ 1/10) {φ : R → A} (mφ : Measurable φ) {E : Set ℝ} (hE : MeasurableSet E) :
    𝒜.pr P φ E ≤ 𝒜.pr (P.withDensity fun y => ENNReal.ofReal (ℓ y)) φ E + ENNReal.ofReal (1/3) := by
  have m : MeasurableSet {y : 𝒜.Seed × (Fin n → R) | 𝒜.run y.1 y.2 (fun i => φ (y.2 i)) ∈ E} := by
    have : Measurable fun y : 𝒜.Seed × (Fin n → R) => 𝒜.run y.1 y.2 (fun i => φ (y.2 i)) :=
      𝒜.run_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk
        (Measurable.of_eval fun i => mφ.comp ((measurable_pi_apply i).comp measurable_snd))))
    exact this hE
  have iℓ : Integrable ℓ P := Integrable.of_bound mℓ.aestronglyMeasurable (1 + ρ) (.of_forall fun y => by
    have h := abs_le.1 (hρ y)
    rw [Real.norm_of_nonneg (ℓ0 y)]; linarith)
  have hp : IsProbabilityMeasure (P.withDensity fun y => ENNReal.ofReal (ℓ y)) := by
    constructor
    rw [withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal iℓ (.of_forall ℓ0), h1,
      ENNReal.ofReal_one]
  unfold Audit.pr
  rw [Measure.prod_apply m, Measure.prod_apply m]
  calc _ ≤ ∫⁻ s, ((Measure.pi fun _ : Fin n => P.withDensity fun y => ENNReal.ofReal (ℓ y))
        (Prod.mk s ⁻¹' {y : 𝒜.Seed × (Fin n → R) | 𝒜.run y.1 y.2 (fun i => φ (y.2 i)) ∈ E}) + ENNReal.ofReal (1/3)) ∂𝒜.ζ :=
        lintegral_mono fun s => pi_close P mℓ hρ ℓ0 h1 small (measurable_prodMk_left m)
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

def zeroAudit (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) {n k : ℕ} (h : k ≤ n) : RunAudit 𝒳 T n k where
  Seed := Unit
  mSeed := inferInstance
  ζ := Measure.dirac ()
  prob := inferInstance
  ask j hj _ := ⟨j, hj.trans_le h⟩
  ask_meas _ _ := measurable_const
  out _ := 0
  out_meas := measurable_const

theorem zeroAudit_pr {n k : ℕ} (h : k ≤ n) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (E : Set ℝ) :
    ((0:ℝ) ∉ E → (zeroAudit 𝒳 T h).pr μ p π E = 0) ∧ ((0:ℝ) ∈ E → (zeroAudit 𝒳 T h).pr μ p π E = 1) := by
  let 𝒜 := zeroAudit 𝒳 T h
  constructor
  · intro h0
    have : {y : 𝒜.Seed × (Fin n → 𝒳 × Path T) | 𝒜.run y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i)) ∈ E} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy => h0 hy
    exact (congrArg (𝒜.ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) this).trans measure_empty
  · intro h0
    have : {y : 𝒜.Seed × (Fin n → 𝒳 × Path T) | 𝒜.run y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i)) ∈ E} = Set.univ :=
      Set.eq_univ_of_forall fun y => h0
    exact (congrArg (𝒜.ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) this).trans measure_univ

section
variable {𝒢 : Class 𝒳 T} {W : Target 𝒳 T} {α β : ℝ} {n k : ℕ} {μ : Measure 𝒳} {p : Dyn 𝒳 T} {π : Pol 𝒳 T}

theorem le_shortfall [IsProbabilityMeasure μ] (W0 : ∀ μ p π, 0 ≤ W μ p π) (hβ : 0 ≤ β) (hkn : k ≤ n) {c : ℝ}
    (h : ∀ e, 0 ≤ e → ∀ 𝒜 : RunAudit 𝒳 T n k, HonestOn 𝒢 W α 𝒜 →
      ENNReal.ofReal (1 - β) ≤ 𝒜.pr μ p π {l | W μ p π - e ≤ l} → c ≤ e) :
    c ≤ shortfall 𝒢 W α β n k μ p π := by
  refine le_csInf ⟨W μ p π, W0 _ _ _, zeroAudit 𝒳 T hkn, fun μ' _ p' π' _ => ?_, ?_⟩ ?_
  · rw [(zeroAudit_pr hkn μ' p' π' _).1 (by change ¬ (W μ' p' π' < 0); exact not_lt.2 (W0 _ _ _))]; exact zero_le
  · rw [(zeroAudit_pr hkn μ p π _).2 (by change W μ p π - W μ p π ≤ 0; rw [sub_self])]
    rw [ENNReal.ofReal_le_one]; linarith
  · rintro e ⟨e0, 𝒜, h1, h2⟩; exact h e e0 𝒜 h1 h2

theorem shortfall_le {c : ℝ} (c0 : 0 ≤ c) (𝒜 : RunAudit 𝒳 T n k) (h1 : HonestOn 𝒢 W α 𝒜)
    (h2 : ENNReal.ofReal (1 - β) ≤ 𝒜.pr μ p π {l | W μ p π - c ≤ l}) : shortfall 𝒢 W α β n k μ p π ≤ c :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨c0, 𝒜, h1, h2⟩

theorem inspect_lower {𝒜 : RunAudit 𝒳 T n k} (hk : 1 ≤ k) {B : ℝ}
    (power : ∀ r : ℝ, 0 < r → r < 1 → ENNReal.ofReal (r ^ k) * 𝒜.pr μ p π {l | B + r * (W μ p π - B) < l} ≤ ENNReal.ofReal α)
    (hα : 0 < α) (hα' : α ≤ 1/4) (hβ' : β ≤ 1/4) {e : ℝ}
    (h : ENNReal.ofReal (1 - β) ≤ 𝒜.pr μ p π {l | W μ p π - e ≤ l}) : (W μ p π - B) / 2 * (1 / k) ≤ e := by
  by_contra hc
  push Not at hc
  have k0 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  let r : ℝ := 1 - 1 / (2 * k)
  have r1 : r < 1 := sub_lt_self _ (by positivity)
  have hk2 : 1 / (2 * (k:ℝ)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have r0 : 0 < r := by simp only [r]; linarith
  have bern : 1/2 ≤ r ^ k := by
    have := one_add_mul_le_pow (a := -(1 / (2 * (k:ℝ)))) (by linarith) k
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · field_simp; norm_num
    · simp only [r]; ring_nf
  have sub : {l : ℝ | W μ p π - e ≤ l} ⊆ {l | B + r * (W μ p π - B) < l} := by
    intro l hl
    have hl' : W μ p π - e ≤ l := hl
    change B + r * (W μ p π - B) < l
    have : B + r * (W μ p π - B) = W μ p π - (W μ p π - B) / 2 * (1 / k) := by
      simp only [r]; field_simp; ring
    rw [this]; linarith
  have h1 := (mul_le_mul_of_nonneg_left (h.trans (audit_pr_mono 𝒜 _ _ sub)) (zero_le (a := ENNReal.ofReal (r^k)))).trans
    (power r r0 r1)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hα.le] at h1
  nlinarith

theorem sample_lower [IsProbabilityMeasure μ] {𝒜 : RunAudit 𝒳 T n k} (hon : HonestOn 𝒢 W α 𝒜) (pos : Pos p π) {p' : Dyn 𝒳 T} (cls : 𝒢 μ p' π)
    {ρ : ℝ} (close : ∀ x w, |mass (p'.tab x) (π.tab x) w - mass (p.tab x) (π.tab x) w| ≤ ρ * mass (p.tab x) (π.tab x) w)
    (small : n * ρ ^ 2 ≤ 1/10) (hα : 0 < α) (hα' : α ≤ 1/4) (hβ' : β ≤ 1/4) {e : ℝ}
    (h : ENNReal.ofReal (1 - β) ≤ 𝒜.pr μ p π {l | W μ p π - e ≤ l}) : W μ p π - W μ p' π ≤ e := by
  by_contra hc
  push Not at hc
  let ℓ : 𝒳 × Path T → ℝ := fun y => mass (p'.tab y.1) (π.tab y.1) y.2 / mass (p.tab y.1) (π.tab y.1) y.2
  have mℓ : Measurable ℓ := meas_uncurry (f := fun x w => mass (p'.tab x) (π.tab x) w / mass (p.tab x) (π.tab x) w)
    fun w => (p'.mass_meas π w).div (p.mass_meas π w)
  have ℓ0 : ∀ y, 0 ≤ ℓ y := fun y => div_nonneg (mass_nonneg (p'.rows _) (π.rows _) _) (pos _ _).le
  have hρ : ∀ y, |ℓ y - 1| ≤ ρ := fun y => by
    have hp := pos y.1 y.2
    have : ℓ y - 1 = (mass (p'.tab y.1) (π.tab y.1) y.2 - mass (p.tab y.1) (π.tab y.1) y.2) / mass (p.tab y.1) (π.tab y.1) y.2 := by
      simp only [ℓ]; rw [sub_div, div_self hp.ne']
    rw [this, abs_div, abs_of_pos hp, div_le_iff₀ hp]; exact close y.1 y.2
  have e' : law μ p' π = (law μ p π).withDensity fun y => ENNReal.ofReal (ℓ y) := by
    have m1 : Measurable fun y : 𝒳 × Path T => ENNReal.ofReal (mass (p.tab y.1) (π.tab y.1) y.2) :=
      meas_uncurry (f := fun x w => ENNReal.ofReal (mass (p.tab x) (π.tab x) w)) fun w => (p.mass_meas π w).ennreal_ofReal
    unfold law
    rw [← withDensity_mul _ m1 mℓ.ennreal_ofReal]
    congr 1; funext y
    change _ = ENNReal.ofReal (mass (p.tab y.1) (π.tab y.1) y.2) * ENNReal.ofReal (ℓ y)
    rw [← ENNReal.ofReal_mul (pos y.1 y.2).le]
    simp only [ℓ]; rw [mul_div_cancel₀ _ (pos y.1 y.2).ne']
  have h1 : ∫ y, ℓ y ∂(law μ p π) = 1 := by
    have hp : ∫⁻ y, ENNReal.ofReal (ℓ y) ∂(law μ p π) = 1 := by
      have : law μ p' π Set.univ = 1 := measure_univ
      rwa [e', withDensity_apply _ .univ, setLIntegral_univ] at this
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall ℓ0) mℓ.aestronglyMeasurable, hp, ENNReal.toReal_one]
  have mφ : Measurable fun y : 𝒳 × Path T => π.tab y.1 := π.meas.comp measurable_fst
  have key := audit_close 𝒜 (law μ p π) mℓ hρ ℓ0 h1 small mφ (E := {l | W μ p' π < l}) measurableSet_Ioi
  rw [← e'] at key
  have sub : {l : ℝ | W μ p π - e ≤ l} ⊆ {l | W μ p' π < l} := fun l hl => by
    have hl' : W μ p π - e ≤ l := hl
    change W μ p' π < l; linarith
  have h2 := (h.trans (audit_pr_mono 𝒜 _ _ sub)).trans (key.trans (add_le_add_left (hon μ p' π cls) _))
  rw [← ENNReal.ofReal_add hα.le (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith

end

theorem budgetCount : BudgetCount := by
  intro 𝒳 _ _ T s q μ _ hs p π α β n k 𝒜 hon V₀ h1 h2 hα hαβ hpow
  set B := B₀ s q μ p π
  set v := V s q μ p π
  have d1 : 0 < V₀ - B := by linarith
  have d2 : 0 < v - B := by linarith
  let r : ℝ := (V₀ - B) / (v - B)
  have r0 : 0 < r := div_pos d1 d2
  have r1 : r < 1 := (div_lt_one d2).2 (by linarith)
  have key := budgetPower 𝒳 T s q μ hs p π α n k 𝒜 hon r r0 r1
  have e : B + r * (v - B) = V₀ := by simp only [r]; field_simp; ring
  change ENNReal.ofReal (r^k) * 𝒜.pr μ p π {l | B + r * (v - B) < l} ≤ _ at key
  rw [e] at key
  have h3 := (mul_le_mul_of_nonneg_left hpow (zero_le (a := ENNReal.ofReal (r^k)))).trans key
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hα.le] at h3
  have b0 : 0 < 1 - β := by linarith
  have l1 : 0 < Real.log ((v - B) / (V₀ - B)) := Real.log_pos ((one_lt_div d1).2 (by linarith))
  rw [div_le_iff₀ l1, ← Real.log_pow]
  refine Real.log_le_log (by positivity) ?_
  have e2 : (v - B) / (V₀ - B) = r⁻¹ := by simp only [r]; rw [inv_div]
  rw [e2, inv_pow, div_le_iff₀ hα, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

end Full
