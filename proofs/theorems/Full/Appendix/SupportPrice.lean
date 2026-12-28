import Full.Appendix.SupportRate
import Full.Pairs

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem sb_mono {Q : (k : ℕ) → Fin k → ℝ → Bool} {s : Start 𝒳} {q : Dyn 𝒳 T} {α β e e' : ℝ} (h : e ≤ e') {n k : ℕ} {hk : k ≤ n}
    {μ : Measure 𝒳} {p : Dyn 𝒳 T} {π : Pol 𝒳 T} (hc : CodeRule Q s q α β e n k hk μ p π) : CodeRule Q s q α β e' n k hk μ p π := by
  obtain ⟨L, h1, h2, h3⟩ := hc
  refine ⟨L, h1, h2, h3.trans (measure_mono fun w hw => ?_)⟩
  exact (sub_le_sub_left h _).trans hw

def sbK (q : Dyn 𝒳 T) (γ : Pol 𝒳 T) (g : 𝒳 × Path T → ℝ) (x : 𝒳) : ℝ := ∑ w, mass (q.tab x) (γ.tab x) w * g (x, w)

theorem sbK_meas (q : Dyn 𝒳 T) (γ : Pol 𝒳 T) {g : 𝒳 × Path T → ℝ} (mg : Measurable g) : Measurable (sbK q γ g) :=
  Finset.measurable_fun_sum _ fun w _ => (q.mass_meas γ w).mul (slice_meas mg w)

theorem sbK_mem (q : Dyn 𝒳 T) (γ : Pol 𝒳 T) {g : 𝒳 × Path T → ℝ} (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) (x : 𝒳) :
    sbK q γ g x ∈ Set.Icc (0:ℝ) 1 := by
  have z0 := mass_nonneg (q.rows x) (γ.rows x)
  refine ⟨Finset.sum_nonneg fun w _ => mul_nonneg (z0 w) (hg _).1, ?_⟩
  rw [← mass_sum T _ _ (q.rows x) (γ.rows x)]
  exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (z0 w) (hg _).2

theorem sb_price {s : Start 𝒳} (hs : s.Prob) (q : Dyn 𝒳 T) (γ : Pol 𝒳 T) {g : 𝒳 × Path T → ℝ} (mg : Measurable g)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    ∫ y, g y * (1 - sbR π γ y) ∂(law μ p π) - ∫ x, sbK q γ g x ∂(s.law μ) ≤ V s q μ p π := by
  haveI := sb_lawprob hs μ
  have hr := sbR_mem π γ
  have mh : Measurable fun y => g y * (1 - sbR π γ y) := mg.mul (measurable_const.sub (sbR_meas π γ))
  have hh : ∀ y, g y * (1 - sbR π γ y) ∈ Set.Icc (0:ℝ) 1 := fun y =>
    ⟨mul_nonneg (hg y).1 (by linarith [(hr y).2]), mul_le_one_real (hg y).2 (by linarith [(hr y).2]) (by linarith [(hr y).1])⟩
  have h1 := test_le_tv (law μ p π) (law (s.law μ) q π) mh hh
  have h2 : ∫ y, g y * (1 - sbR π γ y) ∂(law (s.law μ) q π) ≤ ∫ x, sbK q γ g x ∂(s.law μ) := by
    rw [int_law (s.law μ) q π mh fun y => unit_abs (hh y)]
    refine integral_mono (unit_int (sbK_meas q π mh) (sbK_mem q π hh) _) (unit_int (sbK_meas q γ mg) (sbK_mem q γ hg) _) fun x => ?_
    refine Finset.sum_le_sum fun w _ => ?_
    have c := sbR_cut π γ (x, w)
    have q0 := fac_nonneg false T _ (q.rows x) w
    have e1 : mass (q.tab x) (π.tab x) w * (g (x, w) * (1 - sbR π γ (x, w)))
        = fac false T (q.tab x) w * g (x, w) * (sbD π (x, w) * (1 - sbR π γ (x, w))) := by unfold mass sbD; ring
    have e2 : mass (q.tab x) (γ.tab x) w * g (x, w) = fac false T (q.tab x) w * g (x, w) * sbD γ (x, w) := by unfold mass sbD; ring
    rw [e1, e2, c]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg q0 (hg _).1)
  exact (sub_le_sub_left h2 _).trans h1

theorem sbcharge_mean {s : Start 𝒳} {c : 𝒳 → ℝ} (mc : Measurable c) (hc : ∀ x, c x ∈ Set.Icc (0:ℝ) 1)
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    ∫ y, charge s c y.1 ∂(law μ p π) = ∫ x, c x ∂(s.law μ) := by
  cases s with
  | generated ν => change ∫ _y, (∫ x, c x ∂ν) ∂(law μ p π) = ∫ x, c x ∂ν; simp
  | recorded =>
    change ∫ y, c y.1 ∂(law μ p π) = ∫ x, c x ∂μ
    rw [int_law μ p π (g := fun y => c y.1) (mc.comp measurable_fst) fun y => unit_abs (hc y.1)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ∑ w, mass (p.tab x) (π.tab x) w * c x = c x
    rw [← Finset.sum_mul, mass_sum T _ _ (p.rows x) (π.rows x), one_mul]

theorem sb_dev {φ : 𝒳 × Path T → ℝ} (mφ : Measurable φ) (φ1 : ∀ y, |φ y| ≤ 1) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (P : Measure (𝒳 × Path T)) [IsProbabilityMeasure P] :
    (Measure.pi fun _ : Fin n => P) {w | Real.sqrt (1 / δ) * (1 / Real.sqrt n) ≤ |sbAvg φ w - ∫ y, φ y ∂P|} ≤ ENNReal.ofReal δ := by
  have ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := cheb_avg (ι := Fin n) P mφ one_pos φ1 hδ
  simp only [one_mul, Fintype.card_fin] at h
  have e : Real.sqrt (1 / (δ * n)) = Real.sqrt (1 / δ) * (1 / Real.sqrt n) := by
    rw [one_div δ, one_div (δ * n), one_div (Real.sqrt n), mul_inv, Real.sqrt_mul (by positivity), Real.sqrt_inv (n:ℝ)]
  rw [e] at h; exact h

theorem sb_dev_up {φ : 𝒳 × Path T → ℝ} (mφ : Measurable φ) (φ1 : ∀ y, |φ y| ≤ 1) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (P : Measure (𝒳 × Path T)) [IsProbabilityMeasure P] :
    (Measure.pi fun _ : Fin n => P) {w | ∫ y, φ y ∂P + Real.sqrt (1 / δ) * (1 / Real.sqrt n) < sbAvg φ w} ≤ ENNReal.ofReal δ := by
  refine (measure_mono fun w hw => ?_).trans (sb_dev mφ φ1 hδ hn P)
  have hw' : ∫ y, φ y ∂P + Real.sqrt (1 / δ) * (1 / Real.sqrt n) < sbAvg φ w := hw
  change Real.sqrt (1 / δ) * (1 / Real.sqrt n) ≤ |sbAvg φ w - ∫ y, φ y ∂P|
  have := le_abs_self (sbAvg φ w - ∫ y, φ y ∂P); linarith

theorem sb_dev_lo {φ : 𝒳 × Path T → ℝ} (mφ : Measurable φ) (φ1 : ∀ y, |φ y| ≤ 1) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (P : Measure (𝒳 × Path T)) [IsProbabilityMeasure P] :
    (Measure.pi fun _ : Fin n => P) {w | sbAvg φ w < ∫ y, φ y ∂P - Real.sqrt (1 / δ) * (1 / Real.sqrt n)} ≤ ENNReal.ofReal δ := by
  refine (measure_mono fun w hw => ?_).trans (sb_dev mφ φ1 hδ hn P)
  have hw' : sbAvg φ w < ∫ y, φ y ∂P - Real.sqrt (1 / δ) * (1 / Real.sqrt n) := hw
  change Real.sqrt (1 / δ) * (1 / Real.sqrt n) ≤ |sbAvg φ w - ∫ y, φ y ∂P|
  have := neg_le_abs (sbAvg φ w - ∫ y, φ y ∂P); linarith

theorem sb_upper [StandardBorelSpace 𝒳] {s : Start 𝒳} (hs : s.Prob) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (γ : Pol 𝒳 T)
    {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → ∀ hk : k ≤ n, CodeRule sbQ s q α β (C * rate n k) n k hk μ p γ := by
  haveI := sb_lawprob hs μ
  obtain ⟨g, mg, hg, -, eV⟩ := best_event μ (s.law μ) q p γ
  have mK := sbK_meas q γ mg
  have hK := sbK_mem q γ hg
  have mc := charge_meas s mK
  have hc := charge_mem s hs mK hK
  let φ : 𝒳 × Path T → ℝ := fun y => g y - charge s (sbK q γ g) y.1
  have mφ : Measurable φ := mg.sub (mc.comp measurable_fst)
  have φ1 : ∀ y, |φ y| ≤ 1 := fun y => (diff_unit (hg y) (hc y.1)).2
  have φm : ∀ (μ' : Measure 𝒳) [IsProbabilityMeasure μ'] (p' : Dyn 𝒳 T) (π' : Pol 𝒳 T),
      ∫ y, φ y ∂(law μ' p' π') = ∫ y, g y ∂(law μ' p' π') - ∫ x, sbK q γ g x ∂(s.law μ') := fun μ' _ p' π' => by
    rw [← sbcharge_mean (s := s) mK hK μ' p' π']
    exact integral_sub (unit_int mg hg _) (unit_int (mc.comp measurable_fst) (fun y => hc y.1) _)
  obtain ⟨C, C0, hC⟩ := sb_rule hs q μ p γ (S := Set.univ) .univ mφ (fun μ' _ p' π' => by
      have h1 := sb_price hs q γ mg hg μ' p' π'
      have hr := sbR_mem π' γ
      have ir := unit_int (sbR_meas π' γ) hr (law μ' p' π')
      have ig := unit_int mg hg (law μ' p' π')
      have h2 : ∫ y, g y ∂(law μ' p' π') - ∫ y, sbX Set.univ π' γ y ∂(law μ' p' π')
          ≤ ∫ y, g y * (1 - sbR π' γ y) ∂(law μ' p' π') := by
        have eX : sbX Set.univ π' γ = sbR π' γ := by funext y; unfold sbX; simp
        rw [eX, ← integral_sub ig ir]
        have hh : ∀ y, g y * (1 - sbR π' γ y) ∈ Set.Icc (0:ℝ) 1 := fun y =>
          ⟨mul_nonneg (hg y).1 (by linarith [(hr y).2]), mul_le_one_real (hg y).2 (by linarith [(hr y).2]) (by linarith [(hr y).1])⟩
        refine integral_mono (ig.sub ir) (unit_int (mg.mul (measurable_const.sub (sbR_meas π' γ))) hh _) fun y => ?_
        · change g y - sbR π' γ y ≤ g y * (1 - sbR π' γ y)
          nlinarith [(hg y).2, (hr y).1]
      rw [φm]; linarith)
    (by
      rw [φm, int_law μ p γ mg fun y => unit_abs (hg y)]
      exact eV.le) (by simp) hα hα1 hβ hβ1
    (dev := fun n => Real.sqrt (1 / (α / 2)) * (1 / Real.sqrt n)) (dev' := fun n => Real.sqrt (1 / (β / 2)) * (1 / Real.sqrt n))
    (fun n hn P _ => sb_dev_up mφ φ1 (by positivity : 0 < α / 2) hn P)
    (fun n hn P _ => sb_dev_lo mφ φ1 (by positivity : 0 < β / 2) hn P)
    (fun n _ => by positivity)
  refine ⟨Real.sqrt (1 / (α / 2)) + Real.sqrt (1 / (β / 2)) + C, by positivity, fun n k k1 hk => sb_mono ?_ (hC n k k1 hk)⟩
  unfold rate
  have a : 0 ≤ Real.sqrt (1 / (α / 2)) + Real.sqrt (1 / (β / 2)) := by positivity
  have b1 : 0 ≤ 1 / Real.sqrt n := by positivity
  have b2 : 0 ≤ 1 / (k:ℝ) := by positivity
  nlinarith [mul_nonneg a b2, mul_nonneg C0.le b1]

end Full
