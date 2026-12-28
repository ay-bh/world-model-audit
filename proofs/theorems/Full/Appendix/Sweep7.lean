import Full.Appendix.Sweep6

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section audit
variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree} {n : ℕ}

def sw_audit {U : Type} [MeasurableSpace U] (ζ : Measure U) [IsProbabilityMeasure ζ] (t : Fin n → ℝ)
    {L : U × ((Fin n → 𝒳 × Path T) × (Fin n → Bool)) → ℝ} (hL : Measurable L) : RunAudit 𝒳 T n n where
  Seed := U
  mSeed := inferInstance
  ζ := ζ
  prob := inferInstance
  ask j hj _ := ⟨j, hj⟩
  ask_meas _ _ := measurable_const
  out q := L (q.1, (q.2.1, fun i => decide (t i < fac true T (q.2.2 i) (q.2.1 i).2)))
  out_meas := by
    refine hL.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun i => ?_)))
    have h1 : Measurable fun q : U × (Fin n → 𝒳 × Path T) × (Fin n → Tab T) => q.2.2 i :=
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have h2 : Measurable fun q : U × (Fin n → 𝒳 × Path T) × (Fin n → Tab T) => (q.2.1 i).2 :=
      measurable_snd.comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
    have h3 : Measurable fun y : Tab T × Path T => fac true T y.1 y.2 := meas_uncurry fun w => fac_meas true T w
    have h4 : Measurable fun q : U × (Fin n → 𝒳 × Path T) × (Fin n → Tab T) => fac true T (q.2.2 i) (q.2.1 i).2 := h3.comp (h1.prodMk h2)
    refine measurable_to_bool ?_
    have e : (fun q : U × (Fin n → 𝒳 × Path T) × (Fin n → Tab T) => decide (t i < fac true T (q.2.2 i) (q.2.1 i).2)) ⁻¹' {true}
        = {q | t i < fac true T (q.2.2 i) (q.2.1 i).2} := by ext q; simp
    rw [e]; exact measurableSet_lt measurable_const h4

theorem sw_audit_pr {U : Type} [MeasurableSpace U] (ζ : Measure U) [IsProbabilityMeasure ζ] (t : Fin n → ℝ)
    {L : U × ((Fin n → 𝒳 × Path T) × (Fin n → Bool)) → ℝ} (hL : Measurable L) (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (E : Set ℝ) :
    (sw_audit ζ t hL).pr μ p π E = (ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) {y | L (y.1, y.2, allBits t π y.2) ∈ E} := by
  let 𝒞 := sw_audit ζ t hL
  have e : ∀ y : 𝒞.Seed × (Fin n → 𝒳 × Path T), 𝒞.run y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i))
      = L (y.1, y.2, allBits t π y.2) := by
    intro y
    refine congrArg L (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
    have h1 := BitRule.fixed_replies 𝒞 (fun j hj => ⟨j, hj⟩) (fun _ _ _ => rfl) y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i)) n le_rfl i
    change decide (t i < fac true T (𝒞.replies y.1 y.2 _ n le_rfl i) (y.2 i).2) = _
    rw [h1]; rfl
  change (𝒞.ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) {y | 𝒞.run y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i)) ∈ E} = _
  simp_rw [e]; rfl

theorem sw_shortfall_le {t : Fin n → ℝ} {W : Target 𝒳 T} {α β : ℝ} {μ : Measure 𝒳} {p : Dyn 𝒳 T} {π : Pol 𝒳 T} {e : ℝ} (e0 : 0 ≤ e)
    {U : Type} [MeasurableSpace U] (ζ : Measure U) [IsProbabilityMeasure ζ] {L : U × ((Fin n → 𝒳 × Path T) × (Fin n → Bool)) → ℝ}
    (hL : Measurable L) (h1 : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
      (ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) {y | W μ p π < L (y.1, y.2, allBits t π y.2)} ≤ ENNReal.ofReal α)
    (h2 : ENNReal.ofReal (1 - β) ≤ (ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) {y | W μ p π - e ≤ L (y.1, y.2, allBits t π y.2)}) :
    shortfall .all W α β n n μ p π ≤ e :=
  shortfall_le e0 (sw_audit ζ t hL) (fun μ _ p π _ => by rw [sw_audit_pr]; exact h1 μ p π) (by rw [sw_audit_pr]; exact h2)

theorem sw_bitShort_mem {t : Fin n → ℝ} {W : Target 𝒳 T} {α β : ℝ} {μ : Measure 𝒳} [IsProbabilityMeasure μ] {p : Dyn 𝒳 T} {π : Pol 𝒳 T} {e : ℝ} (e0 : 0 ≤ e)
    {L : (Fin n → 𝒳 × Path T) × (Fin n → Bool) → ℝ} (hL : Measurable L)
    (h1 : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
      (Measure.pi fun _ : Fin n => law μ p π) {w | W μ p π < L (w, allBits t π w)} ≤ ENNReal.ofReal α)
    (h2 : ENNReal.ofReal (1 - β) ≤ (Measure.pi fun _ : Fin n => law μ p π) {w | W μ p π - e ≤ L (w, allBits t π w)}) :
    0 ≤ e ∧ ∃ (U : Type) (_ : MeasurableSpace U) (ζ : Measure U) (_ : IsProbabilityMeasure ζ)
    (L : U × ((Fin n → 𝒳 × Path T) × (Fin n → Bool)) → ℝ), Measurable L ∧
    (∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T),
      (ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) {y | W μ p π < L (y.1, y.2, allBits t π y.2)} ≤ ENNReal.ofReal α) ∧
    ENNReal.ofReal (1 - β) ≤ (ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) {y | W μ p π - e ≤ L (y.1, y.2, allBits t π y.2)} := by
  have key : ∀ (Q : Measure (Fin n → 𝒳 × Path T)) [SFinite Q] (A : Set (Fin n → 𝒳 × Path T)),
      ((Measure.dirac ()).prod Q) {y : Unit × (Fin n → 𝒳 × Path T) | y.2 ∈ A} = Q A := fun Q _ A => by
    have : {y : Unit × (Fin n → 𝒳 × Path T) | y.2 ∈ A} = Set.univ ×ˢ A := by ext y; simp
    rw [this, Measure.prod_prod, measure_univ, one_mul]
  refine ⟨e0, Unit, inferInstance, Measure.dirac (), inferInstance, fun y => L y.2, hL.comp measurable_snd, fun μ' _ p' π' => ?_, ?_⟩
  · exact (key (Measure.pi fun _ : Fin n => law μ' p' π') {w | W μ' p' π' < L (w, allBits t π' w)}).trans_le (h1 μ' p' π')
  · exact h2.trans (key (Measure.pi fun _ : Fin n => law μ p π) {w | W μ p π - e ≤ L (w, allBits t π w)}).ge

end audit

def sw_C (α β M : ℝ) : ℝ := Real.sqrt (1 / (β / 2)) + Real.sqrt (1 / (α / 2)) + 16 / β + 32 / α + 5 * M

theorem sw_sqrt_split {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : Real.sqrt (1 / (δ * n)) = Real.sqrt (1 / δ) * (1 / Real.sqrt n) := by
  rw [one_div, mul_inv, Real.sqrt_mul (inv_nonneg.2 hδ.le), Real.sqrt_inv (n:ℝ), one_div, one_div]

theorem sweepRate : SweepRate := by
  intro T s hs q p π hq hp hπ posq posp hne α β hα hα' hβ hβ' V0
  have sl : s.law unif = unif := by rcases hs with rfl | rfl <;> rfl
  have sP : s.Prob := by
    rintro ν rfl
    rcases hs with h | h
    · cases h; infer_instance
    · cases h
  obtain ⟨c, c0, hc⟩ := tv_sample (s := s) (μ := unif) sl hq hp hπ posp hα hα' hβ.le hβ' V0
  obtain ⟨q₀, hq⟩ := hq
  obtain ⟨p₀, hp⟩ := hp
  obtain ⟨π₀, hπ⟩ := hπ
  let M : ℝ := Fintype.card (Path T)
  have M0 : 0 ≤ M := Nat.cast_nonneg _
  have C0 : 0 < sw_C α β M := by unfold sw_C; positivity
  let f₀ : Path T → ℝ := fun w => if mass q₀ π₀ w < mass p₀ π₀ w then 1 else 0
  let f : unitInterval × Path T → ℝ := fun y => f₀ y.2
  let G : unitInterval × Path T → ℝ := fun y => fac true T π₀ y.2
  have mf : Measurable f := (measurable_of_countable f₀).comp measurable_snd
  have mG : Measurable G := (measurable_of_countable (fac true T π₀)).comp measurable_snd
  have hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1 := fun y => by simp only [f, f₀]; split_ifs <;> simp
  have rπ : Rows true T π₀ := hπ 0 ▸ π.rows 0
  have hG : ∀ y, G y ∈ Set.Icc (0:ℝ) 1 := fun y => ⟨fac_nonneg _ _ _ rπ _, fac_le_one _ _ _ rπ _⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ∑ w, fac false T q₀ w * (fac true T π₀ w * f₀ w) := ⟨_, rfl⟩
  have ck : ∀ x, sw_c0 q f G x = κ := fun x => by unfold sw_c0; rw [hq, hκ]
  have GD : ∀ y, sw_D π y = G y := fun y => by simp only [sw_D, G]; rw [hπ]
  have eV : V s q unif p π = ∫ x, sw_J f G p π x ∂unif - κ := by
    have : ∀ x, sw_J f G p π x = ∑ w, fac false T p₀ w * (fac true T π₀ w * f₀ w) := fun x => by
      unfold sw_J; simp_rw [GD, min_self]; rw [hp]
    simp_rw [this]
    rw [tv_design sl hq hp hπ, integral_const, probReal_univ, one_smul, hκ, ← Finset.sum_sub_distrib]
    unfold ftv
    refine Finset.sum_congr rfl fun w _ => ?_
    change max (fac false T p₀ w * fac true T π₀ w - fac false T q₀ w * fac true T π₀ w) 0 = _
    by_cases h : mass q₀ π₀ w < mass p₀ π₀ w
    · have h' : fac false T q₀ w * fac true T π₀ w < fac false T p₀ w * fac true T π₀ w := h
      have : f₀ w = 1 := ite_eq_left h
      rw [this, max_eq_left (by linarith)]; ring
    · have h' : ¬ fac false T q₀ w * fac true T π₀ w < fac false T p₀ w * fac true T π₀ w := h
      have : f₀ w = 0 := ite_eq_right h
      rw [this, max_eq_right (by linarith)]; ring
  have mem : ∀ n : ℕ, 2 ≤ n → _ := fun n hn => sw_bitShort_mem (n := n) (t := sweepThr n) (W := V s q) (α := α) (β := β) (μ := unif) (p := p) (π := π)
    (e := sw_C α β M * (1 / Real.sqrt n)) (by positivity) (L := sw_one α κ n f G) (sw_one_meas mf mG α κ n)
    (fun μ _ p π => sw_one_honest mf mG hf hG hn sP ck hα μ p π) (sw_one_power mf mG hf hG hn hβ unif p π (by
      have n0 : (0:ℝ) < n := by have := sw_n2 hn; linarith
      obtain ⟨r1, r2⟩ := sw_b_rate hn
      have r3 := sw_log_le hn
      have h1 := sw_lower mf mG hf hG hn unif p π
      have h2 : ∫ y, sw_A n f G y ∂(law unif p π) - ∫ y, sw_H n f G π y ∂(law unif p π) ≤ sw_b n := by
        have iA := unit_int (sw_A_meas mf mG n) (sw_A_mem (G := G) hf n) (law unif p π)
        have iH := unit_int (sw_H_meas mf mG n π) (sw_H_mem hf hG hn π) (law unif p π)
        rw [← integral_sub iA iH]
        refine (integral_mono (iA.sub iH) (integrable_const (sw_b n)) fun y => ?_).trans (by simp)
        change sw_A n f G y - sw_A n f G y * sw_c n (sw_D π y) (G y) ≤ sw_b n
        rw [GD]
        unfold sw_A
        split_ifs with h
        · have k1 := sw_c_self hn (hG y).2 h
          have k2 := sw_c_mem hn (hG y).2 (hG y).1
          nlinarith [(hf y).1, (hf y).2, mul_nonneg (sub_nonneg.2 (hf y).2) (sub_nonneg.2 k2.2)]
        · rw [zero_mul, sub_zero]; exact (sw_b_mem hn).1
      set EA := ∫ y, sw_A n f G y ∂(law unif p π) with hEA
      set EH := ∫ y, sw_H n f G π y ∂(law unif p π) with hEH
      have h3 : EH ≤ EA := by
        refine integral_mono (unit_int (sw_H_meas mf mG n π) (sw_H_mem hf hG hn π) _) (unit_int (sw_A_meas mf mG n) (sw_A_mem (G := G) hf n) _) fun y => ?_
        exact mul_le_of_le_one_right (sw_A_mem hf n y).1 (sw_c_mem hn (sw_D_mem π y).2 (hG y).1).2
      rw [sw_sqrt_split (half_pos hβ), sw_sqrt_split (half_pos hα), eV]
      generalize 1 / Real.sqrt n = r at *
      have h4 : (2 * ((n * (EA - EH)) / (β / 2)) + 4 * (2 * Real.log n) / (α / 2)) / n = 4 / β * (EA - EH) + 16 / α * (Real.log n / n) := by
        field_simp; ring
      rw [h4]
      have h5 : 4 / β * (EA - EH) ≤ 4 / β * (4 * r) := mul_le_mul_of_nonneg_left (h2.trans r1) (by positivity)
      have h6 : 16 / α * (Real.log n / n) ≤ 16 / α * (2 * r) := mul_le_mul_of_nonneg_left r3 (by positivity)
      have h7 : M * (sw_b n + 1 / n) ≤ M * (5 * r) := mul_le_mul_of_nonneg_left (by linarith) M0
      have h8 : sw_C α β M * r = Real.sqrt (1 / (β / 2)) * r + Real.sqrt (1 / (α / 2)) * r + 4 / β * (4 * r) + 16 / α * (2 * r) + M * (5 * r) := by
        unfold sw_C; ring
      rw [h8]
      change _ - M * _ ≤ _ at h1
      linarith))
  refine ⟨c, sw_C α β M, c0, C0, fun n hn => ⟨?_, ?_⟩⟩
  · refine le_csInf ⟨_, mem n hn⟩ ?_
    rintro e ⟨e0, U, _, ζ, _, L, hL, h1, h2⟩
    exact (hc n n (by omega) le_rfl).trans (sw_shortfall_le e0 ζ hL h1 h2)
  · exact csInf_le ⟨0, fun _ h => h.1⟩ (mem n hn)

end Full
