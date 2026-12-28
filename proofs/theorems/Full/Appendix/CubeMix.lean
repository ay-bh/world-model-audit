import Full.Appendix.CubeSys
import Full.SmoothLow

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

theorem sq_repeat {𝒳 Ω : Type} [MeasurableSpace 𝒳] [MeasurableSpace Ω] {n N : ℕ} (P : Measure (𝒳 × Ω)) [IsProbabilityMeasure P]
    {F : Set 𝒳} (hF : MeasurableSet F) {cell : 𝒳 → Fin N} (hc : Measurable cell) {δ : ℝ≥0∞} (hδ : ∀ c, P (Prod.fst ⁻¹' reg F cell c) ≤ δ) :
    (Measure.pi fun _ : Fin n => P) (Good F cell)ᶜ ≤ (∑ i : Fin n, (i : ℕ) : ℕ) * δ := by
  classical
  let B : Fin N → Set (𝒳 × Ω) := fun c => Prod.fst ⁻¹' reg F cell c
  have mB : ∀ c, MeasurableSet (B c) := fun c => measurable_fst (reg_meas hF hc c)
  have sub : (Good F cell : Set (Fin n → 𝒳 × Ω))ᶜ ⊆
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ c : Fin N, {w | j < i ∧ w i ∈ B c ∧ w j ∈ B c} := by
    intro w hw
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq] at hw
    push Not at hw
    obtain ⟨i, j, hij, hi, hj, h⟩ := hw
    simp only [Set.mem_iUnion]
    rcases lt_or_gt_of_ne hij with l | l
    · exact ⟨j, i, cell (w j).1, l, ⟨hj, rfl⟩, hi, h⟩
    · exact ⟨i, j, cell (w j).1, l, ⟨hi, h⟩, hj, rfl⟩
  have pair : ∀ i j : Fin n, ∀ c : Fin N, (Measure.pi fun _ : Fin n => P)
      {w | j < i ∧ w i ∈ B c ∧ w j ∈ B c} ≤ if j < i then P (B c) * δ else 0 := by
    intro i j c
    by_cases hij : j < i
    swap
    · simp [hij]
    rw [ite_eq_left hij]
    have ind : IndepFun (fun w : Fin n → 𝒳 × Ω => w i) (fun w => w j)
        (Measure.pi fun _ : Fin n => P) :=
      (iIndepFun_pi (X := fun _ (u : 𝒳 × Ω) => u) fun _ => aemeasurable_id).indepFun hij.ne'
    have := ind.measure_inter_preimage_eq_mul (B c) (B c) (mB c) (mB c)
    calc _ = (Measure.pi fun _ : Fin n => P)
          ((fun w : Fin n → 𝒳 × Ω => w i) ⁻¹' B c ∩ (fun w => w j) ⁻¹' B c) := by
          congr 1; ext w; simp [hij]
      _ = P (B c) * P (B c) := by
          rw [this, (measurePreserving_eval (fun _ : Fin n => P) i).measure_preimage
            (mB c).nullMeasurableSet, (measurePreserving_eval (fun _ : Fin n => P) j).measure_preimage
            (mB c).nullMeasurableSet]
      _ ≤ _ := by gcongr; exact hδ c
  have tot : ∑ c, P (B c) ≤ 1 := by
    rw [← measure_biUnion_finset (s := Finset.univ) (fun c _ d _ h => ?_) (fun c _ => mB c)]
    · exact prob_le_one
    · refine Set.disjoint_left.2 fun y hy hy' => h ?_
      exact hy.2.symm.trans hy'.2
  have cnt : ∀ i : Fin n, ∑ j : Fin n, (if j < i then δ else 0) = ((i : ℕ) : ℝ≥0∞) * δ := fun i => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have : Finset.univ.filter (fun j : Fin n => j < i) = Finset.Iio i := by ext j; simp
    rw [this, Fin.card_Iio]
  calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ c : Fin N, (if j < i then P (B c) * δ else 0) := by
        refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
        refine Finset.sum_le_sum fun i _ => (measure_iUnion_fintype_le _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => (measure_iUnion_fintype_le _ _).trans ?_
        exact Finset.sum_le_sum fun c _ => pair i j c
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (if j < i then δ else 0) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases h : j < i
        · simp only [h, ite_true]
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left zero_le tot
        · simp [h]
    _ = _ := by
        simp_rw [cnt]
        rw [← Finset.sum_mul]; push_cast; rfl

def sq_fair : Measure Bool := ENNReal.ofReal (1/2) • Measure.dirac true + ENNReal.ofReal (1/2) • Measure.dirac false

theorem sq_fair_lint (f : Bool → ℝ≥0∞) : ∫⁻ u, f u ∂sq_fair = ENNReal.ofReal (1/2) * f true + ENNReal.ofReal (1/2) * f false := by
  unfold sq_fair
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]; rfl

instance : IsProbabilityMeasure sq_fair := ⟨by
  have := sq_fair_lint fun _ => 1
  rw [lintegral_one] at this
  rw [this, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

theorem sg_sgn (u : Bool) : Sgn (sg u) := by
  cases u
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

theorem sg_sq (u : Bool) : sg u ^ 2 = 1 := by cases u <;> simp [sg]

variable {m : ℕ}

theorem sq_ordinary (hm : m ≠ 0) (hs : ∀ c : Fin m → Bool, Sgn ((fun _ => 0) c)) {n : ℕ} (𝒜 : RunAudit (Cub m) Single n 0) {E : Set ℝ} (hE : MeasurableSet E) {α : ℝ≥0∞}
    (h : ∀ a : (Fin m → Bool) → Bool, 𝒜.pr volume (sq_dyn hm (fun c => sg (a c)) fun c => sg_sgn (a c)) (sq_pol hm (fun c => sg (a c)) fun c => sg_sgn (a c)) E ≤ α) :
    𝒜.pr volume (sq_dyn hm (fun _ => 0) hs) (sq_pol hm (fun _ => 0) hs) E ≤ α + (∑ i : Fin n, (i : ℕ) : ℕ) * ENNReal.ofReal ((1/2) ^ m) := by
  let p := sq_dyn hm (fun _ => 0) hs
  let π := sq_pol hm (fun _ => 0) hs
  let ζ : Cub m → Bool → Path Single → ℝ := fun x u w => mass (obsS (xP (sg u) (sq_a x)) (xV (sg u) (sq_a x))) (actS (xE (sg u) (sq_a x))) w
  let ϖ : Cub m → Bool → Tab Single := fun x u => actS (xE (sg u) (sq_a x))
  have hcell := cellN_meas (m := m)

  let dc : Bool → Dyn (Cub m) Single := fun u => sq_dyn hm (fun _ => sg u) fun _ => sg_sgn u
  let πc : Bool → Pol (Cub m) Single := fun u => sq_pol hm (fun _ => sg u) fun _ => sg_sgn u
  have mζ : ∀ w, Measurable fun y : Cub m × Bool => ζ y.1 y.2 w := fun w =>
    measurable_from_prod_countable_left fun u => (dc u).mass_meas (πc u) w
  have mϖ : Measurable fun y : Cub m × Bool => ϖ y.1 y.2 := measurable_from_prod_countable_left fun u => (πc u).meas
  have avg : ∀ x w, ∫⁻ u, ENNReal.ofReal (ζ x u w) ∂sq_fair = ENNReal.ofReal (mass (p.tab x) (π.tab x) w) := fun x w => by
    have z0 : ∀ u, 0 ≤ ζ x u w := fun u => mass_nonneg ((dc u).rows x) ((πc u).rows x) w
    have av : (ζ x true w + ζ x false w) / 2 = mass (p.tab x) (π.tab x) w := x_avg (sq_a x) w
    rw [sq_fair_lint, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (z0 _)) (mul_nonneg (by norm_num) (z0 _)), ← av]
    congr 1; ring
  have mix := hidden_mixture 𝒜 (volume : Measure (Cub m)) sq_fair hcell (F := ∅) .empty mζ mϖ
    (z := fun x w => mass (p.tab x) (π.tab x) w) (fun w => p.mass_meas π w) (ϖ₀ := π.tab) π.meas (G := ∅) .empty avg
    (fun x u hu => hu.elim) (fun x hx => hx.elim) hE
  rw [pow_zero, one_mul] at mix

  have low : ∫⁻ a : Fin (Fintype.card (Fin m → Bool)) → Bool, Audit.pr 𝒜 (dens (volume : Measure (Cub m)) fun x w => ENNReal.ofReal (ζ x (a (cellN x)) w))
      (fun y => ϖ y.1 (a (cellN y.1))) E ∂(Measure.pi fun _ => sq_fair) ≤ α := by
    calc _ ≤ ∫⁻ _a : Fin (Fintype.card (Fin m → Bool)) → Bool, α ∂(Measure.pi fun _ => sq_fair) :=
          lintegral_mono fun a => h fun c => a (Fintype.equivFin (Fin m → Bool) c)
      _ = α := by simp

  have rep := sq_repeat (n := n) (law volume p π) (F := ∅) .empty hcell (δ := ENNReal.ofReal ((1/2) ^ m)) fun c => by
    rw [law_fst volume p π (reg_meas .empty hcell c), cellN_reg]
  have ld : (dens (volume : Measure (Cub m)) fun x w => ENNReal.ofReal (mass (p.tab x) (π.tab x) w)) = law volume p π := (law_eq _ _ _).symm
  rw [ld] at mix
  have split : 𝒜.pr volume p π E ≤ (𝒜.ζ.prod (Measure.pi fun _ : Fin n => law volume p π))
      {y | 𝒜.run y.1 y.2 (fun i => π.tab (y.2 i).1) ∈ E ∧ y.2 ∈ Good ∅ cellN}
      + (𝒜.ζ.prod (Measure.pi fun _ : Fin n => law volume p π)) (Set.univ ×ˢ (Good ∅ cellN)ᶜ) := by
    refine le_trans (measure_mono fun y hy => ?_) (measure_union_le _ _)
    by_cases g : y.2 ∈ Good ∅ cellN
    · exact Or.inl ⟨hy, g⟩
    · exact Or.inr ⟨trivial, g⟩
  rw [Measure.prod_prod, measure_univ, one_mul] at split
  exact split.trans (add_le_add (mix.trans low) rep)

end Full
