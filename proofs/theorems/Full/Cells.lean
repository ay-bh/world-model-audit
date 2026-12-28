import Full.Hidden

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem exists_cells {𝒳 : Type} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] (m : Measure 𝒳)
    [IsFiniteMeasure m] (na : ∀ x, m {x} = 0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (N : ℕ) (c : 𝒳 → Fin N), Measurable c ∧ ∀ j, m (c ⁻¹' {j}) ≤ δ := by
  let := upgradeStandardBorel 𝒳
  have h1 : ∀ x : 𝒳, ∃ O : Set 𝒳, x ∈ O ∧ IsOpen O ∧ m O < δ := fun x => by
    obtain ⟨O, h, hO, hm⟩ := Set.exists_isOpen_lt_of_lt {x} δ (by rw [na x]; exact hδ)
    exact ⟨O, h rfl, hO, hm⟩
  choose O hx hO hm using h1
  obtain ⟨S, hS, hU⟩ := TopologicalSpace.countable_cover_nhds fun x => (hO x).mem_nhds (hx x)
  rcases isEmpty_or_nonempty 𝒳 with he | ⟨⟨x0⟩⟩
  · exact ⟨0, fun x => (he.false x).elim, measurable_of_empty _, fun j => j.elim0⟩
  have hSn : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    have : x0 ∈ (Set.univ : Set 𝒳) := trivial
    rw [← hU] at this; simp at this
  obtain ⟨f, hf⟩ := hS.exists_eq_range hSn
  have cov : ∀ x, ∃ i, x ∈ O (f i) := by
    intro x
    have : x ∈ ⋃ y ∈ S, O y := by rw [hU]; trivial
    simp only [Set.mem_iUnion] at this
    obtain ⟨y, hy, h⟩ := this
    rw [hf] at hy
    obtain ⟨i, rfl⟩ := hy
    exact ⟨i, h⟩
  classical
  let first : 𝒳 → ℕ := fun x => Nat.find (cov x)
  have mf : Measurable first := measurable_find cov fun i => (hO _).measurableSet
  have anti : Antitone fun N => {x | N ≤ first x} := fun a b h x hx => h.trans hx
  have t := tendsto_measure_iInter_atTop (μ := m)
    (fun N => (measurableSet_le measurable_const mf).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have e : ⋂ N, {x | N ≤ first x} = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h; exact absurd (h (first x + 1)) (by simp)
  rw [e, measure_empty] at t
  obtain ⟨N, hN⟩ := (t.eventually (gt_mem_nhds hδ)).exists
  refine ⟨N+1, fun x => ⟨min (first x) N, by omega⟩, ?_, fun j => ?_⟩
  · have : Measurable fun x => min (first x) N := mf.min measurable_const
    have k2 : Measurable fun i : ℕ => (⟨min i N, by omega⟩ : Fin (N+1)) := measurable_of_countable _
    exact k2.comp mf
  · by_cases hj : j.1 < N
    · refine (measure_mono fun x hx => ?_).trans (hm (f j.1)).le
      have h2 : min (first x) N = j.1 := congrArg Fin.val hx
      have h3 : first x = j.1 := by omega
      rw [← h3]; exact Nat.find_spec (cov x)
    · refine (measure_mono fun x hx => ?_).trans hN.le
      have h2 : min (first x) N = j.1 := congrArg Fin.val hx
      have := j.2
      change N ≤ first x; omega

section
variable {𝒳 Ω U : Type} [MeasurableSpace 𝒳] [MeasurableSpace Ω] [MeasurableSpace U] {n N : ℕ}

def reg (F : Set 𝒳) (cell : 𝒳 → Fin N) (c : Fin N) : Set 𝒳 := {x | x ∉ F ∧ cell x = c}

theorem reg_meas {F : Set 𝒳} (hF : MeasurableSet F) {cell : 𝒳 → Fin N} (hc : Measurable cell)
    (c : Fin N) : MeasurableSet (reg F cell c) :=
  hF.compl.inter (hc (measurableSet_singleton c))

theorem repeat_prob (P : Measure (𝒳 × Ω)) [IsProbabilityMeasure P] {F : Set 𝒳}
    (hF : MeasurableSet F) {cell : 𝒳 → Fin N} (hc : Measurable cell) {δ : ℝ≥0∞}
    (hδ : ∀ c, P (Prod.fst ⁻¹' reg F cell c) ≤ δ) :
    (Measure.pi fun _ : Fin n => P) (Good F cell)ᶜ ≤ n * n * δ := by
  classical
  let B : Fin N → Set (𝒳 × Ω) := fun c => Prod.fst ⁻¹' reg F cell c
  have mB : ∀ c, MeasurableSet (B c) := fun c => measurable_fst (reg_meas hF hc c)
  have sub : (Good F cell : Set (Fin n → 𝒳 × Ω))ᶜ ⊆
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ c : Fin N, {w | i ≠ j ∧ w i ∈ B c ∧ w j ∈ B c} := by
    intro w hw
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq] at hw
    push Not at hw
    obtain ⟨i, j, hij, hi, hj, h⟩ := hw
    simp only [Set.mem_iUnion]
    exact ⟨i, j, cell (w j).1, hij, ⟨hi, h⟩, hj, rfl⟩
  have pair : ∀ i j : Fin n, ∀ c : Fin N, (Measure.pi fun _ : Fin n => P)
      {w | i ≠ j ∧ w i ∈ B c ∧ w j ∈ B c} ≤ P (B c) * δ := by
    intro i j c
    by_cases hij : i = j
    · simp [hij]
    have ind : IndepFun (fun w : Fin n → 𝒳 × Ω => w i) (fun w => w j)
        (Measure.pi fun _ : Fin n => P) :=
      (iIndepFun_pi (X := fun _ (u : 𝒳 × Ω) => u) fun _ => aemeasurable_id).indepFun hij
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
  calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ c : Fin N, P (B c) * δ := by
        refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
        refine Finset.sum_le_sum fun i _ => (measure_iUnion_fintype_le _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => (measure_iUnion_fintype_le _ _).trans ?_
        exact Finset.sum_le_sum fun c _ => pair i j c
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, δ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_mul]; exact mul_le_of_le_one_left' tot
    _ = _ := by simp [mul_assoc]

theorem conc (κ : Measure 𝒳) [SigmaFinite κ] (τ : Measure U) [IsProbabilityMeasure τ]
    {cell : 𝒳 → Fin N} (hcell : Measurable cell) {F : Set 𝒳} (hF : MeasurableSet F)
    {g : 𝒳 → U → ℝ} (hg : Measurable fun y : 𝒳 × U => g y.1 y.2) {h : 𝒳 → ℝ}
    (hh : Integrable h κ) (gh : ∀ x u, |g x u| ≤ h x)
    (fro : ∀ x ∈ F, ∀ u u', g x u = g x u') {δ : ℝ}
    (hδ : ∀ c, ∫ x in reg F cell c, h x ∂κ ≤ δ) :
    MemLp (fun a : Fin N → U => ∫ x, g x (a (cell x)) ∂κ) 2 (Measure.pi fun _ => τ) ∧
    ∫ a : Fin N → U, (∫ x, g x (a (cell x)) ∂κ) ∂(Measure.pi fun _ => τ)
      = ∫ x, ∫ u, g x u ∂τ ∂κ ∧
    variance (fun a : Fin N → U => ∫ x, g x (a (cell x)) ∂κ) (Measure.pi fun _ => τ)
      ≤ δ * ∫ x, h x ∂κ := by
  have h0 : ∀ x, 0 ≤ h x := by
    obtain ⟨u⟩ : Nonempty U := by
      by_contra hn; rw [not_nonempty_iff] at hn
      have := measure_univ (μ := τ); simp [Set.univ_eq_empty_iff.2 hn] at this
    exact fun x => (abs_nonneg _).trans (gh x u)
  obtain ⟨u0⟩ : Nonempty U := by
    by_contra hn; rw [not_nonempty_iff] at hn
    have := measure_univ (μ := τ); simp [Set.univ_eq_empty_iff.2 hn] at this
  have mcell : ∀ a : Fin N → U, Measurable fun x => a (cell x) := fun a =>
    (measurable_of_countable a).comp hcell
  have iga : ∀ f : 𝒳 → U, Measurable f → Integrable (fun x => g x (f x)) κ := fun f hf =>
    hh.mono' (hg.comp (measurable_id.prodMk hf)).aestronglyMeasurable (.of_forall fun x => gh x _)
  let B := reg F cell
  have mB : ∀ c, MeasurableSet (B c) := reg_meas hF hcell
  have dB : Pairwise (Function.onFun Disjoint B) := fun c d hcd =>
    Set.disjoint_left.2 fun x hx hx' => hcd (hx.2.symm.trans hx'.2)
  have uB : ⋃ c, B c = Fᶜ := by
    ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨c, hc⟩ => hc.1, fun hx => ⟨cell x, hx, rfl⟩⟩
  have parts : ∀ f : 𝒳 → ℝ, Integrable f κ →
      ∫ x, f x ∂κ = ∫ x in F, f x ∂κ + ∑ c, ∫ x in B c, f x ∂κ := by
    intro f hf
    rw [← integral_add_compl hF hf, ← uB, integral_iUnion_fintype mB dB fun c => hf.integrableOn]
  let X : Fin N → U → ℝ := fun c u => ∫ x in B c, g x u ∂κ
  let b : Fin N → ℝ := fun c => ∫ x in B c, h x ∂κ
  have mX : ∀ c, Measurable (X c) := fun c =>
    (hg.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have bX : ∀ c u, |X c u| ≤ b c := by
    intro c u
    refine (abs_integral_le_integral_abs).trans ?_
    exact integral_mono (iga (fun _ => u) measurable_const).abs.integrableOn hh.integrableOn
      fun x => gh x u
  have b0 : ∀ c, 0 ≤ b c := fun c => integral_nonneg h0
  have form : ∀ a : Fin N → U, ∫ x, g x (a (cell x)) ∂κ
      = ∫ x in F, g x u0 ∂κ + ∑ c, X c (a c) := by
    intro a
    rw [parts _ (iga _ (mcell a))]
    congr 1
    · exact setIntegral_congr_fun hF fun x hx => fro x hx _ _
    · refine Finset.sum_congr rfl fun c _ => setIntegral_congr_fun (mB c) fun x hx => ?_
      change g x (a (cell x)) = g x (a c); rw [hx.2]
  have LX : ∀ c, MemLp (fun a : Fin N → U => X c (a c)) 2 (Measure.pi fun _ => τ) := fun c =>
    MemLp.of_bound ((mX c).comp (measurable_pi_apply c)).aestronglyMeasurable (b c)
      (.of_forall fun a => by simpa using bX c (a c))
  have LS : MemLp (fun a : Fin N → U => ∑ c, X c (a c)) 2 (Measure.pi fun _ => τ) :=
    memLp_finsetSum _ fun c _ => LX c
  have ind : iIndepFun (fun (c : Fin N) (a : Fin N → U) => X c (a c)) (Measure.pi fun _ => τ) :=
    iIndepFun_pi (X := X) fun c => (mX c).aemeasurable
  have mean : ∀ c, ∫ a : Fin N → U, X c (a c) ∂(Measure.pi fun _ => τ)
      = ∫ x in B c, ∫ u, g x u ∂τ ∂κ := by
    intro c
    rw [integral_comp_eval (μ := fun _ : Fin N => τ) (i := c) (f := X c)
      (mX c).aestronglyMeasurable]
    refine integral_integral_swap ?_
    have : Integrable (fun y : U × 𝒳 => h y.2) (τ.prod (κ.restrict (B c))) :=
      hh.integrableOn.comp_snd τ
    exact this.mono' (hg.comp measurable_swap).aestronglyMeasurable (.of_forall fun y => gh _ _)
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [form]
    exact (memLp_const _).add LS
  · simp_rw [form]
    have igu : Integrable (fun x => ∫ u, g x u ∂τ) κ := by
      refine hh.mono' hg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (.of_forall fun x => ?_)
      refine (norm_integral_le_of_norm_le_const (C := h x) (.of_forall fun u => gh x u)).trans ?_
      simp
    rw [integral_add (integrable_const _) (LS.integrable (by norm_num)), integral_const,
      integral_finsetSum _ fun c _ => (LX c).integrable (by norm_num), parts _ igu]
    simp only [probReal_univ, one_smul, mean]
    congr 1
    refine setIntegral_congr_fun hF fun x hx => ?_
    change g x u0 = ∫ u, g x u ∂τ
    simp [fun u => fro x hx u u0]
  · simp_rw [form]
    rw [variance_const_add LS.aestronglyMeasurable]
    have e : (fun a : Fin N → U => ∑ c, X c (a c)) = ∑ c, fun a : Fin N → U => X c (a c) := by
      funext a; simp
    rw [e, IndepFun.variance_sum (fun c _ => LX c) fun c _ d _ hcd => ind.indepFun hcd]
    calc _ ≤ ∑ c, b c * b c := by
          refine Finset.sum_le_sum fun c _ => ?_
          refine (variance_le_expectation_sq (LX c).aestronglyMeasurable).trans ?_
          have : ∀ a : Fin N → U, ((fun a : Fin N → U => X c (a c)) ^ 2) a ≤ b c * b c := fun a => by
            change (X c (a c)) ^ 2 ≤ _
            rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (bX c _) 2
          refine (integral_mono (LX c).integrable_sq (integrable_const _) this).trans ?_
          simp
      _ ≤ ∑ c, δ * b c := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hδ c) (b0 c)
      _ ≤ δ * ∫ x, h x ∂κ := by
          rw [← Finset.mul_sum]
          rcases isEmpty_or_nonempty (Fin N) with he | ⟨⟨c⟩⟩
          · have : IsEmpty 𝒳 := ⟨fun x => he.false (cell x)⟩
            simp [Measure.eq_zero_of_isEmpty κ]
          refine mul_le_mul_of_nonneg_left ?_ ((b0 c).trans (hδ c))
          rw [parts h hh]
          exact le_add_of_nonneg_left (integral_nonneg h0)

end
end Full
