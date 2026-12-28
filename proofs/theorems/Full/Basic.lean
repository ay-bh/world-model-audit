import Full.Defs

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem mul_le_one_real {a b : ℝ} (ha : a ≤ 1) (b0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left b0 ha).trans hb

@[simp] theorem fac_leaf (b : Bool) (t : Tab .leaf) (w : Path .leaf) : fac b .leaf t w = 1 := rfl

theorem fac_node (b c : Bool) {k : ℕ} (f : Fin (k+1) → Tree) (t : Tab (.node c k f))
    (i : Fin (k+1)) (w : Path (f i)) :
    fac b (.node c k f) t ⟨i, w⟩ = (if c = b then t.1 i else 1) * fac b (f i) (t.2 i) w := rfl

theorem sum_path {c : Bool} {k : ℕ} (f : Fin (k+1) → Tree) {M : Type*} [AddCommMonoid M]
    (g : Path (.node c k f) → M) :
    ∑ w, g w = ∑ i, ∑ w : Path (f i), g ⟨i, w⟩ :=
  Fintype.sum_sigma (ι := Fin (k+1)) (α := fun i => Path (f i)) g

theorem fac_nonneg (b : Bool) : ∀ (T : Tree) (t : Tab T), Rows b T t → ∀ w, 0 ≤ fac b T t w
  | .leaf, _, _, _ => zero_le_one
  | .node c k f, t, h, ⟨i, w⟩ => by
    rw [fac_node]
    refine mul_nonneg ?_ (fac_nonneg b (f i) _ (h.2 i) w)
    have h1 := h.1
    split_ifs at h1 ⊢ with hc
    · exact h1.1 i
    · exact zero_le_one

theorem mul_le_one' {a b : ℝ} (h : a ≤ 1) (hb : 0 ≤ b) (h' : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb h).trans h'

theorem fac_le_one (b : Bool) : ∀ (T : Tree) (t : Tab T), Rows b T t → ∀ w, fac b T t w ≤ 1
  | .leaf, _, _, _ => le_rfl
  | .node c k f, t, h, ⟨i, w⟩ => by
    rw [fac_node]
    refine mul_le_one' ?_ (fac_nonneg b (f i) _ (h.2 i) w) (fac_le_one b (f i) _ (h.2 i) w)
    have h1 := h.1
    split_ifs at h1 ⊢ with hc
    · rw [← h1.2]; exact Finset.single_le_sum (fun j _ => h1.1 j) (Finset.mem_univ i)
    · exact le_rfl

theorem mass_nonneg {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (w : Path T) :
    0 ≤ mass p π w := mul_nonneg (fac_nonneg _ _ _ hp w) (fac_nonneg _ _ _ hπ w)

theorem mass_node {c : Bool} {k : ℕ} (f : Fin (k+1) → Tree) (p π : Tab (.node c k f))
    (i : Fin (k+1)) (w : Path (f i)) :
    mass p π (⟨i, w⟩ : Path (.node c k f)) = (if c then π.1 i else p.1 i) * mass (p.2 i) (π.2 i) w := by
  unfold mass; rw [fac_node, fac_node]; cases c <;> simp <;> ring

theorem mass_sum : ∀ (T : Tree) (p π : Tab T), Rows false T p → Rows true T π →
    ∑ w, mass p π w = 1
  | .leaf, p, π, _, _ => by
    change ∑ w : Unit, (1 * 1 : ℝ) = 1
    simp
  | .node c k f, p, π, hp, hπ => by
    rw [sum_path]
    simp_rw [mass_node, ← Finset.mul_sum, mass_sum _ _ _ (hp.2 _) (hπ.2 _), mul_one]
    have h1 := hp.1; have h2 := hπ.1
    cases c
    · simpa using h1.2
    · simpa using h2.2

theorem meas_row {c : Bool} {k : ℕ} (f : Fin (k+1) → Tree) :
    Measurable (fun t : Tab (.node c k f) => t.1) := measurable_fst
theorem meas_child {c : Bool} {k : ℕ} (f : Fin (k+1) → Tree) (i : Fin (k+1)) :
    Measurable (fun t : Tab (.node c k f) => t.2 i) := (measurable_pi_apply i).comp measurable_snd

theorem fac_meas (b : Bool) : ∀ (T : Tree) (w : Path T), Measurable fun t : Tab T => fac b T t w
  | .leaf, _ => measurable_const
  | .node c k f, ⟨i, w⟩ => by
    refine Measurable.mul (f := fun t : Tab (.node c k f) => if c = b then t.1 i else 1) ?_
      ((fac_meas b (f i) w).comp (meas_child f i))
    by_cases hc : c = b
    · simp only [hc, ite_true]; exact (measurable_pi_apply i).comp (meas_row f)
    · simp only [hc, ite_false]; exact measurable_const

theorem mass_meas (w : Path T) : Measurable fun t : Tab T × Tab T => mass t.1 t.2 w :=
  ((fac_meas _ T w).comp measurable_fst).mul ((fac_meas _ T w).comp measurable_snd)

theorem Rule.mass_meas (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (w : Path T) :
    Measurable fun x => mass (p.tab x) (π.tab x) w :=
  (Full.mass_meas w).comp (p.meas.prodMk π.meas)

theorem meas_uncurry {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {β : Type*} [MeasurableSpace β] {f : 𝒳 → Ω → β} (h : ∀ w, Measurable fun x => f x w) :
    Measurable fun y : 𝒳 × Ω => f y.1 y.2 :=
  measurable_from_prod_countable_left h

theorem law_eq (μ : Measure 𝒳) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    law μ p π = dens μ fun x w => ENNReal.ofReal (mass (p.tab x) (π.tab x) w) := rfl

section dens
variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

theorem lintegral_dens (κ : Measure 𝒳) [SFinite κ] {z : 𝒳 → Ω → ℝ≥0∞}
    (hz : ∀ w, Measurable fun x => z x w) {g : 𝒳 × Ω → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(dens κ z) = ∫⁻ x, ∑ w, z x w * g (x, w) ∂κ := by
  have hz' : Measurable fun y : 𝒳 × Ω => z y.1 y.2 := meas_uncurry hz
  unfold dens
  rw [lintegral_withDensity_eq_lintegral_mul _ hz' hg, lintegral_prod _ (hz'.mul hg).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_count, tsum_fintype]; rfl

theorem dens_univ (κ : Measure 𝒳) [SFinite κ] {z : 𝒳 → Ω → ℝ≥0∞}
    (hz : ∀ w, Measurable fun x => z x w) : dens κ z Set.univ = ∫⁻ x, ∑ w, z x w ∂κ := by
  have := lintegral_dens κ hz (g := fun _ => 1) measurable_const
  simpa using this

end dens

instance law_prob (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    IsProbabilityMeasure (law μ p π) := by
  constructor
  rw [law_eq, dens_univ _ fun w => (p.mass_meas π w).ennreal_ofReal]
  have : ∀ x, ∑ w, ENNReal.ofReal (mass (p.tab x) (π.tab x) w) = 1 := fun x => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => mass_nonneg (p.rows x) (π.rows x) w,
      mass_sum _ _ _ (p.rows x) (π.rows x), ENNReal.ofReal_one]
  simp [this]

section tv
variable {α : Type*} [MeasurableSpace α]

theorem tv_bdd (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    BddAbove (Set.range fun E : {E : Set α // MeasurableSet E} => |P.real E - Q.real E|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨E, rfl⟩
  have h1 := measureReal_nonneg (μ := P) (s := E.1)
  have h2 := measureReal_nonneg (μ := Q) (s := E.1)
  have h3 := measureReal_le_one (μ := P) (s := E.1)
  have h4 := measureReal_le_one (μ := Q) (s := E.1)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem le_tv (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {E : Set α}
    (hE : MeasurableSet E) : P.real E - Q.real E ≤ tv P Q :=
  (le_abs_self _).trans (le_ciSup (tv_bdd P Q) ⟨E, hE⟩)

theorem tv_nonneg (P Q : Measure α) : 0 ≤ tv P Q := Real.iSup_nonneg fun _ => abs_nonneg _

theorem tv_le_one (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tv P Q ≤ 1 := by
  refine ciSup_le fun E => ?_
  have h1 := measureReal_nonneg (μ := P) (s := E.1)
  have h2 := measureReal_nonneg (μ := Q) (s := E.1)
  have h3 := measureReal_le_one (μ := P) (s := E.1)
  have h4 := measureReal_le_one (μ := Q) (s := E.1)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tv_eq (κ : Measure α) {f g : α → ℝ} (hf : Integrable f κ) (hg : Integrable g κ)
    (mf : Measurable f) (mg : Measurable g)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (h : ∫ x, f x ∂κ = ∫ x, g x ∂κ) :
    tv (κ.withDensity fun x => ENNReal.ofReal (f x)) (κ.withDensity fun x => ENNReal.ofReal (g x))
      = ∫ x, max (f x - g x) 0 ∂κ := by
  have key : ∀ {u : α → ℝ}, Integrable u κ → (∀ x, 0 ≤ u x) → ∀ {E : Set α}, MeasurableSet E →
      (κ.withDensity fun x => ENNReal.ofReal (u x)).real E = ∫ x in E, u x ∂κ := by
    intro u hu u0 E hE
    rw [measureReal_def, withDensity_apply _ hE,
      integral_eq_lintegral_of_nonneg_ae (.of_forall u0) hu.1.restrict]
  have hd : Integrable (fun x => f x - g x) κ := hf.sub hg
  have hp : Integrable (fun x => max (f x - g x) 0) κ := hd.pos_part
  have up : ∀ E : Set α, MeasurableSet E →
      |∫ x in E, f x ∂κ - ∫ x in E, g x ∂κ| ≤ ∫ x, max (f x - g x) 0 ∂κ := by
    intro E hE
    have a1 : ∀ F : Set α, MeasurableSet F →
        ∫ x in F, f x ∂κ - ∫ x in F, g x ∂κ ≤ ∫ x, max (f x - g x) 0 ∂κ := by
      intro F hF
      rw [← integral_sub hf.integrableOn hg.integrableOn]
      calc _ ≤ ∫ x in F, max (f x - g x) 0 ∂κ :=
            integral_mono hd.integrableOn hp.integrableOn fun x => le_max_left _ _
        _ ≤ _ := setIntegral_le_integral hp (.of_forall fun x => le_max_right _ _)
    refine abs_le.2 ⟨?_, a1 E hE⟩
    have := a1 Eᶜ hE.compl
    have e1 := integral_add_compl hE hf
    have e2 := integral_add_compl hE hg
    linarith
  apply le_antisymm
  · have : Nonempty {E : Set α // MeasurableSet E} := ⟨⟨∅, .empty⟩⟩
    refine ciSup_le fun E => ?_
    rw [key hf f0 E.2, key hg g0 E.2]; exact up _ E.2
  · have hS : MeasurableSet {x | g x < f x} := measurableSet_lt mg mf
    have e : ∫ x, max (f x - g x) 0 ∂κ
        = ∫ x in {x | g x < f x}, f x ∂κ - ∫ x in {x | g x < f x}, g x ∂κ := by
      rw [← integral_sub hf.integrableOn hg.integrableOn, ← integral_indicator hS]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : g x < f x
      · simp [Set.indicator, hx, le_of_lt hx]
      · simp [Set.indicator, hx, not_lt.1 hx]
    rw [e, ← key hf f0 hS, ← key hg g0 hS]
    refine (le_abs_self _).trans (le_ciSup (f := fun E : {E : Set α // MeasurableSet E} =>
      |(κ.withDensity fun x => ENNReal.ofReal (f x)).real E
        - (κ.withDensity fun x => ENNReal.ofReal (g x)).real E|) ?_ ⟨_, hS⟩)
    refine ⟨∫ x, max (f x - g x) 0 ∂κ, ?_⟩
    rintro _ ⟨E, rfl⟩
    simp only [key hf f0 E.2, key hg g0 E.2]; exact up _ E.2

end tv

theorem ftv_nonneg {Ω : Type*} [Fintype Ω] (z w : Ω → ℝ) : 0 ≤ ftv z w :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

end Full
