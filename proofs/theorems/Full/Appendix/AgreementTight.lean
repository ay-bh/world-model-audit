import Full.Appendix.AgreementValid

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] {T : Tree}

theorem ta_tight {j : ℝ} (hj : 0 ≤ j) (μ ν : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (q : Dyn 𝒳 T) :
    ∃ (m : Measure (𝒳 × (Path T ⊕ TaEnt T))) (v : TaRef 𝒳 T), IsFiniteMeasure m ∧ Measurable v ∧
      (∀ y, v y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ φ : TaRef 𝒳 T, Measurable φ → (∀ y, φ y ∈ Set.Icc (0:ℝ) 1) →
        tv (law μ p π) (law ν q π) - ∫ y, |φ y - v y| ∂m ≤ ∫ x, ta_R j p π q φ x ∂μ - ∫ x, ta_Q φ x ∂ν := by
  obtain ⟨g, mg, hg, _, eV⟩ := best_event μ ν q p π
  let v : TaRef 𝒳 T := fun y => Sum.elim (fun w => g (y.1, w)) (fun e => ta_ent T (π.tab y.1) (q.tab y.1) e) y.2
  have hb := fun x => ta_ent_unit T _ _ (π.rows x) (q.rows x)
  have mv : Measurable v := by
    refine meas_uncurry (f := fun x (r : Path T ⊕ TaEnt T) =>
      Sum.elim (fun w => g (x, w)) (fun e => ta_ent T (π.tab x) (q.tab x) e) r) ?_
    rintro (w | e)
    · exact slice_meas mg w
    · exact (ta_ent_meas T e).comp (π.meas.prodMk q.meas)
  have hv : ∀ y, v y ∈ Set.Icc (0:ℝ) 1 := by
    rintro ⟨x, w | e⟩
    · exact hg (x, w)
    · exact hb x e
  let K : ℝ := 1 + j + Fintype.card (Path T)
  have K0 : 0 ≤ K := by positivity
  have fin : ∀ ρ : Measure 𝒳, IsProbabilityMeasure ρ →
      IsFiniteMeasure (dens ρ fun (_ : 𝒳) (_ : Path T ⊕ TaEnt T) => ENNReal.ofReal K) := fun ρ _ =>
    dens_finite ρ (fun _ => measurable_const) (fun _ _ => le_rfl)
  have f1 := fin μ inferInstance
  have f2 := fin ν inferInstance
  refine ⟨(dens μ fun _ _ => ENNReal.ofReal K) + dens ν fun _ _ => ENNReal.ofReal K, v, inferInstance,
    mv, hv, fun φ mφ hφ => ?_⟩
  have mD : Measurable fun y => |φ y - v y| := (mφ.sub mv).abs
  have hD : ∀ y, |φ y - v y| ∈ Set.Icc (0:ℝ) 1 := fun y => diff_unit (hφ y) (hv y)
  have iD : ∀ ρ : Measure 𝒳, IsProbabilityMeasure ρ →
      Integrable (fun x => ∑ r : Path T ⊕ TaEnt T, K * |φ (x, r) - v (x, r)|) ρ :=
    fun ρ _ => fiber_int ρ (z := fun _ _ => K) (g := fun x r => |φ (x, r) - v (x, r)|) (fun _ => measurable_const)
      (fun _ _ => K0) (fun _ _ => le_rfl) (fun r => slice_meas mD r) fun x r => unit_abs (hD (x, r))
  rw [integral_add_measure (unit_int mD hD _) (unit_int mD hD _),
    int_dens μ (fun _ => measurable_const) (fun _ _ => K0) (integrable_const K) (fun _ _ => le_rfl) mD fun y => unit_abs (hD y),
    int_dens ν (fun _ => measurable_const) (fun _ _ => K0) (integrable_const K) (fun _ _ => le_rfl) mD fun y => unit_abs (hD y)]

  let d₁ : 𝒳 → ℝ := fun x => ∑ w, |φ.f x w - g (x, w)|
  let d₂ : 𝒳 → ℝ := fun x => ∑ e, |ta_ent T (π.tab x) (q.tab x) e - φ.u x e|
  have n1 : ∀ x, 0 ≤ d₁ x := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n2 : ∀ x, 0 ≤ d₂ x := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have parts : ∀ x, ∑ r : Path T ⊕ TaEnt T, K * |φ (x, r) - v (x, r)| = K * (d₁ x + d₂ x) := fun x => by
    rw [← Finset.mul_sum, Fintype.sum_sum_type]
    congr 2
    exact Finset.sum_congr rfl fun e _ => abs_sub_comm _ _
  have h1 : ∫ x, ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) ∂μ - ∫ x, ∑ r : Path T ⊕ TaEnt T, K * |φ (x, r) - v (x, r)| ∂μ
      ≤ ∫ x, ta_R j p π q φ x ∂μ := by
    have i := fiber_int μ (g := fun x w => g (x, w)) (p.mass_meas π) (fun x => mass_nonneg (p.rows x) (π.rows x))
      (fun x => mass_le_one (p.rows x) (π.rows x)) (fun w => slice_meas mg w) fun x w => unit_abs (hg (x, w))
    rw [← integral_sub i (iD μ inferInstance)]
    refine integral_mono (i.sub (iD μ inferInstance)) (ta_R_int mφ hφ hj p π q μ) fun x => ?_
    change ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) - ∑ r : Path T ⊕ TaEnt T, K * |φ (x, r) - v (x, r)| ≤ ta_R j p π q φ x
    rw [parts x]
    have a1 : ∑ w, mass (p.tab x) (π.tab x) w * g (x, w) ≤ ta_R j p π q φ x + ∑ w, (|φ.f x w - g (x, w)| +
        mass (p.tab x) (π.tab x) w * (j * d₂ x)) := by
      unfold ta_R
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have z0 := mass_nonneg (p.rows x) (π.rows x) w
      have z1 := mass_le_one (p.rows x) (π.rows x) w
      have b1 := neg_abs_le (φ.f x w - g (x, w))
      have b2 := abs_nonneg (φ.f x w - g (x, w))
      have b3 : ta_dst T (ta_ent T (π.tab x) (q.tab x)) (φ.u x) w ≤ d₂ x :=
        ta_dst_lip T _ _ (hb x) (fun e => hφ (x, Sum.inr e)) w
      have b4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b3 hj) z0
      nlinarith [mul_le_mul_of_nonneg_left b1 z0, mul_le_mul_of_nonneg_right z1 b2]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, mass_sum _ _ _ (p.rows x) (π.rows x), one_mul] at a1
    have c0 : (0:ℝ) ≤ Fintype.card (Path T) := Nat.cast_nonneg _
    change _ ≤ ta_R j p π q φ x + (d₁ x + j * d₂ x) at a1
    simp only [K]
    nlinarith [n1 x, n2 x, mul_nonneg hj (n1 x), mul_nonneg c0 (n1 x), mul_nonneg c0 (n2 x)]
  have h2 : ∫ x, ta_Q φ x ∂ν ≤ ∫ x, ∑ w, mass (q.tab x) (π.tab x) w * g (x, w) ∂ν +
      ∫ x, ∑ r : Path T ⊕ TaEnt T, K * |φ (x, r) - v (x, r)| ∂ν := by
    have i := fiber_int ν (g := fun x w => g (x, w)) (q.mass_meas π) (fun x => mass_nonneg (q.rows x) (π.rows x))
      (fun x => mass_le_one (q.rows x) (π.rows x)) (fun w => slice_meas mg w) fun x w => unit_abs (hg (x, w))
    rw [← integral_add i (iD ν inferInstance)]
    refine integral_mono (ta_Q_int mφ hφ ν) (i.add (iD ν inferInstance)) fun x => ?_
    change ta_Q φ x ≤ ∑ w, mass (q.tab x) (π.tab x) w * g (x, w) + ∑ r : Path T ⊕ TaEnt T, K * |φ (x, r) - v (x, r)|
    rw [parts x]
    have a1 : ta_Q φ x ≤ ∑ w, mass (q.tab x) (π.tab x) w * g (x, w) + ∑ w : Path T, (d₂ x + |φ.f x w - g (x, w)|) := by
      unfold ta_Q
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have z0 := mass_nonneg (q.rows x) (π.rows x) w
      have z1 := mass_le_one (q.rows x) (π.rows x) w
      have b1 := ta_prd_lip T _ _ (hb x) (fun e => hφ (x, Sum.inr e)) w
      rw [ta_ent_prd] at b1
      have b2 := (abs_le.1 b1).1
      have b3 : φ.f x w ∈ Set.Icc (0:ℝ) 1 := hφ _
      have b4 := le_abs_self (φ.f x w - g (x, w))
      have b5 := abs_nonneg (φ.f x w - g (x, w))
      have b6 : ta_prd T (φ.u x) w ≤ mass (q.tab x) (π.tab x) w + d₂ x := by
        change -(d₂ x) ≤ mass (q.tab x) (π.tab x) w - ta_prd T (φ.u x) w at b2
        linarith
      nlinarith [mul_le_mul_of_nonneg_right b6 b3.1, mul_le_mul_of_nonneg_left b3.2 (n2 x),
        mul_le_mul_of_nonneg_left b4 z0, mul_le_mul_of_nonneg_right z1 b5]
    rw [Finset.sum_add_distrib] at a1
    have e : ∑ _w : Path T, d₂ x = Fintype.card (Path T) * d₂ x := by simp
    rw [e] at a1
    have c0 : (0:ℝ) ≤ Fintype.card (Path T) := Nat.cast_nonneg _
    change _ ≤ _ + (Fintype.card (Path T) * d₂ x + d₁ x) at a1
    simp only [K]
    nlinarith [n1 x, n2 x, mul_nonneg hj (n1 x), mul_nonneg hj (n2 x), mul_nonneg c0 (n1 x)]
  rw [eV]
  linarith

end Full
