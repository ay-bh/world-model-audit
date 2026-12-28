import Full.Appendix.FiniteUpperCol

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem tu_col_num {M m τ B ρ E t : ℝ} (hM : 1 ≤ M) (hm : 0 < m) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hρ : ρ = Real.sqrt M / (m * τ)) (hρ1 : ρ ≤ 1)
    (hE : E ≤ M * (1 + B) / m ^ 2 + 2 * ((1 + Real.sqrt (M * B)) * B) / m)
    (h : (B = 0 ∧ t = τ / 2) ∨ (τ ≤ B ∧ t = B / 2)) : E / t ^ 2 ≤ 24 * ρ := by
  have M0 : 0 < M := by linarith
  have q1 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM
  have sM : Real.sqrt M ^ 2 = M := Real.sq_sqrt M0.le
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρ2 : ρ ^ 2 ≤ ρ := by nlinarith
  have e2 : M / (m ^ 2 * τ ^ 2) = ρ ^ 2 := by rw [hρ, div_pow, sM, mul_pow]
  rcases h with ⟨hB, ht⟩ | ⟨hB, ht⟩
  · subst hB
    simp only [mul_zero, Real.sqrt_zero, add_zero, mul_one, zero_div] at hE
    calc E / t ^ 2 ≤ (M / m ^ 2) / t ^ 2 := by gcongr
      _ = 4 * (M / (m ^ 2 * τ ^ 2)) := by rw [ht]; field_simp; norm_num
      _ ≤ 24 * ρ := by rw [e2]; linarith
  · have B0 : 0 < B := hτ.trans_le hB
    have sB : Real.sqrt B ^ 2 = B := Real.sq_sqrt B0.le
    have sB0 : 0 < Real.sqrt B := Real.sqrt_pos.2 B0
    have sτ : τ ≤ Real.sqrt B := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ hB); nlinarith
    have i1 : 1 / B ≤ 1 / τ := one_div_le_one_div_of_le hτ hB
    have i0 : 1 ≤ 1 / τ := by rw [le_div_iff₀ hτ]; linarith
    have i2 : 1 / Real.sqrt B ≤ 1 / τ := one_div_le_one_div_of_le hτ sτ
    have j0 : 0 < 1 / B := by positivity
    have a1 : (1 / B) ^ 2 + 1 / B ≤ 2 * (1 / τ) ^ 2 := by nlinarith
    calc E / t ^ 2 ≤ (M * (1 + B) / m ^ 2 + 2 * ((1 + Real.sqrt (M * B)) * B) / m) / t ^ 2 := by gcongr
      _ = 4 * (M / m ^ 2) * ((1 / B) ^ 2 + 1 / B) + 8 / m * (1 / B) + 8 * Real.sqrt M / m * (1 / Real.sqrt B) := by
          rw [ht, Real.sqrt_mul M0.le]
          have : 1 / Real.sqrt B = Real.sqrt B / B := by rw [div_eq_div_iff sB0.ne' B0.ne', one_mul, Real.mul_self_sqrt B0.le]
          rw [this]; field_simp; ring
      _ ≤ 4 * (M / m ^ 2) * (2 * (1 / τ) ^ 2) + 8 * Real.sqrt M / m * (1 / τ) + 8 * Real.sqrt M / m * (1 / τ) := by
          have : 8 / m * (1 / B) ≤ 8 * Real.sqrt M / m * (1 / τ) := by
            gcongr
            linarith
          gcongr
      _ = 8 * (M / (m ^ 2 * τ ^ 2)) + 16 * ρ := by rw [hρ]; field_simp; ring
      _ ≤ 24 * ρ := by rw [e2]; linarith

def tu_col {ι κ : Type} [Fintype ι] [Fintype κ] (M : ℕ) (u : (ι → Fin M) × (κ → Fin M)) : ℝ :=
  (∑ j, (∑ i, ((M:ℝ) * (if u.1 i = u.2 j then 1 else 0) - 1)) / Fintype.card ι) / Fintype.card κ

theorem tu_col_tail {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] {M : ℕ} (hM : 1 ≤ M) (P : Measure (Fin M))
    [IsProbabilityMeasure P] {B : ℝ} (hB : B = (∑ x, ((M:ℝ) * P.real {x} - 1) ^ 2) / M) {m : ℝ} (m0 : 0 < m)
    (h1 : m ≤ Fintype.card ι) (h2 : m ≤ Fintype.card κ) {t : ℝ} (ht : 0 < t) :
    ((Measure.pi fun _ : ι => P).prod (Measure.pi fun _ : κ => P)) {u | t ≤ |tu_col M u - B|} ≤
      ENNReal.ofReal ((M * (1 + B) / m ^ 2 + 2 * ((1 + Real.sqrt (M * B)) * B) / m) / t ^ 2) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := tu_col_moments hM P hB
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have key := tu_two_sample (ι := ι) (κ := κ) P (fun x y => (M:ℝ) * (if x = y then 1 else 0) - 1) (fun x => M * P.real {x} - 1) a1 a2 a3
  set Q := (Measure.pi fun _ : ι => P).prod (Measure.pi fun _ : κ => P) with hQ
  have : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
  have up : ∫ u, (tu_col M u - B) ^ 2 ∂Q ≤ M * (1 + B) / m ^ 2 + 2 * ((1 + Real.sqrt (M * B)) * B) / m := by
    refine key.trans ?_
    have n1 : 0 ≤ ∫ x, ((M:ℝ) * P.real {x} - 1) ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
    have b1 : (∫ y, ∫ x, ((M:ℝ) * (if x = y then 1 else 0) - 1) ^ 2 ∂P ∂P) / (Fintype.card ι * Fintype.card κ) ≤ M * (1 + B) / m ^ 2 := by
      rw [pow_two m]; gcongr
    have b2 : (∫ x, ((M:ℝ) * P.real {x} - 1) ^ 2 ∂P) / Fintype.card κ ≤ ((1 + Real.sqrt (M * B)) * B) / m := by gcongr
    have b3 : (∫ x, ((M:ℝ) * P.real {x} - 1) ^ 2 ∂P) / Fintype.card ι ≤ ((1 + Real.sqrt (M * B)) * B) / m := by gcongr
    refine (add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_)
    ring
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := Q) (f := fun u => (tu_col M u - B) ^ 2) (.of_forall fun u => sq_nonneg _) .of_finite (t ^ 2)
  have : Q.real {u | t ≤ |tu_col M u - B|} ≤ (M * (1 + B) / m ^ 2 + 2 * ((1 + Real.sqrt (M * B)) * B) / m) / t ^ 2 := by
    have sub : {u : (ι → Fin M) × (κ → Fin M) | t ≤ |tu_col M u - B|} ⊆ {u | t ^ 2 ≤ (tu_col M u - B) ^ 2} := fun u hu => by
      have hu' : t ≤ |tu_col M u - B| := hu
      change t ^ 2 ≤ (tu_col M u - B) ^ 2
      rw [← sq_abs (tu_col M u - B)]; gcongr
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono sub (measure_ne_top _ _)) (sq_nonneg t)).trans (mk.trans up)
  rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal this

theorem lemma3 : Lemma3 := by
  intro δ δ0
  refine ⟨72 / δ + 3, by positivity, fun M n τ hM τ0 τ1 hn => ?_⟩
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have q1 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 M1
  have c0 : 0 < 72 / δ := by positivity
  have q2 : 1 ≤ Real.sqrt M / τ := by rw [le_div_iff₀ τ0]; linarith
  have n3 : (3:ℝ) ≤ n := by
    refine le_trans ?_ hn; rw [mul_div_assoc]; nlinarith
  have n3' : 3 ≤ n := by exact_mod_cast n3
  let ι := {i : Fin n // (i:ℕ) < n / 2}
  let κ := {i : Fin n // ¬ (i:ℕ) < n / 2}
  have cι : Fintype.card ι = n / 2 := by
    have : Fintype.card ι = Fintype.card (Fin (n / 2)) := Fintype.card_congr
      { toFun := fun i => ⟨i.1, i.2⟩, invFun := fun i => ⟨⟨i.1, by omega⟩, i.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [this, Fintype.card_fin]
  have cκ : Fintype.card κ = n - n / 2 := by
    have := Fintype.card_subtype_compl fun i : Fin n => (i:ℕ) < n / 2
    rw [Fintype.card_fin] at this
    exact this.trans (congrArg (n - ·) cι)
  have : Nonempty ι := ⟨⟨⟨0, by omega⟩, by change 0 < n / 2; omega⟩⟩
  have : Nonempty κ := ⟨⟨⟨n - 1, by omega⟩, by change ¬ n - 1 < n / 2; omega⟩⟩
  set m : ℝ := n / 3 with hm
  have m0 : 0 < m := by rw [hm]; linarith
  have m1 : m ≤ Fintype.card ι := by
    rw [cι, hm, div_le_iff₀ (by norm_num)]
    have : n ≤ n / 2 * 3 := by omega
    exact_mod_cast this
  have m2 : m ≤ Fintype.card κ := by
    rw [cκ, hm, div_le_iff₀ (by norm_num)]
    have : n ≤ (n - n / 2) * 3 := by omega
    exact_mod_cast this
  set ρ := Real.sqrt M / (m * τ) with hρ
  have ρ1 : (72 / δ + 3) * ρ ≤ 3 := by
    rw [hρ, hm, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ τ0] at hn
    linarith
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρ2 : ρ ≤ 1 := by nlinarith
  have ρ3 : 24 * ρ ≤ δ := by
    have : 72 / δ * ρ ≤ 3 := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ δ0] at this; linarith
  let Φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Fin M) fun i => (i:ℕ) < n / 2
  refine ⟨fun w => decide (τ / 2 < tu_col (ι := ι) (κ := κ) M (Φ w)), fun P _ => ?_⟩
  intro B
  have mp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => P) fun i : Fin n => (i:ℕ) < n / 2
  have bound : ∀ (D : Set (Fin n → Fin M)) (t : ℝ), 0 < t → (B = 0 ∧ t = τ / 2) ∨ (τ ≤ B ∧ t = B / 2) →
      D ⊆ Φ ⁻¹' {u | t ≤ |tu_col (ι := ι) (κ := κ) M u - B|} → (Measure.pi fun _ : Fin n => P) D ≤ ENNReal.ofReal δ := fun D t t0 ht hD => by
    refine (measure_mono hD).trans ((mp.measure_preimage_equiv _).trans_le ?_)
    refine (tu_col_tail (ι := ι) (κ := κ) hM P (B := B) rfl m0 m1 m2 t0).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (tu_col_num M1 m0 τ0 τ1 hρ ρ2 le_rfl ht).trans ρ3
  constructor
  · intro hB
    refine bound _ (τ / 2) (by positivity) (.inl ⟨hB, rfl⟩) fun w hw => ?_
    have hw' : τ / 2 < tu_col (ι := ι) (κ := κ) M (Φ w) := of_decide_eq_true hw
    change τ / 2 ≤ |tu_col (ι := ι) (κ := κ) M (Φ w) - B|
    rw [hB, sub_zero]; exact hw'.le.trans (le_abs_self _)
  · intro hB
    refine bound _ (B / 2) (by linarith) (.inr ⟨hB, rfl⟩) fun w hw => ?_
    have hw' : ¬ τ / 2 < tu_col (ι := ι) (κ := κ) M (Φ w) := of_decide_eq_false hw
    change B / 2 ≤ |tu_col (ι := ι) (κ := κ) M (Φ w) - B|
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)

end Full
