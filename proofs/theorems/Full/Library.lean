import Full.Order

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology symmDiff

noncomputable section
namespace Full

def listFun {Y : Type*} (l : List (Set Y)) (y : Y) : ℝ :=
  (l.map fun s => s.indicator (fun _ => (1:ℝ)) y).sum / l.length

theorem listFun_mem {Y : Type*} (l : List (Set Y)) (y : Y) : listFun l y ∈ Set.Icc (0:ℝ) 1 := by
  have h : ∀ l : List (Set Y), 0 ≤ (l.map fun s => s.indicator (fun _ => (1:ℝ)) y).sum ∧
      (l.map fun s => s.indicator (fun _ => (1:ℝ)) y).sum ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have a : 0 ≤ s.indicator (fun _ => (1:ℝ)) y := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have b : s.indicator (fun _ => (1:ℝ)) y ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) y
      push_cast
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  obtain ⟨h0, h1⟩ := h l
  refine ⟨div_nonneg h0 (Nat.cast_nonneg _), div_le_one_of_le₀ h1 (Nat.cast_nonneg _)⟩

theorem listFun_meas {Y : Type*} [MeasurableSpace Y] : ∀ l : List (Set Y), (∀ s ∈ l, MeasurableSet s) →
    Measurable fun y => (l.map fun s => s.indicator (fun _ => (1:ℝ)) y).sum
  | [], _ => by simp
  | s :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (measurable_const.indicator (h s (by simp))).add (listFun_meas l fun t ht => h t (by simp [ht]))

theorem exists_library (Y : Type*) [mY : MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] :
    ∃ φ : ℕ → Y → ℝ, (∀ i, Measurable (φ i)) ∧ (∀ i y, φ i y ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ (m : Measure Y) [IsFiniteMeasure m] (F : Y → ℝ), Measurable F → (∀ y, F y ∈ Set.Icc (0:ℝ) 1) →
        ∀ ε > 0, ∃ i, ∫ y, |φ i y - F y| ∂m < ε := by
  classical
  obtain ⟨b, hb, hgen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := Y)
  let 𝒞 := generateSetAlgebra b
  have c𝒞 : 𝒞.Countable := countable_generateSetAlgebra hb
  have g𝒞 : mY = MeasurableSpace.generateFrom 𝒞 := by rw [generateFrom_generateSetAlgebra_eq]; exact hgen
  have m𝒞 : ∀ s ∈ 𝒞, MeasurableSet s := fun s hs => by
    rw [g𝒞]; exact MeasurableSpace.measurableSet_generateFrom hs
  have : Countable 𝒞 := c𝒞.to_subtype
  have : Nonempty 𝒞 := ⟨⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (List 𝒞)
  let L : ℕ → List (Set Y) := fun i => (e i).map Subtype.val
  have mL : ∀ i, ∀ s ∈ L i, MeasurableSet s := by
    intro i s hs
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hs
    exact m𝒞 _ t.2
  refine ⟨fun i => listFun (L i), fun i => (listFun_meas _ (mL i)).div_const _, fun i y => listFun_mem _ y, ?_⟩
  intro m _ F mF hF ε hε
  set M := m.real Set.univ with hM
  have M0 : 0 ≤ M := measureReal_nonneg

  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M / ε)
  have hK0 : (0:ℝ) < K := lt_of_le_of_lt (by positivity) hK
  have hKp : 0 < K := by exact_mod_cast hK0
  let s : ℕ → Set Y := fun j => {y | ((j:ℝ)+1)/K ≤ F y}
  have ms : ∀ j, MeasurableSet (s j) := fun j => measurableSet_le measurable_const mF
  have dense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ := m)
    (isSetAlgebra_generateSetAlgebra (𝒜 := b)) g𝒞
  have ap : ∀ j, ∃ t : 𝒞, m (s j ∆ t) < ENNReal.ofReal (ε/2) := fun j => by
    obtain ⟨t, ht, h⟩ := dense.approx (s j) (ms j) (measure_ne_top _ _) (ε/2) (by linarith)
    exact ⟨⟨t, ht⟩, h⟩
  choose t ht using ap
  obtain ⟨i, hi⟩ := he ((List.range K).map t)
  refine ⟨i, ?_⟩
  have form : ∀ y, listFun (L i) y = (∑ j ∈ Finset.range K, (t j : Set Y).indicator (fun _ => (1:ℝ)) y) / K := by
    intro y
    simp only [listFun, L, hi, List.map_map, List.length_map, List.length_range]
    congr 1
  have step : ∀ y, |(∑ j ∈ Finset.range K, (s j).indicator (fun _ => (1:ℝ)) y) / K - F y| ≤ 1 / K := by
    intro y
    have h0 := (hF y).1; have h1 := (hF y).2
    have e1 : ∑ j ∈ Finset.range K, (s j).indicator (fun _ => (1:ℝ)) y = ⌊F y * K⌋₊ := by
      have : ∀ j ∈ Finset.range K, (s j).indicator (fun _ => (1:ℝ)) y = if j < ⌊F y * K⌋₊ then 1 else 0 := by
        intro j _
        have : y ∈ s j ↔ j < ⌊F y * K⌋₊ := by
          change ((j:ℝ)+1)/K ≤ F y ↔ _
          rw [div_le_iff₀ hK0, ← Nat.succ_le_iff, Nat.le_floor_iff (by positivity)]
          push_cast; rfl
        by_cases h : y ∈ s j
        · rw [Set.indicator_of_mem h, ite_eq_left (this.1 h)]
        · rw [Set.indicator_of_notMem h, ite_eq_right (fun h' => h (this.2 h'))]
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have : (Finset.range K).filter (fun j => j < ⌊F y * K⌋₊) = Finset.range ⌊F y * K⌋₊ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        have : ⌊F y * K⌋₊ ≤ K := Nat.floor_le_of_le (by nlinarith)
        omega
      rw [this, Finset.card_range]
    rw [e1]
    have f1 := Nat.floor_le (a := F y * K) (by positivity)
    have f2 := Nat.lt_floor_add_one (F y * K)
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, ← add_div, le_div_iff₀ hK0]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hK0, add_mul, div_mul_cancel₀ _ hK0.ne']; linarith
  have pt : ∀ y, |listFun (L i) y - F y| ≤
      (∑ j ∈ Finset.range K, (s j ∆ (t j : Set Y)).indicator (fun _ => (1:ℝ)) y) / K + 1 / K := by
    intro y
    have h2 : |listFun (L i) y - (∑ j ∈ Finset.range K, (s j).indicator (fun _ => (1:ℝ)) y) / K| ≤
        (∑ j ∈ Finset.range K, (s j ∆ (t j : Set Y)).indicator (fun _ => (1:ℝ)) y) / K := by
      rw [form, ← sub_div, abs_div, abs_of_pos hK0]
      gcongr
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases h1 : y ∈ s j <;> by_cases h2 : y ∈ (t j : Set Y) <;>
        simp [Set.indicator, h1, h2, Set.mem_symmDiff]
    calc _ = |(listFun (L i) y - (∑ j ∈ Finset.range K, (s j).indicator (fun _ => (1:ℝ)) y) / K)
          + ((∑ j ∈ Finset.range K, (s j).indicator (fun _ => (1:ℝ)) y) / K - F y)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 (step y))
  have mst : ∀ j, MeasurableSet (s j ∆ (t j : Set Y)) := fun j => (ms j).symmDiff (m𝒞 _ (t j).2)
  have ij : ∀ j, Integrable ((s j ∆ (t j : Set Y)).indicator fun _ => (1:ℝ)) m := fun j =>
    (integrable_const _).indicator (mst j)
  have iS : Integrable (fun y => (∑ j ∈ Finset.range K, (s j ∆ (t j : Set Y)).indicator (fun _ => (1:ℝ)) y) / K) m :=
    (integrable_finsetSum _ fun j _ => ij j).div_const _
  have mi : Measurable fun y => |listFun (L i) y - F y| :=
    (((listFun_meas _ (mL i)).div_const _).sub mF).abs
  refine lt_of_le_of_lt (integral_mono_of_nonneg (.of_forall fun y => abs_nonneg _)
    (iS.add (integrable_const (1/(K:ℝ)))) (.of_forall pt)) ?_
  change ∫ y, ((∑ j ∈ Finset.range K, (s j ∆ (t j : Set Y)).indicator (fun _ => (1:ℝ)) y) / K + 1 / K) ∂m < ε
  rw [integral_add iS (integrable_const _), integral_div, integral_finsetSum _ fun j _ => ij j,
    integral_const, smul_eq_mul]
  have each : ∀ j ∈ Finset.range K, ∫ y, (s j ∆ (t j : Set Y)).indicator (fun _ => (1:ℝ)) y ∂m ≤ ε/2 := by
    intro j _
    rw [integral_indicator (mst j)]
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) (ht j).le
  have h3 : (∑ j ∈ Finset.range K, ∫ y, (s j ∆ (t j : Set Y)).indicator (fun _ => (1:ℝ)) y ∂m) / K ≤ ε/2 := by
    rw [div_le_iff₀ hK0]
    refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have h4 : M * (1/K) < ε/2 := by
    rw [mul_one_div, div_lt_iff₀ hK0]
    rw [div_lt_iff₀ hε] at hK; linarith
  linarith

end Full
