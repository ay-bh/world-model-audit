import Full.Core

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

abbrev Pi1 (n : ℕ) := {i : Fin n // (i:ℕ) < n / 2}

abbrev Pi2 (n : ℕ) := {i : Fin n // ¬ (i:ℕ) < n / 2}

theorem card_pi1 (n : ℕ) : Fintype.card (Pi1 n) = n / 2 := by
  have e : Pi1 n ≃ Fin (n / 2) :=
    { toFun := fun i => ⟨i.1, i.2⟩
      invFun := fun j => ⟨⟨j, by have := j.2; omega⟩, j.2⟩
      left_inv := fun i => rfl
      right_inv := fun j => rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem card_pi2 (n : ℕ) : Fintype.card (Pi2 n) = n - n / 2 := by
  have h := Fintype.card_subtype_compl fun i : Fin n => (i:ℕ) < n / 2
  rw [Fintype.card_fin, card_pi1] at h
  exact h

def nb (n k : ℕ) : ℕ := min k (n - n / 2)

def sched (n k : ℕ) : Schedule n k where
  bits := nb n k
  le := min_le_left _ _
  run i := ⟨n / 2 + i, by have h := i.2; unfold nb at h; omega⟩
  inj i j h := by
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)
  thr i := i / nb n k

def mark (n k : ℕ) (i : Fin (nb n k)) : Pi2 n := ⟨(sched n k).run i, by change ¬ (n / 2 + (i:ℕ) < n / 2); omega⟩

theorem mark_inj (n k : ℕ) : Function.Injective (mark n k) := fun i j h => (sched n k).inj (congrArg Subtype.val h)

section
variable {ι : Type} [Fintype ι]

def freq (u : ι → 𝒳 × Path T) (w : Path T) : ℝ := (∑ i, if (u i).2 = w then 1 else 0) / Fintype.card ι

theorem freq_meas : Measurable (freq : (ι → 𝒳 × Path T) → Path T → ℝ) := by
  refine Measurable.of_eval fun w => ?_
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  exact Measurable.ite ((measurable_snd.comp (measurable_pi_apply i)) (measurableSet_singleton w)) measurable_const measurable_const

theorem freq_close [Nonempty ι] (P : Measure (𝒳 × Path T)) [IsProbabilityMeasure P] {z : Path T → ℝ}
    (hz : ∀ w, ∫ y, (if y.2 = w then (1:ℝ) else 0) ∂P = z w) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : ι => P) {u | Real.sqrt (1 / (δ * Fintype.card ι)) < ‖freq u - z‖}
      ≤ ENNReal.ofReal (Fintype.card (Path T) * δ) := by
  have mg : ∀ w : Path T, Measurable fun y : 𝒳 × Path T => if y.2 = w then (1:ℝ) else 0 := fun w =>
    Measurable.ite (measurable_snd (measurableSet_singleton w)) measurable_const measurable_const
  have h1 : ∀ w : Path T, (Measure.pi fun _ : ι => P) {u | Real.sqrt (1 / (δ * Fintype.card ι)) ≤ |freq u w - z w|}
      ≤ ENNReal.ofReal δ := by
    intro w
    have h := cheb_avg (ι := ι) P (mg w) one_pos (fun y => by split_ifs <;> simp) hδ
    rw [hz w] at h
    simp only [one_mul] at h
    exact h
  have sub : {u : ι → 𝒳 × Path T | Real.sqrt (1 / (δ * Fintype.card ι)) < ‖freq u - z‖}
      ⊆ ⋃ w : Path T, {u | Real.sqrt (1 / (δ * Fintype.card ι)) ≤ |freq u w - z w|} := by
    intro u hu
    by_contra hc
    simp only [Set.mem_iUnion, not_exists] at hc
    have hu' : Real.sqrt (1 / (δ * Fintype.card ι)) < ‖freq u - z‖ := hu
    refine absurd hu' (not_lt.2 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun w => ?_))
    have := hc w
    have h2 : ¬ Real.sqrt (1 / (δ * Fintype.card ι)) ≤ |freq u w - z w| := this
    exact (not_le.1 h2).le
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun w _ => h1 w).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end

def bitRule (α : ℝ) {th : (Path T → ℝ) → Par T} (mth : Measurable th) (n k : ℕ) : BitRule (sched n k) 𝒳 T where
  out q := if nb n k = 0 then 0 else rep α (mark n k) (th (freq fun i : Pi1 n => q.1 i)) (fun i : Pi2 n => q.1 i) q.2
  meas := by
    by_cases h : nb n k = 0
    · simp only [h, ite_true]; exact measurable_const
    · simp only [h, ite_false]
      have m1 : Measurable fun q : (Fin n → 𝒳 × Path T) × (Fin (nb n k) → Bool) => (fun i : Pi1 n => q.1 i) :=
        Measurable.of_eval fun i => (measurable_pi_apply i.1).comp measurable_fst
      have m2 : Measurable fun q : (Fin n → 𝒳 × Path T) × (Fin (nb n k) → Bool) => (fun i : Pi2 n => q.1 i) :=
        Measurable.of_eval fun i => (measurable_pi_apply i.1).comp measurable_fst
      have m3 : Measurable fun q : (Fin n → 𝒳 × Path T) × (Fin (nb n k) → Bool) => th (freq fun i : Pi1 n => q.1 i) :=
        mth.comp (freq_meas.comp m1)
      have h := (rep_meas (𝒳 := 𝒳) (T := T) α (mark n k)).comp ((m3.prodMk m2).prodMk measurable_snd)
      exact h

def halfRep (α : ℝ) (th : (Path T → ℝ) → Par T) (n k : ℕ) (π : Pol 𝒳 T) (u : Pi1 n → 𝒳 × Path T) (y : Pi2 n → 𝒳 × Path T) : ℝ :=
  rep α (mark n k) (th (freq u)) y fun j => bit π (j / nb n k) (y (mark n k j))

theorem halfRep_meas (α : ℝ) {th : (Path T → ℝ) → Par T} (mth : Measurable th) (n k : ℕ) (π : Pol 𝒳 T) :
    Measurable fun q : (Pi1 n → 𝒳 × Path T) × (Pi2 n → 𝒳 × Path T) => halfRep α th n k π q.1 q.2 := by
  have m1 : Measurable fun q : (Pi1 n → 𝒳 × Path T) × (Pi2 n → 𝒳 × Path T) => th (freq q.1) :=
    mth.comp (freq_meas.comp measurable_fst)
  have m2 : Measurable fun q : (Pi1 n → 𝒳 × Path T) × (Pi2 n → 𝒳 × Path T) =>
      fun j : Fin (nb n k) => bit π (j / nb n k) (q.2 (mark n k j)) :=
    Measurable.of_eval fun j => (bit_meas π _).comp ((measurable_pi_apply (mark n k j)).comp measurable_snd)
  have h := (rep_meas (𝒳 := 𝒳) (T := T) α (mark n k)).comp ((m1.prodMk measurable_snd).prodMk m2)
  exact h

theorem bitRule_pr (α : ℝ) {th : (Path T → ℝ) → Par T} (mth : Measurable th) {n k : ℕ} (hb : nb n k ≠ 0) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (E : Set ℝ) :
    (bitRule α mth n k).pr μ p π E = ((Measure.pi fun _ : Pi1 n => law μ p π).prod (Measure.pi fun _ : Pi2 n => law μ p π))
      {q | halfRep α th n k π q.1 q.2 ∈ E} := by
  have mp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => law μ p π) (fun i : Fin n => (i:ℕ) < n / 2)
  have h := mp.measure_preimage_equiv {q | halfRep α th n k π q.1 q.2 ∈ E}
  refine Eq.trans ?_ h
  unfold BitRule.pr
  congr 1
  ext w
  change (if nb n k = 0 then _ else _) ∈ E ↔ _
  rw [ite_eq_right hb]; rfl

theorem bitRule_honest (α : ℝ) (hα : 0 < α) {th : (Path T → ℝ) → Par T} (mth : Measurable th) {W : Target 𝒳 T}
    (W0 : ∀ μ p π, 0 ≤ W μ p π) (val : ∀ m, ValidFor W (th m)) (n k : ℕ) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) :
    (bitRule α mth n k).pr μ p π {l | W μ p π < l} ≤ ENNReal.ofReal α := by
  by_cases hb : nb n k = 0
  · have : (bitRule α mth n k).pr μ p π {l | W μ p π < l} = (Measure.pi fun _ : Fin n => law μ p π) ∅ := by
      unfold BitRule.pr
      congr 1
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      have hw' : W μ p π < (if nb n k = 0 then (0:ℝ) else _) := hw
      rw [ite_eq_left hb] at hw'
      exact absurd hw' (not_lt.2 (W0 _ _ _))
    rw [this, measure_empty]; exact zero_le
  · rw [bitRule_pr α mth hb]
    have : Nonempty (Pi2 n) := ⟨mark n k ⟨0, Nat.pos_of_ne_zero hb⟩⟩
    have ms : MeasurableSet {q : (Pi1 n → 𝒳 × Path T) × (Pi2 n → 𝒳 × Path T) | halfRep α th n k π q.1 q.2 ∈ {l | W μ p π < l}} :=
      halfRep_meas α mth n k π measurableSet_Ioi
    rw [Measure.prod_apply ms]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal α) fun u => ?_).trans (by simp)
    exact core_honest (val (freq u)) (Nat.pos_of_ne_zero hb) (mark_inj n k) W0 hα μ p π

theorem bitRule_power (α : ℝ) {th : (Path T → ℝ) → Par T} (mth : Measurable th) {n k : ℕ} (hb : nb n k ≠ 0) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) {v β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {G : Set (Pi1 n → 𝒳 × Path T)}
    (h1 : (Measure.pi fun _ : Pi1 n => law μ p π) Gᶜ ≤ ENNReal.ofReal (β / 2))
    (h2 : ∀ u ∈ G, (Measure.pi fun _ : Pi2 n => law μ p π) {y | halfRep α th n k π u y < v} ≤ ENNReal.ofReal (β / 2)) :
    ENNReal.ofReal (1 - β) ≤ (bitRule α mth n k).pr μ p π {l | v ≤ l} := by
  rw [bitRule_pr α mth hb]
  set P1 := Measure.pi fun _ : Pi1 n => law μ p π
  set P2 := Measure.pi fun _ : Pi2 n => law μ p π
  have ms : MeasurableSet {q : (Pi1 n → 𝒳 × Path T) × (Pi2 n → 𝒳 × Path T) | halfRep α th n k π q.1 q.2 < v} :=
    halfRep_meas α mth n k π measurableSet_Iio
  have e : {q : (Pi1 n → 𝒳 × Path T) × (Pi2 n → 𝒳 × Path T) | halfRep α th n k π q.1 q.2 ∈ {l | v ≤ l}}
      = {q | halfRep α th n k π q.1 q.2 < v}ᶜ := by
    ext q; exact (not_lt (a := halfRep α th n k π q.1 q.2) (b := v)).symm
  have bad : (P1.prod P2) {q | halfRep α th n k π q.1 q.2 < v} ≤ ENNReal.ofReal β := by
    rw [Measure.prod_apply ms]
    calc _ ≤ ∫⁻ u, ((toMeasurable P1 Gᶜ).indicator 1 u + ENNReal.ofReal (β / 2)) ∂P1 := by
          refine lintegral_mono fun u => ?_
          by_cases hu : u ∈ G
          · exact (h2 u hu).trans le_add_self
          · have : u ∈ toMeasurable P1 Gᶜ := subset_toMeasurable _ _ hu
            rw [Set.indicator_of_mem this]
            exact (prob_le_one (μ := P2)).trans le_self_add
      _ = P1 Gᶜ + ENNReal.ofReal (β / 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one (measurableSet_toMeasurable _ _),
            measure_toMeasurable, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (β / 2) + ENNReal.ofReal (β / 2) := add_le_add_left h1 _
      _ = ENNReal.ofReal β := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [e, prob_compl_eq_one_sub ms, ENNReal.ofReal_sub _ hβ.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left bad _

end Full
