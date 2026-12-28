import Full.Appendix.CubeMix

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

theorem sq_ne48 : (48 : ℕ) ≠ 0 := by norm_num
theorem sq_sgn0 (_c : Fin 48 → Bool) : Sgn ((fun _ : Fin 48 → Bool => (0:ℝ)) _c) := Or.inl rfl

def sqQ : Dyn (Cub 48) Single := sq_q sq_ne48
def sqP : Dyn (Cub 48) Single := sq_dyn sq_ne48 (fun _ => 0) sq_sgn0
def sqπ : Pol (Cub 48) Single := sq_pol sq_ne48 (fun _ => 0) sq_sgn0

theorem sq_in {s : (Fin 48 → Bool) → ℝ} (hs : ∀ c, Sgn (s c)) : Smooth48 volume (sq_dyn sq_ne48 s hs) (sq_pol sq_ne48 s hs) :=
  ⟨rfl, sq_dyn_entries _ hs, sq_pol_entries _ hs, sq_pol_floor _ hs⟩

theorem sq_num : ENNReal.ofReal 0.05 + (∑ i : Fin 262144, (i : ℕ) : ℕ) * ENNReal.ofReal ((1/2) ^ 48) ≤ ENNReal.ofReal 0.050123 := by
  have e : (∑ i : Fin 262144, (i : ℕ)) = 34359607296 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) 262144, Finset.sum_range_id]
  rw [e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem sq_ord (𝒜 : RunAudit (Cub 48) Single 262144 0) {E : Set ℝ} (hE : MeasurableSet E)
    (h : ∀ (s : (Fin 48 → Bool) → ℝ) (hs : ∀ c, Sgn (s c)), (∀ c, s c ^ 2 = 1) →
      𝒜.pr volume (sq_dyn sq_ne48 s hs) (sq_pol sq_ne48 s hs) E ≤ ENNReal.ofReal 0.05) :
    𝒜.pr volume sqP sqπ E ≤ ENNReal.ofReal 0.050123 :=
  (sq_ordinary sq_ne48 sq_sgn0 𝒜 hE fun a => h _ _ fun c => sg_sq (a c)).trans sq_num

theorem sq_ordV (𝒜 : RunAudit (Cub 48) Single 262144 0) (hon : HonestOn Smooth48 (V .recorded sqQ) 0.05 𝒜) :
    𝒜.pr volume sqP sqπ {l | 0.275 < l} ≤ ENNReal.ofReal 0.050123 :=
  sq_ord 𝒜 measurableSet_Ioi fun s hs h1 =>
    (measure_mono fun _ hy => lt_of_le_of_lt (sq_alt sq_ne48 hs h1).1 hy).trans (hon volume _ _ (sq_in hs))

theorem sq_ordD (𝒜 : RunAudit (Cub 48) Single 262144 0) (hon : HonestOn Smooth48 (Loss (S := Report) (K := fun _ => 0) (advice sqQ)) 0.05 𝒜) :
    𝒜.pr volume sqP sqπ {l | 0 < l} ≤ ENNReal.ofReal 0.050123 :=
  sq_ord 𝒜 measurableSet_Ioi fun s hs h1 =>
    (measure_mono fun _ hy => lt_of_le_of_lt (sq_alt sq_ne48 hs h1).2.le hy).trans (hon volume _ _ (sq_in hs))

def sq_event {R A U : Type} [MeasurableSpace R] [MeasurableSpace A] [MeasurableSpace U] {n : ℕ} (ζ : Measure U) [IsProbabilityMeasure ζ]
    (S : Set (U × (Fin n → R))) (hS : MeasurableSet S) : Audit R A n 0 where
  Seed := U
  mSeed := inferInstance
  ζ := ζ
  prob := inferInstance
  ask _ h := absurd h (Nat.not_lt_zero _)
  ask_meas _ h := absurd h (Nat.not_lt_zero _)
  out y := S.indicator 1 (y.1, y.2.1)
  out_meas := (measurable_one.indicator hS).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

theorem sq_event_pr {R A U : Type} [MeasurableSpace R] [MeasurableSpace A] [MeasurableSpace U] {n : ℕ} (ζ : Measure U) [IsProbabilityMeasure ζ]
    (S : Set (U × (Fin n → R))) (hS : MeasurableSet S) (P : Measure R) (φ : R → A) :
    (sq_event ζ S hS).pr P φ {l | 0 < l} = (ζ.prod (Measure.pi fun _ : Fin n => P)) S := by
  change (ζ.prod (Measure.pi fun _ : Fin n => P)) {y | 0 < S.indicator (1 : U × (Fin n → R) → ℝ) (y.1, y.2)} = _
  congr 1; ext y
  by_cases h : y ∈ S
  · simp [Set.indicator_of_mem h, h]
  · simp [Set.indicator_of_notMem h, h]

theorem sq_ordJ (U : Type) [MeasurableSpace U] (ζ : Measure U) [IsProbabilityMeasure ζ]
    (L : U × (Fin 262144 → Cub 48 × Path Single) → ℝ × ℝ) (mL : Measurable L)
    (hon : ∀ (μ : Measure (Cub 48)) [IsProbabilityMeasure μ] (p : Dyn (Cub 48) Single) (π : Pol (Cub 48) Single),
      Smooth48 μ p π → (ζ.prod (Measure.pi fun _ : Fin 262144 => law μ p π))
        {y | V .recorded sqQ μ p π < (L y).1 ∨ Loss (S := Report) (K := fun _ => 0) (advice sqQ) μ p π < (L y).2} ≤ ENNReal.ofReal 0.05) :
    (ζ.prod (Measure.pi fun _ : Fin 262144 => law volume sqP sqπ)) {y | 0.275 < (L y).1 ∨ 0 < (L y).2} ≤ ENNReal.ofReal 0.050123 := by
  have h1 : MeasurableSet {y : U × (Fin 262144 → Cub 48 × Path Single) | 0.275 < (L y).1} := measurableSet_lt measurable_const (measurable_fst.comp mL)
  have h2 : MeasurableSet {y : U × (Fin 262144 → Cub 48 × Path Single) | 0 < (L y).2} := measurableSet_lt measurable_const (measurable_snd.comp mL)
  have hS := h1.union h2
  let 𝒜 : RunAudit (Cub 48) Single 262144 0 := sq_event ζ _ hS
  have h := sq_ord 𝒜 (E := {l | 0 < l}) measurableSet_Ioi fun s hs h1 => by
    refine (sq_event_pr ζ _ hS _ _).le.trans ((measure_mono fun y hy => ?_).trans (hon volume _ _ (sq_in hs)))
    have a := sq_alt sq_ne48 hs h1
    rcases hy with hy | hy
    · exact Or.inl (lt_of_le_of_lt a.1 hy)
    · exact Or.inr (lt_of_le_of_lt a.2.le hy)
  exact (sq_event_pr ζ _ hS _ _).ge.trans h

theorem sq_valV : 0.2874 ≤ V .recorded sqQ volume sqP sqπ := by
  refine le_trans ?_ (sq_V0 sq_ne48 sq_sgn0 sq_a_48); norm_num
theorem sq_valD : 0.0874 ≤ Loss (S := Report) (K := fun _ => 0) (advice sqQ) volume sqP sqπ := by
  refine le_trans ?_ (sq_D0 sq_ne48 sq_sgn0 sq_a_48); norm_num

theorem sq_succ (x : Cub 48) : meanSucc (sqP.tab x) (sqπ.tab x) = meanSucc (sqQ.tab x) (sqπ.tab x) := x_succ (sq_a x)

end Full
