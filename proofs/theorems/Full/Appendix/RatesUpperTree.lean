import Full.Appendix.Runs

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

abbrev RowFn := (k : ℕ) → (Fin (k+1) → ℝ) → (Fin (k+1) → ℝ) → Fin (k+1) → ℝ

theorem ru_along_node (b c : Bool) (g : RowFn) {k : ℕ} (f : Fin (k+1) → Tree) (t u : Tab (.node b k f)) (i : Fin (k+1)) (w : Path (f i)) :
    along c g (.node b k f) t u ⟨i, w⟩ = (if b = c then g k t.1 u.1 i else 0) + along c g (f i) (t.2 i) (u.2 i) w := rfl

theorem ru_along_mono {g h : RowFn} (gh : ∀ k a b i, a ∈ Simplex (Fin (k+1)) → b ∈ Simplex (Fin (k+1)) → g k a b i ≤ h k a b i) :
    ∀ (T : Tree) (t u : Tab T), Rows true T t → Rows true T u → ∀ w, along true g T t u w ≤ along true h T t u w
  | .leaf, _, _, _, _, _ => le_rfl
  | .node c k f, t, u, ht, hu, ⟨i, w⟩ => by
    rw [ru_along_node, ru_along_node]
    refine add_le_add ?_ (ru_along_mono gh (f i) _ _ (ht.2 i) (hu.2 i) w)
    cases c
    · exact le_rfl
    · exact gh k _ _ i ht.1 hu.1

theorem ru_along_zero : ∀ (T : Tree) (t u : Tab T) (w), along true (fun _ _ _ _ => 0) T t u w = 0
  | .leaf, _, _, _ => rfl
  | .node c k f, t, u, ⟨i, w⟩ => by
    rw [ru_along_node, ru_along_zero (f i)]; cases c <;> simp

theorem ru_along_nonneg {g : RowFn} (g0 : ∀ k a b i, a ∈ Simplex (Fin (k+1)) → b ∈ Simplex (Fin (k+1)) → 0 ≤ g k a b i)
    (T : Tree) (t u : Tab T) (ht : Rows true T t) (hu : Rows true T u) (w : Path T) : 0 ≤ along true g T t u w := by
  rw [← ru_along_zero T t u w]
  exact ru_along_mono g0 T t u ht hu w

theorem ru_along_add (g h : RowFn) : ∀ (T : Tree) (t u : Tab T) (w),
    along true (fun k a b i => g k a b i + h k a b i) T t u w = along true g T t u w + along true h T t u w
  | .leaf, _, _, _ => (add_zero (0:ℝ)).symm
  | .node c k f, t, u, ⟨i, w⟩ => by
    rw [ru_along_node, ru_along_node, ru_along_node, ru_along_add g h (f i)]
    cases c <;> simp <;> ring

theorem ru_along_smul (r : ℝ) (g : RowFn) : ∀ (T : Tree) (t u : Tab T) (w),
    along true (fun k a b i => r * g k a b i) T t u w = r * along true g T t u w
  | .leaf, _, _, _ => (mul_zero r).symm
  | .node c k f, t, u, ⟨i, w⟩ => by
    rw [ru_along_node, ru_along_node, ru_along_smul r g (f i)]
    cases c <;> simp <;> ring

theorem ru_along_const (r : ℝ) : ∀ (T : Tree) (t u : Tab T) (w), along true (fun _ _ _ _ => r) T t u w = r * visits true T w
  | .leaf, _, _, _ => by change (0:ℝ) = r * ((0:ℕ):ℝ); simp
  | .node c k f, t, u, ⟨i, w⟩ => by
    rw [ru_along_node, ru_along_const r (f i)]
    have e : visits true (.node c k f) (⟨i, w⟩ : Path (.node c k f)) = (if c = true then 1 else 0) + visits true (f i) w := rfl
    rw [e]
    cases c <;> simp <;> ring

theorem ru_along_le {g : RowFn} {c : ℝ} (c0 : 0 ≤ c) (gc : ∀ k a b i, a ∈ Simplex (Fin (k+1)) → b ∈ Simplex (Fin (k+1)) → g k a b i ≤ c)
    {H : ℕ} {T : Tree} (hH : ∀ w, visits true T w ≤ H) {t u : Tab T} (ht : Rows true T t) (hu : Rows true T u) (w : Path T) :
    along true g T t u w ≤ c * H := by
  refine (ru_along_mono (h := fun _ _ _ _ => c) gc T t u ht hu w).trans ?_
  rw [ru_along_const]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hH w) c0

theorem ru_along_abs (g : RowFn) (T : Tree) (t u : Tab T) (w : Path T) :
    |along true g T t u w| ≤ along true (fun k a b i => |g k a b i|) T t u w := by
  induction T with
  | leaf => change |(0:ℝ)| ≤ 0; simp
  | node c k f ih =>
    obtain ⟨i, w⟩ := w
    rw [ru_along_node, ru_along_node]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih i _ _ w))
    cases c <;> simp

theorem ru_along_sq (g : RowFn) (T : Tree) (t u : Tab T) (w : Path T) :
    along true g T t u w ^ 2 ≤ visits true T w * along true (fun k a b i => g k a b i ^ 2) T t u w := by
  induction T with
  | leaf => change (0:ℝ) ^ 2 ≤ ((0:ℕ):ℝ) * 0; simp
  | node c k f ih =>
    obtain ⟨i, w⟩ := w
    have h := ih i (t.2 i) (u.2 i) w
    rw [ru_along_node, ru_along_node]
    have e : visits true (.node c k f) (⟨i, w⟩ : Path (.node c k f)) = (if c = true then 1 else 0) + visits true (f i) w := rfl
    rw [e]
    set A := along true g (f i) (t.2 i) (u.2 i) w
    set B := along true (fun k a b i => g k a b i ^ 2) (f i) (t.2 i) (u.2 i) w with hB
    set n : ℕ := visits true (f i) w
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    cases c
    · simpa using h
    · have B0 : 0 ≤ B := by
        clear_value n A
        have : ∀ (T : Tree) (t u : Tab T) (w : Path T), 0 ≤ along true (fun k a b i => g k a b i ^ 2) T t u w := by
          intro T
          induction T with
          | leaf => intro _ _ _; exact le_rfl
          | node c k f ih =>
            rintro t u ⟨i, w⟩
            rw [ru_along_node]
            refine add_nonneg ?_ (ih i _ _ w)
            cases c
            · simp
            · simpa using sq_nonneg _
        exact this _ _ _ _
      simp only [ite_true, Nat.cast_add, Nat.cast_one]
      set a := g k t.1 u.1 i
      have h2 : 2 * a * A ≤ n * a ^ 2 + B := by
        refine le_of_sq_le_sq ?_ (by positivity) |>.trans le_rfl
        have : (2 * a * A) ^ 2 = 4 * a ^ 2 * A ^ 2 := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * a ^ 2 by positivity)
        nlinarith [sq_nonneg (n * a ^ 2 - B)]
      nlinarith

theorem ru_along_meas {g : RowFn} (mg : ∀ k i, Measurable fun y : (Fin (k+1) → ℝ) × (Fin (k+1) → ℝ) => g k y.1 y.2 i) :
    ∀ (T : Tree) (w : Path T), Measurable fun y : Tab T × Tab T => along true g T y.1 y.2 w
  | .leaf, _ => measurable_const
  | .node c k f, ⟨i, w⟩ => by
    refine Measurable.add (f := fun y : Tab (.node c k f) × Tab (.node c k f) => if c = true then g k y.1.1 y.2.1 i else 0) ?_
      ((ru_along_meas mg (f i) w).comp (((meas_child f i).comp measurable_fst).prodMk ((meas_child f i).comp measurable_snd)))
    cases c
    · simp
    · simp only [ite_true]
      exact (mg k i).comp (((meas_row f).comp measurable_fst).prodMk ((meas_row f).comp measurable_snd))

theorem ru_along_rule {g : RowFn} (mg : ∀ k i, Measurable fun y : (Fin (k+1) → ℝ) × (Fin (k+1) → ℝ) => g k y.1 y.2 i)
    (π γ : Pol 𝒳 T) : Measurable fun y : 𝒳 × Path T => along true g T (π.tab y.1) (γ.tab y.1) y.2 :=
  meas_uncurry (f := fun x w => along true g T (π.tab x) (γ.tab x) w) fun w => (ru_along_meas mg T w).comp (π.meas.prodMk γ.meas)

theorem ru_mean_node {c : Bool} {k : ℕ} (f : Fin (k+1) → Tree) {p π : Tab (.node c k f)} (hp : Rows false _ p) (hπ : Rows true _ π)
    (r : Fin (k+1) → ℝ) (h : (i : Fin (k+1)) → Path (f i) → ℝ) :
    ∑ w : Path (.node c k f), mass p π w * (r w.1 + h w.1 w.2) =
      ∑ i, (if c then π.1 i else p.1 i) * r i + ∑ i, (if c then π.1 i else p.1 i) * ∑ w, mass (p.2 i) (π.2 i) w * h i w := by
  rw [sum_path, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mass_node]
  have one := mass_sum (f i) (p.2 i) (π.2 i) (hp.2 i) (hπ.2 i)
  calc _ = ∑ w, ((if c then π.1 i else p.1 i) * r i * mass (p.2 i) (π.2 i) w
        + (if c then π.1 i else p.1 i) * (mass (p.2 i) (π.2 i) w * h i w)) := Finset.sum_congr rfl fun w _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, one, ← Finset.mul_sum, mul_one]

theorem ru_row_mean (g : RowFn) : ∀ (T : Tree) (p π γ : Tab T), Rows false T p → Rows true T π →
    ∑ w, mass p π w * along true g T π γ w = ∑ w, mass p π w * along true (fun k a b _ => ∑ i, a i * g k a b i) T π γ w
  | .leaf, _, _, _, _, _ => rfl
  | .node c k f, p, π, γ, hp, hπ => by
    have e1 := ru_mean_node f hp hπ (fun i => if c = true then g k π.1 γ.1 i else 0) fun i w => along true g (f i) (π.2 i) (γ.2 i) w
    have e2 := ru_mean_node f hp hπ (fun _ => if c = true then ∑ i, π.1 i * g k π.1 γ.1 i else 0)
      fun i w => along true (fun k a b _ => ∑ i, a i * g k a b i) (f i) (π.2 i) (γ.2 i) w
    refine e1.trans (Eq.trans ?_ e2.symm)
    congr 1
    · cases c
      · simp
      · have h1 : ∑ i, π.1 i = 1 := (show π.1 ∈ Simplex _ from hπ.1).2
        simp only [ite_true]
        rw [← Finset.sum_mul, h1, one_mul]
    · exact Finset.sum_congr rfl fun i _ => by rw [ru_row_mean g (f i) _ _ _ (hp.2 i) (hπ.2 i)]

theorem ru_width_mono {c : Bool} {K K' : ℕ} (h : K ≤ K') : ∀ T : Tree, Width c K T → Width c K' T
  | .leaf, _ => trivial
  | .node _ _ f, hT => ⟨fun e => (hT.1 e).trans h, fun i => ru_width_mono h (f i) (hT.2 i)⟩

theorem ru_width (c : Bool) : ∀ T : Tree, ∃ K, Width c K T
  | .leaf => ⟨0, trivial⟩
  | .node b k f => by
    choose K hK using fun i => ru_width c (f i)
    refine ⟨k + 1 + ∑ i, K i, fun _ => Nat.le_add_right _ _, fun i => ru_width_mono ?_ (f i) (hK i)⟩
    exact (Finset.single_le_sum (fun i _ => Nat.zero_le (K i)) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)

theorem ru_visits (T : Tree) : ∃ H : ℕ, 1 ≤ H ∧ ∀ w, visits true T w ≤ H :=
  ⟨1 + ∑ w, visits true T w, Nat.le_add_right _ _, fun w =>
    (Finset.single_le_sum (fun w _ => Nat.zero_le (visits true T w)) (Finset.mem_univ w)).trans (Nat.le_add_left _ _)⟩

end Full
