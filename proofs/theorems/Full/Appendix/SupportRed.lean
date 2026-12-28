import Full.Order

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def sbRed : (T : Tree) → Tab T → Tab T → Tab T
  | .leaf, _, _ => ()
  | .node c k f, p, t => (show Tab (.node c k f) from
      (if c then 0 else fun i => (if p.1 i = 0 then 0 else t.1 i) + (∑ j, if p.1 j = 0 then t.1 j else 0) * p.1 i,
        fun i => sbRed (f i) (p.2 i) (t.2 i)))

theorem sbRed_rows : ∀ (T : Tree) (p t : Tab T), Rows false T p → Rows false T t → Rows false T (sbRed T p t)
  | .leaf, _, _, _, _ => trivial
  | .node true k f, p, t, hp, ht => ⟨rfl, fun i => sbRed_rows (f i) _ _ (hp.2 i) (ht.2 i)⟩
  | .node false k f, p, t, hp, ht => by
    have h1 : p.1 ∈ Simplex _ := hp.1
    have h2 : t.1 ∈ Simplex _ := ht.1
    refine ⟨?_, fun i => sbRed_rows (f i) _ _ (hp.2 i) (ht.2 i)⟩
    change (fun i => (if p.1 i = 0 then 0 else t.1 i) + (∑ j, if p.1 j = 0 then t.1 j else 0) * p.1 i) ∈ Simplex _
    refine ⟨fun i => add_nonneg ?_ (mul_nonneg (Finset.sum_nonneg fun j _ => ?_) (h1.1 i)), ?_⟩
    · split_ifs; exacts [le_rfl, h2.1 i]
    · split_ifs; exacts [h2.1 j, le_rfl]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1.2, mul_one, ← Finset.sum_add_distrib, ← h2.2]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

theorem sbRed_ge : ∀ (T : Tree) (p t : Tab T), Rows false T p → Rows false T t → ∀ w, fac false T p w ≠ 0 →
    fac false T t w ≤ fac false T (sbRed T p t) w
  | .leaf, _, _, _, _, _, _ => le_rfl
  | .node true k f, p, t, hp, ht, ⟨i, w⟩, h => by
    rw [fac_node] at h
    have ih := sbRed_ge (f i) _ _ (hp.2 i) (ht.2 i) w (right_ne_zero_of_mul h)
    change 1 * fac false (f i) (t.2 i) w ≤ 1 * fac false (f i) (sbRed (f i) (p.2 i) (t.2 i)) w
    rw [one_mul, one_mul]; exact ih
  | .node false k f, p, t, hp, ht, ⟨i, w⟩, h => by
    have h1 : p.1 ∈ Simplex _ := hp.1
    have h2 : t.1 ∈ Simplex _ := ht.1
    rw [fac_node] at h
    have ih := sbRed_ge (f i) _ _ (hp.2 i) (ht.2 i) w (right_ne_zero_of_mul h)
    have p0 : p.1 i ≠ 0 := left_ne_zero_of_mul h
    change t.1 i * fac false (f i) (t.2 i) w ≤ ((if p.1 i = 0 then 0 else t.1 i) +
      (∑ j, if p.1 j = 0 then t.1 j else 0) * p.1 i) * fac false (f i) (sbRed (f i) (p.2 i) (t.2 i)) w
    rw [ite_eq_right p0]
    have s0 : 0 ≤ (∑ j, if p.1 j = 0 then t.1 j else 0) * p.1 i :=
      mul_nonneg (Finset.sum_nonneg fun j _ => by split_ifs; exacts [h2.1 j, le_rfl]) (h1.1 i)
    exact mul_le_mul (by linarith) ih (fac_nonneg _ _ _ (ht.2 i) w) (by linarith [h2.1 i])

theorem sbRed_zero : ∀ (T : Tree) (p t : Tab T) (w : Path T), fac false T p w = 0 → fac false T (sbRed T p t) w = 0
  | .leaf, _, _, _, h => absurd h one_ne_zero
  | .node true k f, p, t, ⟨i, w⟩, h => by
    have h' : fac false (f i) (p.2 i) w = 0 := by rw [fac_node] at h; simpa using h
    change 1 * fac false (f i) (sbRed (f i) (p.2 i) (t.2 i)) w = 0
    rw [sbRed_zero (f i) _ _ w h', mul_zero]
  | .node false k f, p, t, ⟨i, w⟩, h => by
    have h' : p.1 i = 0 ∨ fac false (f i) (p.2 i) w = 0 := by rw [fac_node] at h; simpa using h
    change ((if p.1 i = 0 then 0 else t.1 i) +
      (∑ j, if p.1 j = 0 then t.1 j else 0) * p.1 i) * fac false (f i) (sbRed (f i) (p.2 i) (t.2 i)) w = 0
    rcases h' with h' | h'
    · rw [ite_eq_left h', h']; ring
    · rw [sbRed_zero (f i) _ _ w h', mul_zero]

theorem sbRed_meas : ∀ T : Tree, Measurable fun z : Tab T × Tab T => sbRed T z.1 z.2
  | .leaf => measurable_const
  | .node c k f => by
    have p1 : ∀ i, Measurable fun z : Tab (.node c k f) × Tab (.node c k f) => z.1.1 i := fun i =>
      (measurable_pi_apply i).comp ((meas_row f).comp measurable_fst)
    have t1 : ∀ i, Measurable fun z : Tab (.node c k f) × Tab (.node c k f) => z.2.1 i := fun i =>
      (measurable_pi_apply i).comp ((meas_row f).comp measurable_snd)
    refine Measurable.prodMk ?_ (Measurable.of_eval fun i => ?_)
    · cases c with
      | true => exact measurable_const
      | false =>
        refine Measurable.of_eval fun i => ?_
        have z : ∀ i, MeasurableSet {z : Tab (.node false k f) × Tab (.node false k f) | z.1.1 i = 0} := fun i =>
          measurableSet_eq_fun (p1 i) measurable_const
        exact (Measurable.ite (z i) measurable_const (t1 i)).add
          ((Finset.measurable_fun_sum _ fun j _ => Measurable.ite (z j) (t1 j) measurable_const).mul (p1 i))
    · exact (sbRed_meas (f i)).comp (((meas_child f i).comp measurable_fst).prodMk ((meas_child f i).comp measurable_snd))

theorem sbRed_cont : ∀ (T : Tree) (p : Tab T), Continuous (sbRed T p)
  | .leaf, _ => continuous_const
  | .node c k f, p => by
    have t1 : ∀ i, Continuous fun t : Tab (.node c k f) => t.1 i := fun i => (continuous_apply i).comp (cont_row f)
    refine Continuous.prodMk ?_ (continuous_pi fun i => ?_)
    · cases c with
      | true => exact continuous_const
      | false =>
        have a1 : ∀ i, Continuous fun t : Tab (.node false k f) => if p.1 i = 0 then (0:ℝ) else t.1 i := fun i => by
          by_cases h : p.1 i = 0
          · simp only [h, ite_true]; exact continuous_const
          · simp only [h, ite_false]; exact t1 i
        have a2 : ∀ i, Continuous fun t : Tab (.node false k f) => if p.1 i = 0 then t.1 i else (0:ℝ) := fun i => by
          by_cases h : p.1 i = 0
          · simp only [h, ite_true]; exact t1 i
          · simp only [h, ite_false]; exact continuous_const
        exact continuous_pi fun i => (a1 i).add ((continuous_finsetSum _ fun j _ => a2 j).mul continuous_const)
    · exact (sbRed_cont (f i) (p.2 i)).comp (cont_child f i)

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def sbRedR (p t : Dyn 𝒳 T) : Dyn 𝒳 T where
  tab x := sbRed T (p.tab x) (t.tab x)
  meas := (sbRed_meas T).comp (p.meas.prodMk t.meas)
  rows x := sbRed_rows T _ _ (p.rows x) (t.rows x)

theorem sbRed_mass {p t π γ : Tab T} (hp : Rows false T p) (ht : Rows false T t) (hπ : Rows true T π) (hγ : Rows true T γ) {w : Path T}
    (h : mass p γ w ≠ 0) : fac false T t w * min (fac true T π w) (fac true T γ w) ≤ mass (sbRed T p t) γ w := by
  have h1 := sbRed_ge T p t hp ht w (left_ne_zero_of_mul h)
  exact mul_le_mul h1 (min_le_right _ _) (le_min (fac_nonneg _ _ _ hπ w) (fac_nonneg _ _ _ hγ w)) ((fac_nonneg _ _ _ ht w).trans h1)

theorem sbRed_mass_zero {p t γ : Tab T} {w : Path T} (h : mass p γ w = 0) : mass (sbRed T p t) γ w = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · unfold mass; rw [sbRed_zero T p t w h, zero_mul]
  · unfold mass; rw [h, mul_zero]

end Full
