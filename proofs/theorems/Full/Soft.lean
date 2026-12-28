import Full.Basic

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def soft (ε : ℝ) : (T : Tree) → Tab T → Tab T
  | .leaf, _ => ()
  | .node true k f, t => (fun i => (1 - ε) * t.1 i + ε / (k+1), fun i => soft ε (f i) (t.2 i))
  | .node false _ f, t => (0, fun i => soft ε (f i) (t.2 i))

def dep : Tree → ℕ
  | .leaf => 0
  | .node _ _ f => 1 + ∑ i, dep (f i)

def flo (ε : ℝ) : Tree → ℝ
  | .leaf => 1
  | .node _ k f => ε / (k+1) * ∏ i, flo ε (f i)

theorem flo_pos {ε : ℝ} (h : 0 < ε) : ∀ T, 0 < flo ε T
  | .leaf => one_pos
  | .node _ k f => mul_pos (by positivity) (Finset.prod_pos fun i _ => flo_pos h (f i))

theorem flo_le_one {ε : ℝ} (h : 0 < ε) (h1 : ε ≤ 1) : ∀ T, flo ε T ≤ 1
  | .leaf => le_rfl
  | .node _ k f => by
    refine mul_le_one' ?_ (Finset.prod_nonneg fun i _ => (flo_pos h (f i)).le)
      (Finset.prod_le_one₀ (fun i _ => (flo_pos h (f i)).le) fun i _ => flo_le_one h h1 (f i))
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith

theorem flo_child {ε : ℝ} (h : 0 < ε) (h1 : ε ≤ 1) {c : Bool} {k : ℕ} (f : Fin (k+1) → Tree)
    (i : Fin (k+1)) : flo ε (.node c k f) ≤ ε / (k+1) * flo ε (f i) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (flo_pos h _).le
    (Finset.prod_le_one₀ (fun i _ => (flo_pos h (f i)).le) fun i _ => flo_le_one h h1 (f i))

theorem soft_rows {ε : ℝ} (h : 0 < ε) (h1 : ε ≤ 1) : ∀ (T : Tree) (t : Tab T), Rows true T t →
    Rows true T (soft ε T t)
  | .leaf, _, _ => trivial
  | .node true k f, t, ht => by
    have h2 : t.1 ∈ Simplex _ := by simpa using ht.1
    refine ⟨?_, fun i => soft_rows h h1 (f i) _ (ht.2 i)⟩
    simp only [ite_true]
    refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (h2.1 i)) (by positivity), ?_⟩
    change ∑ i, ((1 - ε) * t.1 i + ε / (k+1)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2.2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; ring
  | .node false k f, t, ht => ⟨by simp [soft], fun i => soft_rows h h1 (f i) _ (ht.2 i)⟩

theorem soft_meas (ε : ℝ) : ∀ T : Tree, Measurable (soft ε T)
  | .leaf => measurable_const
  | .node true k f => by
    refine Measurable.prodMk (Measurable.of_eval fun i => ?_)
      (Measurable.of_eval fun i => (soft_meas ε (f i)).comp (meas_child f i))
    exact (((measurable_pi_apply i).comp (meas_row f)).const_mul _).add_const _
  | .node false k f => Measurable.prodMk measurable_const
      (Measurable.of_eval fun i => (soft_meas ε (f i)).comp (meas_child f i))

theorem soft_low {ε : ℝ} (h : 0 < ε) (h1 : ε ≤ 1) : ∀ (T : Tree) (t : Tab T), Rows true T t →
    ∀ w, flo ε T ≤ fac true T (soft ε T t) w
  | .leaf, _, _, _ => le_rfl
  | .node true k f, t, ht, ⟨i, w⟩ => by
    have h2 : t.1 ∈ Simplex _ := by simpa using ht.1
    rw [fac_node]
    refine (flo_child h h1 f i).trans (mul_le_mul ?_ (soft_low h h1 (f i) _ (ht.2 i) w)
      (flo_pos h _).le ?_)
    · simp only [ite_true]; exact le_add_of_nonneg_left (mul_nonneg (by linarith) (h2.1 i))
    · simp only [ite_true]
      exact add_nonneg (mul_nonneg (by linarith) (h2.1 i)) (by positivity)
  | .node false k f, t, ht, ⟨i, w⟩ => by
    rw [fac_node]
    refine (flo_child h h1 f i).trans (mul_le_mul ?_ (soft_low h h1 (f i) _ (ht.2 i) w)
      (flo_pos h _).le (by simp))
    simp only [Bool.false_eq_true, ite_false]
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith

theorem soft_close {ε : ℝ} (h : 0 < ε) (h1 : ε ≤ 1) : ∀ (T : Tree) (t : Tab T), Rows true T t →
    ∀ w, (1 - ε) ^ dep T * fac true T t w ≤ fac true T (soft ε T t) w
  | .leaf, _, _, _ => by simp [dep]
  | .node c k f, t, ht, ⟨i, w⟩ => by
    have e0 : (0:ℝ) ≤ 1 - ε := by linarith
    have n0 := fac_nonneg _ _ _ (ht.2 i) w
    have ih := soft_close h h1 (f i) _ (ht.2 i) w
    have d : dep (f i) + 1 ≤ dep (.node c k f) := by
      have := Finset.single_le_sum (f := fun i => dep (f i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change _ ≤ 1 + ∑ i, dep (f i); omega
    have pw : (1 - ε) ^ dep (.node c k f) ≤ (1 - ε) * (1 - ε) ^ dep (f i) := by
      rw [← pow_succ']; exact pow_le_pow_of_le_one e0 (by linarith) d
    rw [fac_node, fac_node]
    cases c
    · simp only [Bool.false_eq_true, ite_false, one_mul]
      refine (mul_le_mul_of_nonneg_right (pw.trans (mul_le_of_le_one_left (by positivity)
        (by linarith))) n0).trans ih
    · have h2 : t.1 ∈ Simplex _ := by simpa using ht.1
      simp only [ite_true]
      calc _ ≤ ((1 - ε) * (1 - ε) ^ dep (f i)) * (t.1 i * fac true (f i) (t.2 i) w) :=
            mul_le_mul_of_nonneg_right pw (mul_nonneg (h2.1 i) n0)
        _ = ((1 - ε) * t.1 i) * ((1 - ε) ^ dep (f i) * fac true (f i) (t.2 i) w) := by ring
        _ ≤ ((1 - ε) * t.1 i + ε / (k+1)) * fac true (f i) (soft ε (f i) (t.2 i)) w := by
            refine mul_le_mul (le_add_of_nonneg_right (by positivity)) ih (by positivity)
              (add_nonneg (mul_nonneg e0 (h2.1 i)) (by positivity))

theorem exists_soft {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree} (ρ : Pol 𝒳 T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ρ' : Pol 𝒳 T) (c : ℝ), 0 < c ∧ (∀ x w, c ≤ fac true T (ρ'.tab x) w) ∧
      ∀ x w, (1 - δ) * fac true T (ρ.tab x) w ≤ fac true T (ρ'.tab x) w := by
  have t : Filter.Tendsto (fun ε : ℝ => (1 - ε) ^ dep T) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have : Continuous fun ε : ℝ => (1 - ε) ^ dep T := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε ∧ ε < 1 ∧ 1 - δ < (1 - ε) ^ dep T := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos),
      t.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))] with ε a b c using ⟨a, b, c⟩
  obtain ⟨ε, e0, e1, e2⟩ := ev.exists
  exact ⟨⟨fun x => soft ε T (ρ.tab x), (soft_meas ε T).comp ρ.meas,
    fun x => soft_rows e0 e1.le T _ (ρ.rows x)⟩, flo ε T, flo_pos e0 T,
    fun x w => soft_low e0 e1.le T _ (ρ.rows x) w,
    fun x w => (mul_le_mul_of_nonneg_right e2.le (fac_nonneg _ _ _ (ρ.rows x) w)).trans
      (soft_close e0 e1.le T _ (ρ.rows x) w)⟩

end Full
