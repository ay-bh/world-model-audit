import Full.Appendix.AgreementMean

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem ta_sub_meas {b : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (i : Fin (k+1)) :
    Measurable fun u : TaEnt (.node b k f) → ℝ => ta_sub u i :=
  Measurable.of_eval fun e => measurable_pi_apply (⟨i, some e⟩ : TaEnt (.node b k f))
theorem ta_row_meas {b : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (i : Fin (k+1)) :
    Measurable fun u : TaEnt (.node b k f) → ℝ => ta_row u i :=
  measurable_pi_apply (⟨i, none⟩ : TaEnt (.node b k f))

theorem ta_prd_meas : ∀ (T : Tree) (w : Path T), Measurable fun u : TaEnt T → ℝ => ta_prd T u w
  | .leaf, _ => measurable_const
  | .node _ _ f, ⟨i, w⟩ => (ta_row_meas i).mul ((ta_prd_meas (f i) w).comp (ta_sub_meas i))

theorem ta_pen_meas : ∀ (T : Tree) (a : Run1 T), Measurable fun u : TaEnt T → ℝ => ta_pen T u a
  | .leaf, _ => measurable_const
  | .node true _ f, ⟨i, r, a⟩ =>
    ((Finset.measurable_fun_sum _ fun j _ => (ta_row_meas j).pow_const 2).sub ((ta_row_meas i).const_mul 2)).add
      ((ta_pen_meas (f i) a).comp (ta_sub_meas i))
  | .node false _ f, ⟨i, r, a⟩ =>
    ((Finset.measurable_fun_sum _ fun j _ => (ta_row_meas j).pow_const 2).sub ((ta_row_meas (r (0 : Fin 1))).const_mul 2)).add
      ((ta_pen_meas (f i) a).comp (ta_sub_meas i))

theorem ta_dst_meas : ∀ (T : Tree) (w : Path T), Measurable fun u : (TaEnt T → ℝ) × (TaEnt T → ℝ) => ta_dst T u.1 u.2 w
  | .leaf, _ => measurable_const
  | .node _ _ f, ⟨i, w⟩ =>
    (Finset.measurable_fun_sum _ fun j _ => (((ta_row_meas j).comp measurable_fst).sub
      ((ta_row_meas j).comp measurable_snd)).pow_const 2).add
      ((ta_dst_meas (f i) w).comp (((ta_sub_meas i).comp measurable_fst).prodMk ((ta_sub_meas i).comp measurable_snd)))

theorem ta_ent_meas : ∀ (T : Tree) (e : TaEnt T), Measurable fun t : Tab T × Tab T => ta_ent T t.1 t.2 e
  | .node b _ f, ⟨i, none⟩ => by
    change Measurable fun t : Tab (.node b _ f) × Tab (.node b _ f) => if b then t.1.1 i else t.2.1 i
    cases b
    · exact (measurable_pi_apply i).comp ((meas_row f).comp measurable_snd)
    · exact (measurable_pi_apply i).comp ((meas_row f).comp measurable_fst)
  | .node b _ f, ⟨i, some e⟩ =>
    (ta_ent_meas (f i) e).comp (((meas_child f i).comp measurable_fst).prodMk ((meas_child f i).comp measurable_snd))

theorem ta_hits_meas : ∀ (T : Tree) (a : Run1 T), Measurable fun t : Tab T × Tab T => hits T t.1 t.2 a
  | .leaf, _ => measurable_const
  | .node true _ f, ⟨i, r, a⟩ =>
    ((measurable_pi_apply i).comp ((meas_row f).comp measurable_fst)).add
      ((ta_hits_meas (f i) a).comp (((meas_child f i).comp measurable_fst).prodMk ((meas_child f i).comp measurable_snd)))
  | .node false _ f, ⟨i, r, a⟩ =>
    ((measurable_pi_apply (r (0 : Fin 1))).comp ((meas_row f).comp measurable_snd)).add
      ((ta_hits_meas (f i) a).comp (((meas_child f i).comp measurable_fst).prodMk ((meas_child f i).comp measurable_snd)))

def ta_z (N : ℕ) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (q : Dyn 𝒳 T) (x : 𝒳) (y : Run1 T × Bool) : ℝ :=
  augMass _ T (p.tab x) (π.tab x) (q.tab x) y.1 * coin (hits T (π.tab x) (q.tab x) y.1 / N) y.2

section unit
variable {N : ℕ} (hN : 1 ≤ N) (hT : ∀ w, steps T w ≤ N) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (q : Dyn 𝒳 T)

theorem ta_z_meas (y : Run1 T × Bool) : Measurable fun x => ta_z N p π q x y := by
  have h : Measurable fun x => hits T (π.tab x) (q.tab x) y.1 / (N:ℝ) :=
    ((ta_hits_meas T y.1).comp (π.meas.prodMk q.meas)).div_const _
  refine (Rule.augMass_meas p π q y.1).mul ?_
  unfold coin
  cases y.2
  · exact measurable_const.sub h
  · exact h

include hN hT in
theorem ta_z_nonneg (x : 𝒳) (y : Run1 T × Bool) : 0 ≤ ta_z N p π q x y := by
  have n0 : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨h0, h1⟩ := ta_hits_mem T _ _ (π.rows x) (q.rows x) y.1
  have h2 : (steps T (Aug.run T y.1) : ℝ) ≤ N := by exact_mod_cast hT _
  refine mul_nonneg (augMass_nonneg T _ _ _ (p.rows x) (π.rows x) (q.rows x) _) ?_
  unfold coin
  split_ifs
  · positivity
  · rw [sub_nonneg, div_le_one n0]; linarith

theorem ta_z_sum (x : 𝒳) : ∑ y, ta_z N p π q x y = 1 := by
  rw [Fintype.sum_prod_type]
  rw [← augMass_sum (e := reps 1) T (p.rows x) (π.rows x) (q.rows x)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]; simp only [ta_z, coin]; simp; ring

include hN hT in
theorem ta_prob (μ : Measure 𝒳) [IsProbabilityMeasure μ] : IsProbabilityMeasure (tallyLaw N μ p π q) :=
  dens_prob μ (z := ta_z N p π q) (ta_z_meas p π q) (ta_z_nonneg hN hT p π q) (ta_z_sum p π q)

include hN hT in
theorem ta_integral (μ : Measure 𝒳) [IsProbabilityMeasure μ] {g : 𝒳 × (Run1 T × Bool) → ℝ} (mg : Measurable g) {b : ℝ}
    (hg : ∀ y, |g y| ≤ b) : ∫ y, g y ∂(tallyLaw N μ p π q) = ∫ x, ∑ y, ta_z N p π q x y * g (x, y) ∂μ :=
  dens_integral μ (z := ta_z N p π q) (ta_z_meas p π q) (ta_z_nonneg hN hT p π q) (ta_z_sum p π q) mg hg

include hN hT in

theorem ta_integral_start (μ : Measure 𝒳) [IsProbabilityMeasure μ] {h : 𝒳 → ℝ} (mh : Measurable h) {b : ℝ}
    (hb : ∀ x, |h x| ≤ b) : ∫ y, h y.1 ∂(tallyLaw N μ p π q) = ∫ x, h x ∂μ := by
  rw [ta_integral hN hT p π q μ (g := fun y => h y.1) (mh.comp measurable_fst) fun y => hb _]
  simp_rw [← Finset.sum_mul, ta_z_sum p π q, one_mul]

include hN in

theorem ta_point (x : 𝒳) (F : Path T → ℝ) (c : TaEnt T → ℝ) (j : ℝ) :
    ∑ y : Run1 T × Bool, ta_z N p π q x y * ((F (Aug.run T y.1) - j * ta_pen T c y.1) - j * N * (y.2.toNat : ℝ)) =
      ∑ w, mass (p.tab x) (π.tab x) w * (F w - j * ta_dst T (ta_ent T (π.tab x) (q.tab x)) c w) := by
  have n0 : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have e : ∀ a : Run1 T, ∑ b : Bool, ta_z N p π q x (a, b) * ((F (Aug.run T a) - j * ta_pen T c a) - j * N * (b.toNat : ℝ)) =
      augMass _ T (p.tab x) (π.tab x) (q.tab x) a * F (Aug.run T a) -
        j * (augMass _ T (p.tab x) (π.tab x) (q.tab x) a * (hits T (π.tab x) (q.tab x) a + ta_pen T c a)) := fun a => by
    rw [Fintype.sum_bool]
    simp only [ta_z, coin, Bool.toNat_true, Bool.toNat_false, ite_true, Bool.false_eq_true, ite_false, Nat.cast_one, Nat.cast_zero]
    field_simp
    ring
  rw [Fintype.sum_prod_type]
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ta_mean T _ _ _ c (p.rows x) (π.rows x) (q.rows x),
    augMass_run T _ _ _ (p.rows x) (π.rows x) (q.rows x) F, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

end unit

end Full
