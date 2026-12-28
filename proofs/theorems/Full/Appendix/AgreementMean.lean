import Full.Appendix.AgreementTree

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace Full

theorem ta_draw {J : Type*} [Fintype J] {r c : J → ℝ} (h : ∑ i, r i = 1) :
    ∑ i, r i * (r i + (∑ j, c j ^ 2 - 2 * c i)) = ∑ j, (r j - c j) ^ 2 := by
  have e : ∀ i, r i * (r i + (∑ j, c j ^ 2 - 2 * c i)) = r i * (∑ j, c j ^ 2) + (r i ^ 2 - 2 * (r i * c i)) := fun i => by
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ta_sum_fin1 {J : Type*} [Fintype J] [DecidableEq J] (g : (Fin 1 → J) → ℝ) :
    ∑ r : Fin 1 → J, g r = ∑ j, g fun _ => j :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) J) _ _ fun r => by
    congr 1; funext i; rw [Subsingleton.elim i default]; rfl

theorem ta_mean : ∀ (T : Tree) (p π q : Tab T) (c : TaEnt T → ℝ), Rows false T p → Rows true T π → Rows false T q →
    ∑ a : Run1 T, augMass (reps 1) T p π q a * (hits T π q a + ta_pen T c a) =
      ∑ w, mass p π w * ta_dst T (ta_ent T π q) c w
  | .leaf, p, π, q, c, _, _, _ => by
    simp [hits, ta_pen, ta_dst]
  | .node true k f, p, π, q, c, hp, hπ, hq => by
    have hs : π.1 ∈ Simplex _ := hπ.1
    have ih := fun i => ta_mean (f i) (p.2 i) (π.2 i) (q.2 i) (ta_sub c i) (hp.2 i) (hπ.2 i) (hq.2 i)
    have m1 := fun i => augMass_sum (e := reps 1) (f i) (hp.2 i) (hπ.2 i) (hq.2 i)
    have m2 := fun i => mass_sum (f i) (p.2 i) (π.2 i) (hp.2 i) (hπ.2 i)
    set D := ∑ j, (π.1 j - ta_row c j) ^ 2 with hD
    have L : ∑ a : Run1 (.node true k f), augMass (reps 1) _ p π q a * (hits _ π q a + ta_pen _ c a) =
        ∑ i, (π.1 i * (π.1 i + (∑ j, ta_row c j ^ 2 - 2 * ta_row c i)) +
          π.1 i * ∑ w, mass (p.2 i) (π.2 i) w * ta_dst (f i) (ta_ent (f i) (π.2 i) (q.2 i)) (ta_sub c i) w) := by
      rw [sum_aug]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (∑ r : Fin (reps 1 true) → Fin (k+1), ∑ a : Aug (reps 1) (f i),
        augMass (reps 1) (.node true k f) p π q ⟨i, r, a⟩ * (hits (.node true k f) π q ⟨i, r, a⟩ + ta_pen (.node true k f) c ⟨i, r, a⟩)) =
        ∑ r : Fin 0 → Fin (k+1), ∑ a : Aug (reps 1) (f i), (π.1 i * 1 * augMass (reps 1) (f i) (p.2 i) (π.2 i) (q.2 i) a) *
          ((π.1 i + hits (f i) (π.2 i) (q.2 i) a) + ((∑ j, ta_row c j ^ 2 - 2 * ta_row c i) + ta_pen (f i) (ta_sub c i) a)) from rfl]
      rw [Fintype.sum_unique, ← ih i]
      have e : ∀ a, (π.1 i * 1 * augMass (reps 1) (f i) (p.2 i) (π.2 i) (q.2 i) a) *
          ((π.1 i + hits (f i) (π.2 i) (q.2 i) a) + ((∑ j, ta_row c j ^ 2 - 2 * ta_row c i) + ta_pen (f i) (ta_sub c i) a)) =
          π.1 i * (π.1 i + (∑ j, ta_row c j ^ 2 - 2 * ta_row c i)) * augMass (reps 1) (f i) (p.2 i) (π.2 i) (q.2 i) a +
          π.1 i * (augMass (reps 1) (f i) (p.2 i) (π.2 i) (q.2 i) a * (hits (f i) (π.2 i) (q.2 i) a + ta_pen (f i) (ta_sub c i) a)) :=
        fun a => by ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, m1 i, mul_one]
    have R : ∑ w : Path (.node true k f), mass p π w * ta_dst _ (ta_ent _ π q) c w =
        ∑ i, (π.1 i * D +
          π.1 i * ∑ w, mass (p.2 i) (π.2 i) w * ta_dst (f i) (ta_ent (f i) (π.2 i) (q.2 i)) (ta_sub c i) w) := by
      rw [sum_path]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ∀ w, mass p π (⟨i, w⟩ : Path (.node true k f)) * ta_dst _ (ta_ent _ π q) c ⟨i, w⟩ =
          π.1 i * D * mass (p.2 i) (π.2 i) w +
          π.1 i * (mass (p.2 i) (π.2 i) w * ta_dst (f i) (ta_ent (f i) (π.2 i) (q.2 i)) (ta_sub c i) w) := fun w => by
        rw [mass_node]
        change π.1 i * mass (p.2 i) (π.2 i) w * (D + ta_dst (f i) (ta_ent (f i) (π.2 i) (q.2 i)) (ta_sub c i) w) = _
        ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, m2 i, mul_one]
    rw [L, R, Finset.sum_add_distrib, Finset.sum_add_distrib, ta_draw hs.2, ← Finset.sum_mul, hs.2, one_mul]
  | .node false k f, p, π, q, c, hp, hπ, hq => by
    have hs : p.1 ∈ Simplex _ := hp.1
    have hr : q.1 ∈ Simplex _ := hq.1
    have ih := fun i => ta_mean (f i) (p.2 i) (π.2 i) (q.2 i) (ta_sub c i) (hp.2 i) (hπ.2 i) (hq.2 i)
    have m1 := fun i => augMass_sum (e := reps 1) (f i) (hp.2 i) (hπ.2 i) (hq.2 i)
    have m2 := fun i => mass_sum (f i) (p.2 i) (π.2 i) (hp.2 i) (hπ.2 i)
    set D := ∑ j, (q.1 j - ta_row c j) ^ 2 with hD
    have L : ∑ a : Run1 (.node false k f), augMass (reps 1) _ p π q a * (hits _ π q a + ta_pen _ c a) =
        ∑ i, (p.1 i * D +
          p.1 i * ∑ w, mass (p.2 i) (π.2 i) w * ta_dst (f i) (ta_ent (f i) (π.2 i) (q.2 i)) (ta_sub c i) w) := by
      rw [sum_aug]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (∑ r : Fin (reps 1 false) → Fin (k+1), ∑ a : Aug (reps 1) (f i),
        augMass (reps 1) (.node false k f) p π q ⟨i, r, a⟩ * (hits (.node false k f) π q ⟨i, r, a⟩ + ta_pen (.node false k f) c ⟨i, r, a⟩)) =
        ∑ r : Fin 1 → Fin (k+1), ∑ a : Aug (reps 1) (f i),
          (p.1 i * (∏ j : Fin 1, q.1 (r j)) * augMass (reps 1) (f i) (p.2 i) (π.2 i) (q.2 i) a) *
          ((q.1 (r 0) + hits (f i) (π.2 i) (q.2 i) a) + ((∑ j, ta_row c j ^ 2 - 2 * ta_row c (r 0)) + ta_pen (f i) (ta_sub c i) a)) from rfl]
      rw [ta_sum_fin1, ← ih i]
      have e : ∀ (r : Fin (k+1)) a, (p.1 i * (∏ _j : Fin 1, q.1 r) * augMass (reps 1) (f i) (p.2 i) (π.2 i) (q.2 i) a) *
          ((q.1 r + hits (f i) (π.2 i) (q.2 i) a) + ((∑ j, ta_row c j ^ 2 - 2 * ta_row c r) + ta_pen (f i) (ta_sub c i) a)) =
          p.1 i * (q.1 r * (q.1 r + (∑ j, ta_row c j ^ 2 - 2 * ta_row c r))) * augMass (reps 1) (f i) (p.2 i) (π.2 i) (q.2 i) a +
          q.1 r * p.1 i * (augMass (reps 1) (f i) (p.2 i) (π.2 i) (q.2 i) a * (hits (f i) (π.2 i) (q.2 i) a + ta_pen (f i) (ta_sub c i) a)) :=
        fun r a => by rw [Fin.prod_univ_one]; ring
      simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, m1 i, mul_one]
      rw [← Finset.mul_sum, ta_draw hr.2, ← Finset.sum_mul, ← Finset.sum_mul, hr.2, one_mul]
    have R : ∑ w : Path (.node false k f), mass p π w * ta_dst _ (ta_ent _ π q) c w =
        ∑ i, (p.1 i * D +
          p.1 i * ∑ w, mass (p.2 i) (π.2 i) w * ta_dst (f i) (ta_ent (f i) (π.2 i) (q.2 i)) (ta_sub c i) w) := by
      rw [sum_path]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ∀ w, mass p π (⟨i, w⟩ : Path (.node false k f)) * ta_dst _ (ta_ent _ π q) c ⟨i, w⟩ =
          p.1 i * D * mass (p.2 i) (π.2 i) w +
          p.1 i * (mass (p.2 i) (π.2 i) w * ta_dst (f i) (ta_ent (f i) (π.2 i) (q.2 i)) (ta_sub c i) w) := fun w => by
        rw [mass_node]
        change p.1 i * mass (p.2 i) (π.2 i) w * (D + ta_dst (f i) (ta_ent (f i) (π.2 i) (q.2 i)) (ta_sub c i) w) = _
        ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, m2 i, mul_one]
    rw [L, R]

theorem ta_hits_mem : ∀ (T : Tree) (π q : Tab T), Rows true T π → Rows false T q → ∀ a : Run1 T,
    0 ≤ hits T π q a ∧ hits T π q a ≤ steps T (Aug.run T a)
  | .leaf, _, _, _, _, _ => by simp [hits, steps]
  | .node true k f, π, q, hπ, hq, ⟨i, r, a⟩ => by
    have h := ta_simplex_unit (show π.1 ∈ Simplex _ from hπ.1) i
    have ih := ta_hits_mem (f i) (π.2 i) (q.2 i) (hπ.2 i) (hq.2 i) a
    change 0 ≤ π.1 i + hits (f i) (π.2 i) (q.2 i) a ∧ π.1 i + hits (f i) (π.2 i) (q.2 i) a ≤ ((1 + steps (f i) (Aug.run (f i) a) : ℕ) : ℝ)
    push_cast
    exact ⟨add_nonneg h.1 ih.1, add_le_add h.2 ih.2⟩
  | .node false k f, π, q, hπ, hq, ⟨i, r, a⟩ => by
    have h := ta_simplex_unit (show q.1 ∈ Simplex _ from hq.1) (r (0 : Fin 1))
    have ih := ta_hits_mem (f i) (π.2 i) (q.2 i) (hπ.2 i) (hq.2 i) a
    change 0 ≤ q.1 (r (0 : Fin 1)) + hits (f i) (π.2 i) (q.2 i) a ∧ q.1 (r (0 : Fin 1)) + hits (f i) (π.2 i) (q.2 i) a ≤ ((1 + steps (f i) (Aug.run (f i) a) : ℕ) : ℝ)
    push_cast
    exact ⟨add_nonneg h.1 ih.1, add_le_add h.2 ih.2⟩

end Full
