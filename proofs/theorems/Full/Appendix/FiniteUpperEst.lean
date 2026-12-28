import Full.Appendix.Runs

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

section est
variable {c : Bool} {k : ℕ} {f : Fin (k+1) → Tree}

def tu_child (y : Aug (reps 1) (.node c k f) → ℝ) (i : Fin (k+1)) (a : Aug (reps 1) (f i)) : ℝ := ∑ r, y ⟨i, r, a⟩

def tu_hit (y : Aug (reps 1) (.node c k f) → ℝ) (i : Fin (k+1)) : ℝ :=
  if c then ∑ a, tu_child y i a else
    ∑ i', ∑ r : Fin (reps 1 c) → Fin (k+1), ∑ a : Aug (reps 1) (f i'), if ∀ j, r j = i then y ⟨i', r, a⟩ else 0

end est

def tu_est : (T : Tree) → (Aug (reps 1) T → ℝ) → Path T → ℝ
  | .leaf, _, _ => 1
  | .node _ _ f, y, w => tu_hit y w.1 / (∑ a, y a) * tu_est (f w.1) (tu_child y w.1) w.2

theorem tu_draws_one {c : Bool} {k : ℕ} {u v : Fin (k+1) → ℝ} (hu : c = true → ∑ i, u i = 1) (hv : c = false → ∑ i, v i = 1) :
    ∑ r : Fin (reps 1 c) → Fin (k+1), ∏ j, (if c then u (r j) else v (r j)) = 1 := by
  have := (Finset.prod_univ_sum (fun _ : Fin (reps 1 c) => (Finset.univ : Finset (Fin (k+1))))
    (fun _ i => if c then u i else v i)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  refine Finset.prod_eq_one fun j _ => ?_
  cases c
  · exact hv rfl
  · exact hu rfl

section design
variable {c : Bool} {k : ℕ} {f : Fin (k+1) → Tree} {p π q : Tab (.node c k f)}

theorem tu_child_design (hπ : Rows true _ π) (hq : Rows false _ q) (r : ℝ) (i : Fin (k+1)) :
    tu_child (fun a => r * augMass (reps 1) _ p π q a) i =
      fun a => (r * (if c then π.1 i else p.1 i)) * augMass (reps 1) (f i) (p.2 i) (π.2 i) (q.2 i) a := by
  funext a
  have one := tu_draws_one (c := c) (u := π.1) (v := q.1) (fun h => by subst h; exact (show π.1 ∈ Simplex _ from hπ.1).2)
    (fun h => by subst h; exact (show q.1 ∈ Simplex _ from hq.1).2)
  unfold tu_child
  calc _ = ∑ s : Fin (reps 1 c) → Fin (k+1), (∏ j, (if c then π.1 (s j) else q.1 (s j))) *
        ((r * (if c then π.1 i else p.1 i)) * augMass (reps 1) (f i) (p.2 i) (π.2 i) (q.2 i) a) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        change r * ((if c then π.1 i else p.1 i) * (∏ j, (if c then π.1 (s j) else q.1 (s j))) * augMass (reps 1) (f i) _ _ _ a) = _
        ring
    _ = _ := by rw [← Finset.sum_mul, one, one_mul]

theorem tu_hit_design (hp : Rows false _ p) (hπ : Rows true _ π) (hq : Rows false _ q) (r : ℝ) (i : Fin (k+1)) :
    tu_hit (fun a => r * augMass (reps 1) _ p π q a) i = r * (if c then π.1 i else q.1 i) := by
  unfold tu_hit
  cases c
  · change ∑ i', ∑ s : Fin 1 → Fin (k+1), ∑ a : Aug (reps 1) (f i'), (if ∀ j, s j = i then r * (p.1 i' *
      (∏ j, q.1 (s j)) * augMass (reps 1) (f i') (p.2 i') (π.2 i') (q.2 i') a) else 0) = r * q.1 i
    have e : ∀ i', ∑ s : Fin 1 → Fin (k+1), ∑ a : Aug (reps 1) (f i'), (if ∀ j, s j = i then r * (p.1 i' *
      (∏ j, q.1 (s j)) * augMass (reps 1) (f i') (p.2 i') (π.2 i') (q.2 i') a) else 0) = p.1 i' * (r * q.1 i) := fun i' => by
      rw [Finset.sum_eq_single fun _ => i]
      · simp only [implies_true, ite_true, Finset.univ_unique, Finset.prod_singleton]
        rw [← Finset.mul_sum, ← Finset.mul_sum, augMass_sum (f i') (hp.2 i') (hπ.2 i') (hq.2 i')]; ring
      · intro s _ hs
        have : ¬ ∀ j, s j = i := fun h => hs (funext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [e]
    rw [← Finset.sum_mul, (show p.1 ∈ Simplex _ from hp.1).2, one_mul]
  · simp only [ite_true]
    rw [tu_child_design hπ hq]
    simp only [ite_true]
    rw [← Finset.mul_sum, augMass_sum (f i) (hp.2 i) (hπ.2 i) (hq.2 i), mul_one]

end design

theorem tu_est_design : ∀ (T : Tree) (p π q : Tab T), Rows false T p → Rows true T π → Rows false T q → ∀ r : ℝ, 0 < r →
    ∀ w, 0 < mass p π w → tu_est T (fun a => r * augMass (reps 1) T p π q a) w = mass q π w
  | .leaf, _, _, _, _, _, _, _, _, _, _ => (one_mul (1:ℝ)).symm
  | .node c k f, p, π, q, hp, hπ, hq, r, hr, ⟨i, w⟩, h => by
    rw [mass_node] at h
    have n1 := mass_nonneg (hp.2 i) (hπ.2 i) w
    have h2 : 0 < mass (p.2 i) (π.2 i) w := by
      rcases n1.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at h; exact absurd h (lt_irrefl _)
      · exact h0
    have h1 : 0 < if c then π.1 i else p.1 i := pos_of_mul_pos_left h n1
    change tu_hit _ i / (∑ a, r * augMass (reps 1) _ p π q a) * tu_est (f i) (tu_child _ i) w = _
    rw [tu_hit_design hp hπ hq, tu_child_design hπ hq, ← Finset.mul_sum, augMass_sum _ hp hπ hq,
      tu_est_design (f i) _ _ _ (hp.2 i) (hπ.2 i) (hq.2 i) _ (mul_pos hr h1) w h2, mass_node]
    field_simp

theorem tu_child_smooth {c : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (i : Fin (k+1)) :
    ContDiff ℝ 2 fun y : Aug (reps 1) (.node c k f) → ℝ => tu_child y i := by
  refine contDiff_pi.2 fun a => ContDiff.sum fun r _ => contDiff_apply _ _ _

theorem tu_hit_smooth {c : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (i : Fin (k+1)) :
    ContDiff ℝ 2 fun y : Aug (reps 1) (.node c k f) → ℝ => tu_hit y i := by
  unfold tu_hit
  split_ifs
  · exact ContDiff.sum fun a _ => contDiff_pi.1 (tu_child_smooth i) a
  · refine ContDiff.sum fun i' _ => ContDiff.sum fun r _ => ContDiff.sum fun a _ => ?_
    split_ifs
    · exact contDiff_apply _ _ _
    · exact contDiff_const

theorem tu_est_smooth : ∀ (T : Tree) (p π q : Tab T), Rows false T p → Rows true T π → Rows false T q → ∀ r : ℝ, 0 < r →
    ∀ w, 0 < mass p π w → ContDiffAt ℝ 2 (fun y => tu_est T y w) fun a => r * augMass (reps 1) T p π q a
  | .leaf, _, _, _, _, _, _, _, _, _, _ => contDiffAt_const
  | .node c k f, p, π, q, hp, hπ, hq, r, hr, ⟨i, w⟩, h => by
    rw [mass_node] at h
    have n1 := mass_nonneg (hp.2 i) (hπ.2 i) w
    have h2 : 0 < mass (p.2 i) (π.2 i) w := by
      rcases n1.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at h; exact absurd h (lt_irrefl _)
      · exact h0
    have h1 : 0 < if c then π.1 i else p.1 i := pos_of_mul_pos_left h n1
    have ih := tu_est_smooth (f i) _ _ _ (hp.2 i) (hπ.2 i) (hq.2 i) _ (mul_pos hr h1) w h2
    rw [← tu_child_design (c := c) (f := f) (p := p) hπ hq r i] at ih
    have a1 := ContDiffAt.fun_comp (g := fun y => tu_est (f i) y w) (f := fun y : Aug (reps 1) (.node c k f) → ℝ => tu_child y i)
      (fun a => r * augMass (reps 1) _ p π q a) ih (tu_child_smooth i).contDiffAt
    have a2 : ContDiffAt ℝ 2 (fun y : Aug (reps 1) (.node c k f) → ℝ => ∑ a, y a) fun a => r * augMass (reps 1) _ p π q a :=
      ContDiff.contDiffAt (ContDiff.sum fun a _ => contDiff_apply ℝ (fun _ => ℝ) a)
    have a3 : ∑ a, r * augMass (reps 1) _ p π q a ≠ 0 := by
      rw [← Finset.mul_sum, augMass_sum _ hp hπ hq, mul_one]; exact hr.ne'
    exact ((tu_hit_smooth i).contDiffAt.div a2 a3).mul a1

end Full
