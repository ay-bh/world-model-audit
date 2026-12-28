import Full.Appendix.FiniteLowerDir

open scoped BigOperators

noncomputable section
namespace Full

def tl_Stat (T : Tree) (P Q : ℝ) (p q π : Tab T) (g : Path T → ℝ) : Prop :=
  ∀ d e : tl_Co T → ℝ, ∑ w, g w * (P * mass p π w * (tl_sc false T p d w + tl_sc true T π e w)
    - Q * mass q π w * tl_sc true T π e w) = 0

theorem tl_var {J : Type*} [Fintype J] {r x : J → ℝ} (hr : r ∈ Simplex J)
    (h : ∀ ρ : J → ℝ, ∑ i, r i * (ρ i - ∑ j, r j * ρ j) * x i = 0) : ∀ i, 0 < r i → x i = ∑ j, r j * x j := by
  set m := ∑ j, r j * x j with hm
  have h1 : ∑ i, r i * (x i - m) ^ 2 = 0 := by
    have h2 := h x
    have h3 : ∑ i, r i * (x i - m) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hr.2, ← hm]; ring
    calc _ = ∑ i, (r i * (x i - m) * x i - m * (r i * (x i - m))) := Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [Finset.sum_sub_distrib, h2, ← Finset.mul_sum, h3]; ring
  intro i hi
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hr.1 i) (sq_nonneg _)).1 h1 i (Finset.mem_univ i)
  have h4 := (mul_eq_zero.1 this).resolve_left hi.ne'
  exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h4)

section node
variable {c : Bool} {k : ℕ} {f : Fin (k+1) → Tree} {P Q : ℝ} {p q π : Tab (.node c k f)} {g : Path (.node c k f) → ℝ}

theorem tl_stat_child (h : tl_Stat (.node c k f) P Q p q π g) (i : Fin (k+1)) :
    tl_Stat (f i) (P * (if c then π.1 i else p.1 i)) (Q * (if c then π.1 i else q.1 i)) (p.2 i) (q.2 i) (π.2 i)
      fun w => g ⟨i, w⟩ := by
  classical
  intro d e
  have := h (tl_mk (fun _ => 0) (Function.update (fun _ _ => 0) i d)) (tl_mk (fun _ => 0) (Function.update (fun _ _ => 0) i e))
  rw [sum_path] at this
  rw [Finset.sum_eq_single i ?_ (by simp)] at this
  · refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) this
    rw [tl_sc_node, tl_sc_node, mass_node, mass_node]
    have h1 : ∀ (b : Bool) (x : tl_Co (f i) → ℝ), tl_tl (b := b) (tl_mk (fun _ => 0) (Function.update (fun i (_ : tl_Co (f i)) => 0) i x)) i = x :=
      fun b x => by funext y; change Function.update (fun i (_ : tl_Co (f i)) => (0:ℝ)) i x i y = _; rw [Function.update_self]
    have h2 : ∀ (b : Bool) (D : (i : Fin (k+1)) → tl_Co (f i) → ℝ) j, tl_hd (b := b) (tl_mk (fun _ => 0) D) j = 0 := fun _ _ _ => rfl
    rw [h1, h1]
    simp only [h2, mul_zero, Finset.sum_const_zero, sub_zero, ite_self, zero_add]
    ring
  · intro j _ hj
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [tl_sc_node, tl_sc_node]
    have h1 : ∀ (b : Bool) (x : tl_Co (f i) → ℝ), tl_tl (b := b) (tl_mk (fun _ => 0) (Function.update (fun i (_ : tl_Co (f i)) => 0) i x)) j = fun _ => 0 :=
      fun b x => by funext y; change Function.update (fun i (_ : tl_Co (f i)) => (0:ℝ)) i x j y = _; rw [Function.update_of_ne hj]
    have h2 : ∀ (b : Bool) (D : (i : Fin (k+1)) → tl_Co (f i) → ℝ) j, tl_hd (b := b) (tl_mk (fun _ => 0) D) j = 0 := fun _ _ _ => rfl
    rw [h1, h1, tl_sc_zero, tl_sc_zero]
    simp only [h2, mul_zero, Finset.sum_const_zero, sub_zero, ite_self, add_zero]

end node

variable {k : ℕ} {f : Fin (k+1) → Tree} {P Q : ℝ}

theorem tl_stat_obs {p q π : Tab (.node false k f)} {g : Path (.node false k f) → ℝ}
    (h : tl_Stat (.node false k f) P Q p q π g) (hp : p.1 ∈ Simplex _) (hP : P ≠ 0) :
    ∀ i, 0 < p.1 i → ∑ w, g ⟨i, w⟩ * mass (p.2 i) (π.2 i) w = ∑ j, p.1 j * ∑ w, g ⟨j, w⟩ * mass (p.2 j) (π.2 j) w := by
  refine tl_var hp fun ρ => ?_
  have := h (tl_mk ρ fun _ _ => 0) (tl_mk (fun _ => 0) fun _ _ => 0)
  rw [sum_path] at this
  have e : ∀ i, ∑ w, g ⟨i, w⟩ * (P * mass p π ⟨i, w⟩ * (tl_sc false (.node false k f) p (tl_mk ρ fun _ _ => 0) ⟨i, w⟩
        + tl_sc true (.node false k f) π (tl_mk (fun _ => 0) fun _ _ => 0) ⟨i, w⟩)
      - Q * mass q π ⟨i, w⟩ * tl_sc true (.node false k f) π (tl_mk (fun _ => 0) fun _ _ => 0) ⟨i, w⟩)
      = P * (p.1 i * (ρ i - ∑ j, p.1 j * ρ j) * ∑ w, g ⟨i, w⟩ * mass (p.2 i) (π.2 i) w) := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [tl_sc_node, tl_sc_node, mass_node]
    have h1 : tl_tl (b := false) (f := f) (tl_mk ρ fun _ _ => 0) i = fun _ => 0 := rfl
    have h2 : tl_tl (b := false) (f := f) (tl_mk (fun _ => 0) fun _ _ => 0) i = fun _ => 0 := rfl
    have h3 : ∀ j, tl_hd (b := false) (f := f) (tl_mk ρ fun _ _ => 0) j = ρ j := fun _ => rfl
    rw [h1, h2, tl_sc_zero, tl_sc_zero]
    simp only [h3, ite_true, Bool.false_eq_true, ite_false]
    ring
  simp_rw [e] at this
  rw [← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left hP

theorem tl_stat_act {p q π : Tab (.node true k f)} {g : Path (.node true k f) → ℝ}
    (h : tl_Stat (.node true k f) P Q p q π g) (hπ : π.1 ∈ Simplex _) :
    ∀ i, 0 < π.1 i → (P * ∑ w, g ⟨i, w⟩ * mass (p.2 i) (π.2 i) w - Q * ∑ w, g ⟨i, w⟩ * mass (q.2 i) (π.2 i) w)
      = ∑ j, π.1 j * (P * ∑ w, g ⟨j, w⟩ * mass (p.2 j) (π.2 j) w - Q * ∑ w, g ⟨j, w⟩ * mass (q.2 j) (π.2 j) w) := by
  refine tl_var (x := fun i => P * ∑ w, g ⟨i, w⟩ * mass (p.2 i) (π.2 i) w - Q * ∑ w, g ⟨i, w⟩ * mass (q.2 i) (π.2 i) w) hπ fun ρ => ?_
  have := h (tl_mk (fun _ => 0) fun _ _ => 0) (tl_mk ρ fun _ _ => 0)
  rw [sum_path] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [tl_sc_node, tl_sc_node, mass_node, mass_node]
  have h1 : tl_tl (b := true) (f := f) (tl_mk ρ fun _ _ => 0) i = fun _ => 0 := rfl
  have h2 : tl_tl (b := true) (f := f) (tl_mk (fun _ => 0) fun _ _ => 0) i = fun _ => 0 := rfl
  have h3 : ∀ j, tl_hd (b := true) (f := f) (tl_mk ρ fun _ _ => 0) j = ρ j := fun _ => rfl
  rw [h1, h2, tl_sc_zero, tl_sc_zero]
  simp only [h3, ite_true, Bool.true_eq_false, ite_false]
  ring

end Full
