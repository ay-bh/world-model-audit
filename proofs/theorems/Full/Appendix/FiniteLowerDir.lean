import Full.Appendix.Defs
import Full.Order

open scoped BigOperators Topology
open Filter

noncomputable section
namespace Full

def tl_Co : Tree → Type
  | .leaf => Empty
  | .node _ k f => Fin (k+1) ⊕ ((i : Fin (k+1)) × tl_Co (f i))

instance tl_Co_fintype : (T : Tree) → Fintype (tl_Co T)
  | .leaf => inferInstanceAs (Fintype Empty)
  | .node _ k f =>
    letI := fun i => tl_Co_fintype (f i)
    inferInstanceAs (Fintype (Fin (k+1) ⊕ ((i : Fin (k+1)) × tl_Co (f i))))

instance tl_Co_deq : (T : Tree) → DecidableEq (tl_Co T)
  | .leaf => inferInstanceAs (DecidableEq Empty)
  | .node _ k f =>
    letI := fun i => tl_Co_deq (f i)
    inferInstanceAs (DecidableEq (Fin (k+1) ⊕ ((i : Fin (k+1)) × tl_Co (f i))))

def tl_mk {b : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (r : Fin (k+1) → ℝ) (D : (i : Fin (k+1)) → tl_Co (f i) → ℝ) :
    tl_Co (.node b k f) → ℝ := Sum.elim r fun s => D s.1 s.2

def tl_hd {b : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (d : tl_Co (.node b k f) → ℝ) (i : Fin (k+1)) : ℝ := d (.inl i)

def tl_tl {b : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (d : tl_Co (.node b k f) → ℝ) (i : Fin (k+1)) (x : tl_Co (f i)) : ℝ :=
  d (.inr ⟨i, x⟩)

def tl_sc (c : Bool) : (T : Tree) → Tab T → (tl_Co T → ℝ) → Path T → ℝ
  | .leaf, _, _, _ => 0
  | .node b _ f, r, d, w => (if b = c then tl_hd d w.1 - ∑ j, r.1 j * tl_hd d j else 0) +
      tl_sc c (f w.1) (r.2 w.1) (tl_tl d w.1) w.2

def tl_tan (c : Bool) : (T : Tree) → Tab T → (tl_Co T → ℝ) → Tab T
  | .leaf, _, _ => ()
  | .node b _ f, r, d => (fun i => if b = c then r.1 i * (tl_hd d i - ∑ j, r.1 j * tl_hd d j) else 0,
      fun i => tl_tan c (f i) (r.2 i) (tl_tl d i))

theorem tl_sc_node (c : Bool) {b : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (r : Tab (.node b k f)) (d : tl_Co (.node b k f) → ℝ)
    (i : Fin (k+1)) (w : Path (f i)) : tl_sc c (.node b k f) r d ⟨i, w⟩ =
      (if b = c then tl_hd d i - ∑ j, r.1 j * tl_hd d j else 0) + tl_sc c (f i) (r.2 i) (tl_tl d i) w := rfl

theorem tl_sc_add (c : Bool) : ∀ (T : Tree) (r : Tab T) (d e : tl_Co T → ℝ) (w : Path T),
    tl_sc c T r (d + e) w = tl_sc c T r d w + tl_sc c T r e w
  | .leaf, _, _, _, _ => (add_zero 0).symm
  | .node b k f, r, d, e, ⟨i, w⟩ => by
    rw [tl_sc_node, tl_sc_node, tl_sc_node]
    have h1 : tl_tl (d + e) i = tl_tl d i + tl_tl e i := rfl
    have h2 : ∀ j, tl_hd (d + e) j = tl_hd d j + tl_hd e j := fun _ => rfl
    rw [h1, tl_sc_add c (f i)]
    simp_rw [h2, mul_add]
    rw [Finset.sum_add_distrib]
    split_ifs <;> ring

theorem tl_sc_smul (c : Bool) : ∀ (T : Tree) (r : Tab T) (a : ℝ) (d : tl_Co T → ℝ) (w : Path T),
    tl_sc c T r (a • d) w = a * tl_sc c T r d w
  | .leaf, _, _, _, _ => (mul_zero _).symm
  | .node b k f, r, a, d, ⟨i, w⟩ => by
    rw [tl_sc_node, tl_sc_node]
    have h1 : tl_tl (a • d) i = a • tl_tl d i := rfl
    have h2 : ∀ j, tl_hd (a • d) j = a * tl_hd d j := fun _ => rfl
    rw [h1, tl_sc_smul c (f i)]
    have h3 : ∑ j, r.1 j * tl_hd (a • d) j = a * ∑ j, r.1 j * tl_hd d j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [h2]; ring
    rw [h3, h2]
    split_ifs <;> ring

theorem tl_sc_zero (c : Bool) (T : Tree) (r : Tab T) (w : Path T) : tl_sc c T r (fun _ => 0) w = 0 := by
  have := tl_sc_smul c T r 0 (fun _ => 0) w
  rw [zero_mul, zero_smul] at this
  exact this

theorem tl_line_zero : ∀ (T : Tree) (r u : Tab T), Tab.line 0 T r u = r
  | .leaf, _, _ => rfl
  | .node b k f, r, u => by
    refine Prod.ext (funext fun i => ?_) (funext fun i => tl_line_zero (f i) _ _)
    change r.1 i + 0 * u.1 i = r.1 i
    ring

theorem tl_tan_supp (c : Bool) : ∀ (T : Tree) (r : Tab T) (d : tl_Co T → ℝ), Tab.Supp T r (tl_tan c T r d)
  | .leaf, _, _ => trivial
  | .node b k f, r, d => by
    refine ⟨fun i hi => ?_, fun i => tl_tan_supp c (f i) _ _⟩
    change (if b = c then r.1 i * _ else 0) = 0
    rw [hi, zero_mul, ite_self]

theorem tl_tan_rows (c : Bool) : ∀ (T : Tree) (r : Tab T) (_ : Rows c T r) (d : tl_Co T → ℝ),
    ∀ᶠ t in 𝓝 (0:ℝ), Rows c T (Tab.line t T r (tl_tan c T r d))
  | .leaf, _, _, _ => .of_forall fun _ => trivial
  | .node b k f, r, h, d => by
    have ih : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, Rows c (f i) (Tab.line t (f i) (r.2 i) (tl_tan c (f i) (r.2 i) (tl_tl d i))) :=
      eventually_all.2 fun i => tl_tan_rows c (f i) (r.2 i) (h.2 i) _
    by_cases hb : b = c
    · have hr : r.1 ∈ Simplex _ := by have := h.1; rwa [ite_eq_left hb] at this
      set m := ∑ j, r.1 j * tl_hd d j with hm
      have pos : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < 1 + t * (tl_hd d i - m) := by
        refine eventually_all.2 fun i => ?_
        have : Tendsto (fun t : ℝ => 1 + t * (tl_hd d i - m)) (𝓝 0) (𝓝 (1 + 0 * (tl_hd d i - m))) := by
          exact (Continuous.tendsto (by fun_prop) 0)
        exact this.eventually (lt_mem_nhds (by simp))
      filter_upwards [ih, pos] with t h1 h2
      refine ⟨?_, h1⟩
      rw [ite_eq_left hb]
      have e : ∀ i, (Tab.line t (.node b k f) r (tl_tan c (.node b k f) r d)).1 i = r.1 i * (1 + t * (tl_hd d i - m)) := by
        intro i
        change r.1 i + t * (if b = c then r.1 i * (tl_hd d i - ∑ j, r.1 j * tl_hd d j) else 0) = _
        rw [ite_eq_left hb, ← hm]; ring
      refine ⟨fun i => by rw [e]; exact mul_nonneg (hr.1 i) (h2 i).le, ?_⟩
      simp_rw [e]
      have : ∀ i, r.1 i * (1 + t * (tl_hd d i - m)) = r.1 i + t * (r.1 i * tl_hd d i) - (t * m) * r.1 i := fun i => by ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr.2, ← hm]; ring
    · filter_upwards [ih] with t h1
      refine ⟨?_, h1⟩
      have h0 : r.1 = 0 := by have := h.1; rwa [ite_eq_right hb] at this
      rw [ite_eq_right hb]
      funext i
      change r.1 i + t * (if b = c then r.1 i * (tl_hd d i - ∑ j, r.1 j * tl_hd d j) else 0) = 0
      rw [ite_eq_right hb, h0]; simp

theorem tl_fac_deriv (c : Bool) : ∀ (T : Tree) (r : Tab T) (d : tl_Co T → ℝ) (w : Path T),
    HasDerivAt (fun t => fac c T (Tab.line t T r (tl_tan c T r d)) w) (fac c T r w * tl_sc c T r d w) 0
  | .leaf, _, _, _ => by
    change HasDerivAt (fun _ : ℝ => (1:ℝ)) (1 * 0) 0
    rw [mul_zero]; exact hasDerivAt_const _ _
  | .node b k f, r, d, ⟨i, w⟩ => by
    have ih := tl_fac_deriv c (f i) (r.2 i) (tl_tl d i) w
    have h1 : HasDerivAt (fun t : ℝ => if b = c then r.1 i + t * (if b = c then r.1 i * (tl_hd d i - ∑ j, r.1 j * tl_hd d j) else 0) else 1)
        (if b = c then r.1 i * (tl_hd d i - ∑ j, r.1 j * tl_hd d j) else 0) 0 := by
      by_cases hb : b = c
      · simp only [ite_eq_left hb]
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (r.1 i * (tl_hd d i - ∑ j, r.1 j * tl_hd d j))).const_add (r.1 i)
      · simp only [ite_eq_right hb]; exact hasDerivAt_const _ _
    have h2 := h1.mul ih
    have e0 : fac c (f i) (Tab.line 0 (f i) (r.2 i) (tl_tan c (f i) (r.2 i) (tl_tl d i))) w = fac c (f i) (r.2 i) w := by
      rw [tl_line_zero]
    refine HasDerivAt.congr_deriv (f := fun t => fac c (.node b k f) (Tab.line t (.node b k f) r (tl_tan c (.node b k f) r d)) ⟨i, w⟩) h2 ?_
    rw [e0, fac_node, tl_sc_node]
    by_cases hb : b = c
    · simp only [ite_eq_left hb]; ring
    · simp only [ite_eq_right hb]; ring

end Full
