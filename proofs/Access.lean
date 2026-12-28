import SmoothBudget

namespace Credit.Access
noncomputable section
open Finset
open scoped Classical
variable {I T Y : Type} [Fintype I] [Fintype T] [Fintype Y]

def deficit (p r : ℝ) := if r < p then r*(1-r/p) else 0

def spread (p : Prob I) : ℝ :=
  ∑ i, (p.p i - 1/(Fintype.card I : ℝ))^2

theorem spread_nn (p : Prob I) : 0 ≤ spread p :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem spread_eq [Nonempty I] (p : Prob I) :
    spread p = (∑ i, p.p i^2) - 1/(Fintype.card I : ℝ) := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold spread
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    p.sum, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem two_entries (p : Prob I) (i j : I) :
    (p.p i - p.p j)^2 ≤ 2 * spread p := by
  by_cases ij : i = j
  · subst j
    simpa using mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (spread_nn p)
  let u := 1/(Fintype.card I : ℝ)
  have h : ∑ l ∈ ({i,j} : Finset I), (p.p l-u)^2 ≤ spread p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_pair ij] at h
  nlinarith [sq_nonneg (p.p i + p.p j - 2*u)]

theorem deficit_scalar (p r m L : ℝ) (pos : 0 < p) (lo : r < p)
    (h : (p-m)^2 ≤ 2*L) :
    (p-m)*(2*r-p) + 4*deficit p r ≤ p + p*(L/2) := by
  rw [deficit, ite_eq_left lo]
  have cert : 0 ≤ p^2 * (2*L-(p-m)^2) + (2*(2*r-p) - p*(p-m))^2 :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)) (sq_nonneg _)
  field_simp
  linarith only [cert]

theorem affine [Nonempty I] (p r : Prob I) :
    (∑ i, p.p i*(2*r.p i-p.p i)) + 4 * ∑ i, deficit (p.p i) (r.p i)
      ≤ 1 + spread p/2 := by
  let K := univ.filter (fun i => p.p i ≤ r.p i)
  have kne : K.Nonempty := by
    by_contra e
    have h (i : I) (_ : i ∈ univ) : r.p i < p.p i :=
      lt_of_not_ge (fun b => e ⟨i, mem_filter.mpr ⟨mem_univ _, b⟩⟩)
    have a := sum_lt_sum_of_nonempty univ_nonempty h
    rw [r.sum, p.sum] at a
    exact (lt_irrefl _) a
  obtain ⟨j, hj, hmax⟩ := exists_max_image K p.p kne
  have gt := (mem_filter.mp hj).2
  have one (i : I) :
      ((p.p i*(2*r.p i-p.p i) - p.p j*(2*r.p i-p.p i)) + 4*deficit (p.p i) (r.p i))
      + (if i=j then p.p j else 0) ≤ p.p i + p.p i*(spread p/2) := by
    by_cases lo : r.p i < p.p i
    · have ne : i ≠ j := by intro e; subst i; exact (not_lt_of_ge gt) lo
      rw [ite_eq_right ne, add_zero, ← sub_mul]
      exact deficit_scalar _ _ _ _ (lt_of_le_of_lt (r.nn i) lo) lo (two_entries p i j)
    have l := le_of_not_gt lo
    have up := hmax i (mem_filter.mpr ⟨mem_univ _, l⟩)
    have w := mul_le_mul_of_nonneg_right up (show 0 ≤ 2*r.p i-p.p i by linarith [p.nn i])
    have g := mul_nonneg (p.nn i) (div_nonneg (spread_nn p) (by norm_num : (0:ℝ) ≤ 2))
    rw [deficit, ite_eq_right lo]
    split
    · next e => subst i; linarith
    · linarith [p.nn i]
  have a := sum_le_sum (s := univ) (fun i _ => one i)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, p.sum, r.sum] at a
  simp at a
  linarith

theorem deficit_bound [Nonempty I] (p : Prob I) (w : Prob T)
    (r : T → Prob I) (hm : ∀ i, w.mean (fun t => (r t).p i) = p.p i) :
    w.mean (fun t => ∑ i, deficit (p.p i) ((r t).p i)) ≤
      (1 - 1/(Fintype.card I : ℝ))/4 - spread p/8 := by
  have h := w.mono (fun t => affine p (r t))
  rw [w.mean_add, w.mean_mul, w.const, w.mean_sum] at h
  have e (i : I) : w.mean (fun t => p.p i*(2*(r t).p i - p.p i)) = p.p i^2 := by
    rw [w.mean_mul, w.mean_sub, w.mean_mul, hm, w.const]
    ring
  simp only [e] at h
  linarith [spread_eq p]

theorem row_cap (p r : ℝ) (hp : 0 < p) (hr : 0 ≤ r)
    (a b : Y → ℝ) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y)
    (hs : ∑ y, a y = r) :
    (∑ y, min (a y) (b y)) - (∑ y, min (a y) (r/p * b y)) ≤ deficit p r := by
  rw [← sum_sub_distrib, deficit]
  by_cases lo : r < p
  · rw [ite_eq_left lo, ← hs]
    have h (y : Y) : min (a y) (b y) - min (a y) ((∑ z, a z)/p * b y)
        ≤ a y * (1-(∑ z, a z)/p) := by
      rw [hs]
      have le := (div_le_one hp).2 lo.le
      have nn := div_nonneg hr hp.le
      have g : r/p * min (a y) (b y) ≤ min (a y) (r/p * b y) := by
        refine le_min ?_ (mul_le_mul_of_nonneg_left (min_le_right _ _) nn)
        exact (mul_le_mul_of_nonneg_left (min_le_left _ _) nn).trans
          (mul_le_of_le_one_left (ha y) le)
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left (a y) (b y)) (sub_nonneg.mpr le)]
    rw [sum_mul]
    exact sum_le_sum (fun y _ => h y)
  · rw [ite_eq_right lo]
    have h1 := (one_le_div hp).2 (le_of_not_gt lo)
    apply sum_nonpos
    intro y _
    exact sub_nonpos.mpr (min_le_min le_rfl (le_mul_of_one_le_left (hb y) h1))

theorem pooling (w : Prob T) (a b : T → ℝ) :
    w.mean (fun t => min (a t) (b t)) ≤ min (w.mean a) (w.mean b) :=
  le_min (w.mono fun _ => min_le_left _ _) (w.mono fun _ => min_le_right _ _)

theorem recorded_gap [Nonempty I] (p : Prob I) (w : Prob T)
    (r : T → Prob I) (hp : ∀ i, 0 < p.p i)
    (hm : ∀ i, w.mean (fun t => (r t).p i) = p.p i)
    (a b : T → I → Y → ℝ) (ha : ∀ t i y, 0 ≤ a t i y)
    (hb : ∀ t i y, 0 ≤ b t i y) (hs : ∀ t i, ∑ y, a t i y = (r t).p i) :
    (1 - ∑ i, ∑ y, min (w.mean (fun t => a t i y))
        (w.mean (fun t => (r t).p i / p.p i * b t i y))) -
    (1 - w.mean (fun t => ∑ i, ∑ y, min (a t i y) (b t i y))) ≤
      (1 - 1/(Fintype.card I : ℝ))/4 - spread p/8 := by
  let c (t : T) (i : I) (y : Y) := (r t).p i / p.p i * b t i y
  have h (t : T) :
      (∑ i, ∑ y, min (a t i y) (b t i y)) - (∑ i, ∑ y, min (a t i y) (c t i y))
      ≤ ∑ i, deficit (p.p i) ((r t).p i) := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun i _ =>
      row_cap _ _ (hp i) ((r t).nn i) _ _ (ha t i) (hb t i) (hs t i)
  have hh := (w.mono h).trans (deficit_bound p w r hm)
  rw [w.mean_sub] at hh
  have o : w.mean (fun t => ∑ i, ∑ y, min (a t i y) (c t i y)) ≤
      ∑ i, ∑ y, min (w.mean (fun t => a t i y)) (w.mean (fun t => c t i y)) := by
    rw [w.mean_sum]
    apply sum_le_sum
    intro i _
    rw [w.mean_sum]
    exact sum_le_sum fun y _ => pooling w (fun t => a t i y) (fun t => c t i y)
  unfold c at *
  linarith only [hh,o]

theorem path_cap (p q d b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (hb : 0 ≤ b) :
    min (d*p) (b*q) - d*min p q ≤ b*p/4 := by
  rcases le_total p q with pq|qp
  · rw [min_eq_left pq]
    linarith [min_le_left (d*p) (b*q), mul_nonneg hb hp]
  rw [min_eq_right qp]
  by_cases h : 0 < p
  · apply le_of_mul_le_mul_left _ h
    linarith only [
      mul_le_mul_of_nonneg_left (min_le_left (d*p) (b*q)) hq,
      mul_le_mul_of_nonneg_left (min_le_right (d*p) (b*q)) (sub_nonneg.mpr qp),
      mul_nonneg hb (sq_nonneg (p-2*q))]
  have e := le_antisymm (le_of_not_gt h) hp
  rw [e, mul_zero, mul_zero]
  linarith [min_le_left (0:ℝ) (b*q), mul_nonneg hd hq]

theorem horizon_cap (p q d b : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hd : ∀ i, 0 ≤ d i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i, b i * p i = 1) :
    (1 - ∑ i, d i * min (p i) (q i)) -
      (1 - ∑ i, min (d i * p i) (b i * q i)) ≤ 1/4 := by
  have h := sum_le_sum (s := univ) fun i _ =>
    path_cap _ _ _ _ (hp i) (hq i) (hd i) (hb i)
  simp only [sum_sub_distrib, div_eq_mul_inv, ← sum_mul, hs] at h
  linarith

theorem recorded_upper (p q d : I → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i * p i = 1) :
    (1 - ∑ i, d i * min (p i) (q i)) ≤ ∑ i, d i * p i * (1 - q i) := by
  have h : ∑ i, d i * p i * q i ≤ ∑ i, d i * min (p i) (q i) := by
    apply sum_le_sum
    intro i _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_min (mul_le_of_le_one_right (hp i).1 (hq i).2)
        (mul_le_of_le_one_left (hq i).1 (hp i).2)) (hd i)
  simp only [mul_sub, mul_one, sum_sub_distrib, hs]
  linarith

theorem deterministic_upper (p q d : I → ℝ)
    (hp : ∀ i, p i = 0 ∨ p i = 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hs : ∑ i, d i * p i = 1) :
    (1 - ∑ i, d i * min (p i) (q i)) = ∑ i, d i * p i * (1 - q i) := by
  have h (i : I) : d i * min (p i) (q i) = d i * p i * q i := by
    rcases hp i with e|e
    · rw [e, min_eq_left (hq i).1, mul_zero, zero_mul]
    · rw [e, min_eq_right (hq i).2, mul_one]
  simp only [h, mul_sub, mul_one, sum_sub_distrib, hs]

end
end Credit.Access
#print axioms Credit.Access.deficit_bound
#print axioms Credit.Access.recorded_gap

#print axioms Credit.Access.horizon_cap
#print axioms Credit.Access.recorded_upper
#print axioms Credit.Access.deterministic_upper
