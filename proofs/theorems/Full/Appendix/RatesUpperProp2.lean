import Full.Appendix.RatesUpperAug

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

def ru_E (T : Tree) (p π q : Tab T) (ℓ : Run1 T → ℝ) : ℝ := ∑ a, augMass (reps 1) T p π q a * ℓ a

def ru_Rep (T : Tree) (p π q : Tab T) (ω : Path T) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (l₀ : Run1 T → ℝ) (l : ι → Run1 T → ℝ),
    ru_E T p π q l₀ = mass q π ω ∧ (∀ j, ru_E T p π q (l j) = 0) ∧
    ∀ p' π' q' : Tab T, Rows false T p' → Rows true T π' → Rows false T q' →
      mass q' π' ω ≤ ru_E T p' π' q' l₀ + ∑ j, ru_E T p' π' q' (l j) ^ 2

theorem ru_ineq {x₀ x y y₀ u₀ u s W : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1) (hy₀ : 0 ≤ y₀)
    (hy₀' : y₀ ≤ 1) (hu₀ : 0 ≤ u₀) (hs : 0 ≤ s) (hW' : W ≤ 1) (h : W ≤ u + s) :
    y * W ≤ y₀ * u₀ + y₀ / x₀ * (x * (u - u₀)) + u₀ * (y - y₀) + ((4 / x₀ * (x - x₀)) ^ 2 + (4 / x₀ * (y - y₀)) ^ 2
      + (4 / x₀ * (x * (u - u₀))) ^ 2 + (4 / x₀ * x) ^ 2 * s) := by
  obtain ⟨L, hL⟩ : ∃ L, L = x * (u - u₀) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / x₀ := ⟨_, rfl⟩
  rw [← hL]
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : 1 ≤ t := by rw [ht, le_div_iff₀ hx₀]; linarith
  have tx : t * x₀ = 1 := by rw [ht]; field_simp
  have e1 : y₀ / x₀ = y₀ * t := by rw [ht]; ring
  have e2 : 4 / x₀ = 4 * t := by rw [ht]; ring
  rw [e1, e2]
  have hq : ∀ z : ℝ, (4 * t * z) ^ 2 = 16 * (t * z) ^ 2 := fun z => by ring
  rw [hq, hq, hq]
  have s1 : (4 * t * x) ^ 2 * s = 16 * (t * x) ^ 2 * s := by ring
  rw [s1]
  by_cases c : x₀ / 2 ≤ x
  · have x0 : 0 < x := by linarith
    have r1 : 1 / 2 ≤ t * x := by nlinarith
    have h1 : s ≤ 16 * (t * x) ^ 2 * s := by nlinarith [mul_nonneg hs (show 0 ≤ 16 * (t * x) ^ 2 - 1 by nlinarith)]
    have h2 : y * W ≤ y * u + s := by nlinarith [mul_le_mul_of_nonneg_left h hy, mul_le_of_le_one_left hs hy']

    have r2 : 0 < 1 / x := by positivity
    have r3 : 1 / x ≤ 2 * t := by rw [div_le_iff₀ x0]; nlinarith
    have eu : u - u₀ = L * (1 / x) := by rw [hL]; field_simp
    have eu2 : u - u₀ = t * L - t * (x - x₀) * (u - u₀) := by
      have : t * L - t * (x - x₀) * (u - u₀) = (t * x₀) * (u - u₀) := by rw [hL]; ring
      rw [this, tx, one_mul]
    have b1 : |u - u₀| ≤ 2 * |t * L| := by
      rw [eu, abs_mul, abs_of_pos r2, abs_mul, abs_of_pos t0]
      nlinarith [mul_le_mul_of_nonneg_left r3 (abs_nonneg L)]
    have b2 : |t * (x - x₀) * (u - u₀)| ≤ (t * (x - x₀)) ^ 2 + (t * L) ^ 2 := by
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left b1 (abs_nonneg (t * (x - x₀))), sq_nonneg (|t * (x - x₀)| - |t * L|),
        sq_abs (t * (x - x₀)), sq_abs (t * L)]
    have b3 : |(y - y₀) * (u - u₀)| ≤ (t * (y - y₀)) ^ 2 + (t * L) ^ 2 := by
      rw [abs_mul]
      have : (y - y₀) ^ 2 ≤ (t * (y - y₀)) ^ 2 := by rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg (y - y₀)) (show 0 ≤ t ^ 2 - 1 by nlinarith)]
      nlinarith [mul_le_mul_of_nonneg_left b1 (abs_nonneg (y - y₀)), sq_nonneg (|y - y₀| - |t * L|),
        sq_abs (y - y₀), sq_abs (t * L)]
    have b4 : y₀ * |t * (x - x₀) * (u - u₀)| ≤ |t * (x - x₀) * (u - u₀)| := mul_le_of_le_one_left (abs_nonneg _) hy₀'
    have b5 := mul_le_mul_of_nonneg_left (neg_abs_le (t * (x - x₀) * (u - u₀))) hy₀
    have ex : y * u = y₀ * u₀ + y₀ * (t * L) - y₀ * (t * (x - x₀) * (u - u₀)) + u₀ * (y - y₀) + (y - y₀) * (u - u₀) := by
      have : y₀ * (u - u₀) = y₀ * (t * L - t * (x - x₀) * (u - u₀)) := congrArg (fun z => y₀ * z) eu2
      linarith [this]
    have b6 := le_abs_self ((y - y₀) * (u - u₀))
    have q1 := sq_nonneg (t * (x - x₀))
    have q2 := sq_nonneg (t * (y - y₀))
    have q3 := sq_nonneg (t * L)
    linarith
  · push Not at c
    have r1 : 1 / 4 ≤ (t * (x - x₀)) ^ 2 := by
      have : 1 / 2 ≤ t * (x₀ - x) := by nlinarith
      nlinarith
    have h1 : 0 ≤ 16 * (t * x) ^ 2 * s := by positivity
    have h2 : y * W ≤ 1 := by nlinarith
    have h3 : -(1 / 4 + (t * L) ^ 2) ≤ y₀ * (t * L) := by
      have a1 := mul_le_mul_of_nonneg_left (neg_abs_le (t * L)) hy₀
      have a2 := mul_le_of_le_one_left (abs_nonneg (t * L)) hy₀'
      nlinarith [sq_nonneg (|t * L| - 1 / 2), sq_abs (t * L)]
    have h4 : 0 ≤ u₀ * y := mul_nonneg hu₀ hy
    have q2 := sq_nonneg (t * (y - y₀))
    have q3 := sq_nonneg (t * L)
    nlinarith

section node
variable {c : Bool} {k : ℕ} {f : Fin (k+1) → Tree}

def ru_st (F : Fin (k+1) → (Fin (reps 1 c) → Fin (k+1)) → ℝ) (h : (i : Fin (k+1)) → Run1 (f i) → ℝ) : Run1 (.node c k f) → ℝ :=
  fun a => F a.1 a.2.1 + h a.1 a.2.2

def ru_sub (i : Fin (k+1)) (h : Run1 (f i) → ℝ) : (i : Fin (k+1)) → Run1 (f i) → ℝ :=
  Function.update (fun _ _ => 0) i h

def ru_Y (c : Bool) (i : Fin (k+1)) : Fin (k+1) → (Fin (reps 1 c) → Fin (k+1)) → ℝ :=
  match c with
  | true => fun j _ => if j = i then 1 else 0
  | false => fun _ r => if r (0 : Fin 1) = i then 1 else 0

variable {p π q : Tab (.node c k f)} (hp : Rows false _ p) (hπ : Rows true _ π) (hq : Rows false _ q)

include hp hπ hq

theorem ru_E_st (F : Fin (k+1) → (Fin (reps 1 c) → Fin (k+1)) → ℝ) (h : (i : Fin (k+1)) → Run1 (f i) → ℝ) :
    ru_E _ p π q (ru_st F h) = ∑ i, ∑ r : Fin (reps 1 c) → Fin (k+1), (ru_s c p.1 π.1 i * ∏ j, ru_s c q.1 π.1 (r j)) * F i r +
        ∑ i, ru_s c p.1 π.1 i * ru_E (f i) (p.2 i) (π.2 i) (q.2 i) (h i) := ru_aug_node f hp hπ hq F h

theorem ru_E_sub (i : Fin (k+1)) (h : Run1 (f i) → ℝ) :
    ∑ j, ru_s c p.1 π.1 j * ru_E (f j) (p.2 j) (π.2 j) (q.2 j) (ru_sub i h j) = ru_s c p.1 π.1 i * ru_E (f i) (p.2 i) (π.2 i) (q.2 i) h := by
  rw [Finset.sum_eq_single i]
  · rw [ru_sub, Function.update_self]
  · intro j _ hj
    rw [ru_sub, Function.update_of_ne hj]
    simp [ru_E]
  · simp

theorem ru_E_const (r : ℝ) (g : Fin (k+1) → ℝ) (i : Fin (k+1)) (hg : ∀ j, g j = if j = i then r else 0) :
    ∑ i, (∑ s : Fin (reps 1 c) → Fin (k+1), ru_s c p.1 π.1 i * ∏ j, ru_s c q.1 π.1 (s j)) * g i = r * ru_s c p.1 π.1 i := by
  have dr := ru_draws (ru_s_mem hq hπ).2 (reps 1 c)
  have : ∀ i, (∑ s : Fin (reps 1 c) → Fin (k+1), ru_s c p.1 π.1 i * ∏ j, ru_s c q.1 π.1 (s j)) * g i = ru_s c p.1 π.1 i * g i := fun i => by
    rw [← Finset.mul_sum, dr, mul_one]
  simp_rw [this, hg]
  simp [mul_comm]

theorem ru_E_one : ∑ i, ∑ s : Fin (reps 1 c) → Fin (k+1), (ru_s c p.1 π.1 i * ∏ j, ru_s c q.1 π.1 (s j)) = 1 := by
  have dr := ru_draws (ru_s_mem hq hπ).2 (reps 1 c)
  simp_rw [← Finset.mul_sum, dr, mul_one]
  exact (ru_s_mem hp hπ).2

theorem ru_E_Y (i : Fin (k+1)) :
    ∑ i', ∑ s : Fin (reps 1 c) → Fin (k+1), (ru_s c p.1 π.1 i' * ∏ j, ru_s c q.1 π.1 (s j)) * ru_Y c i i' s = ru_s c q.1 π.1 i := by
  cases c
  · have h1 : ∑ i, p.1 i = 1 := (show p.1 ∈ Simplex _ from hp.1).2
    change ∑ i', ∑ s : Fin 1 → Fin (k+1), (p.1 i' * ∏ j : Fin 1, q.1 (s j)) * (if s 0 = i then 1 else 0) = q.1 i
    have h2 : ∀ i', ∑ s : Fin 1 → Fin (k+1), (p.1 i' * ∏ j : Fin 1, q.1 (s j)) * (if s 0 = i then 1 else 0) = p.1 i' * q.1 i := fun i' => by
      rw [← (Equiv.funUnique (Fin 1) (Fin (k+1))).symm.sum_comp]
      simp
    simp_rw [h2]
    rw [← Finset.sum_mul, h1, one_mul]
  · have := ru_E_const hp hπ hq 1 (fun j => if j = i then 1 else 0) i fun j => rfl
    rw [one_mul] at this
    simp_rw [Finset.sum_mul] at this
    exact this

end node

theorem ru_rep : ∀ (T : Tree) (p π q : Tab T), Rows false T p → Rows true T π → Rows false T q → ∀ ω, 0 < mass p π ω → ru_Rep T p π q ω
  | .leaf, p, π, q, _, _, _, ω, _ => by
    refine ⟨Empty, inferInstance, fun _ => 1, fun j => j.elim, ?_, fun j => j.elim, fun p' π' q' _ _ _ => ?_⟩
    · change ∑ _a : Unit, (1:ℝ) * 1 = 1 * 1; simp
    · change (1:ℝ) * 1 ≤ ∑ _a : Unit, (1:ℝ) * 1 + ∑ j : Empty, _; simp
  | .node c k f, p, π, q, hp, hπ, hq, ⟨i, ω⟩, pos => by
    rw [mass_node] at pos
    have sp := ru_s_mem hp hπ
    have sq := ru_s_mem hq hπ
    set x₀ := ru_s c p.1 π.1 i with hx₀
    set y₀ := ru_s c q.1 π.1 i with hy₀
    have m0 := mass_nonneg (hp.2 i) (hπ.2 i) ω
    have pos' : 0 < x₀ * mass (p.2 i) (π.2 i) ω := pos
    have x0 : 0 < x₀ := lt_of_le_of_ne (sp.1 i) fun h => by rw [← h, zero_mul] at pos'; exact lt_irrefl _ pos'
    have mp : 0 < mass (p.2 i) (π.2 i) ω := lt_of_le_of_ne m0 fun h => by rw [← h, mul_zero] at pos'; exact lt_irrefl _ pos'
    obtain ⟨ι, _, l₀, l, h1, h2, h3⟩ := ru_rep (f i) _ _ _ (hp.2 i) (hπ.2 i) (hq.2 i) ω mp
    set u₀ := mass (q.2 i) (π.2 i) ω with hu₀
    let lin : Run1 (.node c k f) → ℝ := ru_st (fun j r => y₀ * u₀ + (if j = i then -(y₀ / x₀ * u₀) else 0) + u₀ * (ru_Y c i j r - y₀))
      (ru_sub i fun a => y₀ / x₀ * l₀ a)
    let q1 : Run1 (.node c k f) → ℝ := ru_st (fun j _ => (if j = i then 4 / x₀ else 0) - 4) fun _ _ => 0
    let q2 : Run1 (.node c k f) → ℝ := ru_st (fun j r => 4 / x₀ * (ru_Y c i j r - y₀)) fun _ _ => 0
    let q3 : Run1 (.node c k f) → ℝ := ru_st (fun j _ => if j = i then -(4 / x₀ * u₀) else 0) (ru_sub i fun a => 4 / x₀ * l₀ a)
    let q4 : ι → Run1 (.node c k f) → ℝ := fun n => ru_st (fun _ _ => 0) (ru_sub i fun a => 4 / x₀ * l n a)

    have es : ∀ (p' π' q' : Tab (f i)) (r : ℝ) (g : Run1 (f i) → ℝ), ru_E (f i) p' π' q' (fun a => r * g a) = r * ru_E (f i) p' π' q' g :=
      fun p' π' q' r g => by unfold ru_E; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    have E : ∀ (p' π' q' : Tab (.node c k f)) (hp' : Rows false _ p') (hπ' : Rows true _ π') (hq' : Rows false _ q'),
        let x := ru_s c p'.1 π'.1 i
        let y := ru_s c q'.1 π'.1 i
        let u := ru_E (f i) (p'.2 i) (π'.2 i) (q'.2 i) l₀
        ru_E _ p' π' q' lin = y₀ * u₀ + y₀ / x₀ * (x * (u - u₀)) + u₀ * (y - y₀) ∧
        ru_E _ p' π' q' q1 = 4 / x₀ * (x - x₀) ∧ ru_E _ p' π' q' q2 = 4 / x₀ * (y - y₀) ∧
        ru_E _ p' π' q' q3 = 4 / x₀ * (x * (u - u₀)) ∧
        ∀ n, ru_E _ p' π' q' (q4 n) = 4 / x₀ * x * ru_E (f i) (p'.2 i) (π'.2 i) (q'.2 i) (l n) := by
      intro p' π' q' hp' hπ' hq' x y u
      have zero : ∀ j, ru_E (f j) (p'.2 j) (π'.2 j) (q'.2 j) (fun _ => 0) = 0 := fun j => by simp [ru_E]
      have one := ru_E_one hp' hπ' hq'
      have eY := ru_E_Y hp' hπ' hq' i
      refine ⟨?_, ?_, ?_, ?_, fun n => ?_⟩
      · rw [ru_E_st hp' hπ' hq', ru_E_sub hp' hπ' hq', es]
        have := ru_E_const hp' hπ' hq' (-(y₀ / x₀ * u₀)) (fun j => if j = i then -(y₀ / x₀ * u₀) else 0) i fun _ => rfl
        have e : ∀ i' s, (ru_s c p'.1 π'.1 i' * ∏ j : Fin (reps 1 c), ru_s c q'.1 π'.1 (s j)) *
            (y₀ * u₀ + (if i' = i then -(y₀ / x₀ * u₀) else 0) + u₀ * (ru_Y c i i' s - y₀)) =
            (ru_s c p'.1 π'.1 i' * ∏ j, ru_s c q'.1 π'.1 (s j)) * (y₀ * u₀ - u₀ * y₀)
            + (ru_s c p'.1 π'.1 i' * ∏ j, ru_s c q'.1 π'.1 (s j)) * (if i' = i then -(y₀ / x₀ * u₀) else 0)
            + (ru_s c p'.1 π'.1 i' * ∏ j, ru_s c q'.1 π'.1 (s j)) * ru_Y c i i' s * u₀ := fun i' s => by ring
        simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [one, this, eY]; ring
      · rw [ru_E_st hp' hπ' hq']
        have := ru_E_const hp' hπ' hq' (4 / x₀) (fun j => if j = i then 4 / x₀ else 0) i fun _ => rfl
        simp_rw [zero, mul_zero, Finset.sum_const_zero, add_zero, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [this, one, div_mul_cancel₀ _ x0.ne', one_mul]
      · rw [ru_E_st hp' hπ' hq']
        have e : ∀ i' s, (ru_s c p'.1 π'.1 i' * ∏ j : Fin (reps 1 c), ru_s c q'.1 π'.1 (s j)) * (4 / x₀ * (ru_Y c i i' s - y₀)) =
            (ru_s c p'.1 π'.1 i' * ∏ j, ru_s c q'.1 π'.1 (s j)) * ru_Y c i i' s * (4 / x₀)
            - (ru_s c p'.1 π'.1 i' * ∏ j, ru_s c q'.1 π'.1 (s j)) * (4 / x₀ * y₀) := fun i' s => by ring
        simp_rw [zero, mul_zero, Finset.sum_const_zero, add_zero, e, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [eY, one]; ring
      · rw [ru_E_st hp' hπ' hq', ru_E_sub hp' hπ' hq', es]
        have := ru_E_const hp' hπ' hq' (-(4 / x₀ * u₀)) (fun j => if j = i then -(4 / x₀ * u₀) else 0) i fun _ => rfl
        simp_rw [← Finset.sum_mul]
        rw [this]; ring
      · rw [ru_E_st hp' hπ' hq', ru_E_sub hp' hπ' hq', es]
        simp only [mul_zero, Finset.sum_const_zero, zero_add]; ring
    have Ed := E p π q hp hπ hq
    have k1 : ru_E (f i) (p.2 i) (π.2 i) (q.2 i) l₀ = u₀ := h1
    have r0 : ru_s c p.1 π.1 i = x₀ := rfl
    have r1 : ru_s c q.1 π.1 i = y₀ := rfl
    simp only [k1, r0, r1, sub_self, mul_zero, add_zero] at Ed
    obtain ⟨d0, d1, d2, d3, d4⟩ := Ed
    refine ⟨ι ⊕ Fin 3, inferInstance, lin, Sum.elim q4 ![q1, q2, q3], ?_, ?_, ?_⟩
    · rw [d0, mass_node]; rfl
    · rintro (n | n)
      · change ru_E _ p π q (q4 n) = 0
        rw [d4 n, h2 n, mul_zero]
      · fin_cases n
        · exact d1
        · exact d2
        · exact d3
    · intro p' π' q' hp' hπ' hq'
      obtain ⟨e0, e1, e2, e3, e4⟩ := E p' π' q' hp' hπ' hq'
      have spi := ru_s_mem hp' hπ'
      have sqi := ru_s_mem hq' hπ'
      have le1 : ∀ {t : Fin (k+1) → ℝ}, t ∈ Simplex (Fin (k+1)) → t i ≤ 1 := fun ht => by
        rw [← ht.2]; exact Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      change mass q' π' (⟨i, ω⟩ : Path (.node c k f)) ≤ ru_E _ p' π' q' lin +
        (∑ n, ru_E _ p' π' q' (q4 n) ^ 2 + (ru_E _ p' π' q' q1 ^ 2 + ru_E _ p' π' q' q2 ^ 2 + ru_E _ p' π' q' q3 ^ 2))
      simp_rw [e4, mul_pow _ (ru_E _ _ _ _ _), ← Finset.mul_sum]
      rw [e0, e1, e2, e3, mass_node]
      have key := ru_ineq (x := ru_s c p'.1 π'.1 i) (y := ru_s c q'.1 π'.1 i) (y₀ := y₀) (u₀ := u₀) x0 (le1 sp) (spi.1 i) (sqi.1 i) (le1 sqi)
        (sq.1 i) (le1 sq) (mass_nonneg (hq.2 i) (hπ.2 i) ω) (Finset.sum_nonneg fun n _ => sq_nonneg _)
        (mass_le_one (hq'.2 i) (hπ'.2 i) ω) (h3 (p'.2 i) (π'.2 i) (q'.2 i) (hp'.2 i) (hπ'.2 i) (hq'.2 i))
      refine le_trans key (le_of_eq ?_)
      ring

theorem ru_bilin {p π q : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (hq : Rows false T q) {ι : Type} [Fintype ι]
    (g : Run1 T → ℝ) (l : ι → Run1 T → ℝ) :
    ∑ a, ∑ b, augMass (reps 1) T p π q a * augMass (reps 1) T p π q b * (g a - ∑ j, l j a * l j b) =
      ru_E T p π q g - ∑ j, ru_E T p π q (l j) ^ 2 := by
  have one := augMass_sum (e := reps 1) T hp hπ hq
  have e : ∀ a b, augMass (reps 1) T p π q a * augMass (reps 1) T p π q b * (g a - ∑ j, l j a * l j b) =
      augMass (reps 1) T p π q a * g a * augMass (reps 1) T p π q b
      - ∑ j, (augMass (reps 1) T p π q a * l j a) * (augMass (reps 1) T p π q b * l j b) := fun a b => by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, one, mul_one]
  congr 1
  have : ∀ a, ∑ b, ∑ j, (augMass (reps 1) T p π q a * l j a) * (augMass (reps 1) T p π q b * l j b) =
      ∑ j, (augMass (reps 1) T p π q a * l j a) * ru_E T p π q (l j) := fun a => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; rfl
  simp_rw [this]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, pow_two]; rfl

theorem proposition2 : Proposition2 := by
  classical
  intro T p q π hp hq hπ
  have ex : ∀ ω : Path T, ∃ H : Run1 T → Run1 T → ℝ, mass q π ω < mass p π ω →
      (∑ a, ∑ b, augMass (reps 1) T p π q a * augMass (reps 1) T p π q b * H a b = mass p π ω - mass q π ω) ∧
      ∀ p' q' π' : Tab T, Rows false T p' → Rows false T q' → Rows true T π' →
        ∑ a, ∑ b, augMass (reps 1) T p' π' q' a * augMass (reps 1) T p' π' q' b * H a b ≤ mass p' π' ω - mass q' π' ω := by
    intro ω
    by_cases h : mass q π ω < mass p π ω
    · obtain ⟨ι, _, l₀, l, h1, h2, h3⟩ := ru_rep T p π q hp hπ hq ω ((mass_nonneg hq hπ ω).trans_lt h)
      refine ⟨fun a b => ((if Aug.run T a = ω then 1 else 0) - l₀ a) - ∑ j, l j a * l j b, fun _ => ?_⟩
      have run : ∀ p' q' π' : Tab T, Rows false T p' → Rows false T q' → Rows true T π' →
          ru_E T p' π' q' (fun a => (if Aug.run T a = ω then 1 else 0) - l₀ a) = mass p' π' ω - ru_E T p' π' q' l₀ := by
        intro p' q' π' hp' hq' hπ'
        have := augMass_run (e := reps 1) T p' π' q' hp' hπ' hq' fun w => if w = ω then 1 else 0
        unfold ru_E
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [this]; simp
      refine ⟨?_, fun p' q' π' hp' hq' hπ' => ?_⟩
      · rw [ru_bilin hp hπ hq, run p q π hp hq hπ, h1]
        simp [h2]
      · rw [ru_bilin hp' hπ' hq', run p' q' π' hp' hq' hπ']
        linarith [h3 p' π' q' hp' hπ' hq']
    · exact ⟨fun _ _ => 0, fun h' => absurd h' h⟩
  choose H hH using ex
  have sw : ∀ (m : Run1 T → ℝ), ∑ a, ∑ b, m a * m b * (∑ ω, if mass q π ω < mass p π ω then H ω a b else 0) =
      ∑ ω, if mass q π ω < mass p π ω then ∑ a, ∑ b, m a * m b * H ω a b else 0 := by
    intro m
    simp_rw [Finset.mul_sum]
    have : ∀ a, ∑ b, ∑ ω, m a * m b * (if mass q π ω < mass p π ω then H ω a b else 0) =
        ∑ ω, ∑ b, m a * m b * (if mass q π ω < mass p π ω then H ω a b else 0) := fun a => Finset.sum_comm
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  refine ⟨fun a b => ∑ ω, if mass q π ω < mass p π ω then H ω a b else 0, ?_, fun p' q' π' hp' hq' hπ' => ?_⟩
  · rw [sw]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs with h
    · rw [(hH ω h).1, max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]
  · rw [sw]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with h
    · exact ((hH ω h).2 p' q' π' hp' hq' hπ').trans (le_max_left _ _)
    · exact le_max_right _ _

end Full
