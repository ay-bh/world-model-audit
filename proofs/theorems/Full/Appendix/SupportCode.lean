import Full.Defs

open scoped BigOperators

noncomputable section
namespace Full

def sbN (k : ℕ) : ℕ := 2 ^ (⌊Real.log k / 2⌋₊ + 1)

def sbQ (k : ℕ) (i : Fin k) (d : ℝ) : Bool :=
  if i.1 < k / 2 then decide (Even ⌊-Real.log d / 4 + (i.1:ℝ) / ((k / 2 : ℕ):ℝ)⌋)
  else Nat.testBit ((i.1 - k / 2) % sbN k) ⌊-Real.log d / 4⌋₊

theorem sbQ_meas (k : ℕ) (i : Fin k) : Measurable (sbQ k i) := by
  have m : Measurable fun d : ℝ => -Real.log d / 4 := (Real.measurable_log.neg).div_const _
  unfold sbQ
  by_cases h : i.1 < k / 2
  · simp only [h, ite_true]
    exact (measurable_of_countable fun z : ℤ => decide (Even z)).comp (Int.measurable_floor.comp (m.add_const _))
  · simp only [h, ite_false]
    exact (measurable_of_countable fun z : ℕ => Nat.testBit ((i.1 - k / 2) % sbN k) z).comp (Nat.measurable_floor.comp m)

def sbC (k : ℕ) (d g : ℝ) : ℕ := (Finset.univ.filter fun i : Fin k => sbQ k i d ≠ sbQ k i g).card

theorem sb_par (m : ℕ) {a b : ℝ} (hab : a ≤ b) (h1 : b - a < 1) :
    m * (b - a) - 1 ≤ ((Finset.range m).filter fun i : ℕ =>
      decide (Even ⌊a + (i:ℝ) / m⌋) ≠ decide (Even ⌊b + (i:ℝ) / m⌋)).card := by
  have each : ∀ i : ℕ, ⌊b + (i:ℝ) / m⌋ - ⌊a + (i:ℝ) / m⌋
      ≤ if decide (Even ⌊a + (i:ℝ) / m⌋) ≠ decide (Even ⌊b + (i:ℝ) / m⌋) then 1 else 0 := fun i => by
    have h2 : ⌊a + (i:ℝ) / m⌋ ≤ ⌊b + (i:ℝ) / m⌋ := Int.floor_le_floor (by linarith)
    have h3 : ⌊b + (i:ℝ) / m⌋ < ⌊a + (i:ℝ) / m⌋ + 2 := by
      have e1 := Int.floor_le (b + (i:ℝ) / m)
      have e2 := Int.lt_floor_add_one (a + (i:ℝ) / m)
      have : ((⌊b + (i:ℝ) / m⌋ : ℤ) : ℝ) < ((⌊a + (i:ℝ) / m⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    generalize ⌊a + (i:ℝ) / m⌋ = x at *
    generalize ⌊b + (i:ℝ) / m⌋ = y at *
    rcases (by omega : y = x ∨ y = x + 1) with rfl | rfl
    · simp
    · have : decide (Even x) ≠ decide (Even (x+1)) := by
        rw [Ne, decide_eq_decide, Int.even_add_one]; tauto
      rw [ite_eq_left this]; omega
  have s := Finset.sum_le_sum (s := Finset.range m) fun i _ => each i
  rw [Finset.sum_sub_distrib, Int.sum_floor_add_div, Int.sum_floor_add_div, ← Finset.sum_filter, Finset.sum_const, nsmul_one] at s
  have s' : ((⌊m * b⌋ - ⌊m * a⌋ : ℤ) : ℝ) ≤ ((((Finset.range m).filter fun i : ℕ =>
      decide (Even ⌊a + (i:ℝ) / m⌋) ≠ decide (Even ⌊b + (i:ℝ) / m⌋)).card : ℤ) : ℝ) := by exact_mod_cast s
  push_cast at s'
  have e1 := Int.floor_le (m * a)
  have e2 := Int.lt_floor_add_one (m * b)
  linarith

theorem sb_half {B u v : ℕ} (hu : u < B) (huv : u ≠ v) :
    2 * ((Finset.range (2 ^ B)).filter fun j => Nat.testBit j u ≠ Nat.testBit j v).card = 2 ^ B := by
  have flip : ∀ j, (Nat.testBit (j ^^^ 2 ^ u) u ≠ Nat.testBit (j ^^^ 2 ^ u) v) ↔ ¬ (Nat.testBit j u ≠ Nat.testBit j v) := fun j => by
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne huv]
    cases Nat.testBit j u <;> cases Nat.testBit j v <;> simp
  have lt : ∀ j < 2 ^ B, j ^^^ 2 ^ u < 2 ^ B := fun j hj =>
    Nat.xor_lt_two_pow hj (Nat.pow_lt_pow_right (by norm_num) hu)
  have inv : ∀ j, (j ^^^ 2 ^ u) ^^^ 2 ^ u = j := fun j => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have e : ((Finset.range (2 ^ B)).filter fun j => Nat.testBit j u ≠ Nat.testBit j v).card
      = ((Finset.range (2 ^ B)).filter fun j => ¬ (Nat.testBit j u ≠ Nat.testBit j v)).card := by
    refine Finset.card_bij' (fun j _ => j ^^^ 2 ^ u) (fun j _ => j ^^^ 2 ^ u) ?_ ?_ (fun j _ => inv j) (fun j _ => inv j)
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨lt j hj.1, by rw [flip]; exact not_not.2 hj.2⟩
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨lt j hj.1, by rw [flip]; exact hj.2⟩
  have s := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ B)) (fun j => Nat.testBit j u ≠ Nat.testBit j v)
  rw [← e, Finset.card_range] at s
  omega

theorem sb_cycle {N m : ℕ} (p : ℕ → Prop) [DecidablePred p] (hN : 0 < N)
    (h : N ≤ 2 * ((Finset.range N).filter p).card) (hm : N ≤ m) :
    m ≤ 4 * ((Finset.range m).filter fun j => p (j % N)).card := by
  have cyc : ∀ r : ℕ, Nat.count (fun j => p (j % N)) (r * N) = r * Nat.count p N := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, Nat.count_add, ih, Nat.succ_mul]
      congr 1
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      refine Finset.filter_congr fun j hj => ?_
      rw [Nat.mul_comm r N, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 hj)]
  rw [← Nat.count_eq_card_filter_range] at h ⊢
  have q1 : 1 ≤ m / N := (Nat.one_le_div_iff hN).2 hm
  have q2 : m < (m / N + 1) * N := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ m hN
  have q3 : m / N * N ≤ m := Nat.div_mul_le_self m N
  have mono := Nat.count_monotone (fun j => p (j % N)) q3
  rw [cyc] at mono
  nlinarith [Nat.mul_le_mul_left (m / N) h]

theorem sb_size {k : ℕ} (hk : 144 ≤ k) : sbN k ≤ k / 2 := by
  have k0 : (144:ℝ) ≤ k := by exact_mod_cast hk
  have s0 : 12 ≤ Real.sqrt k := by
    rw [show (12:ℝ) = Real.sqrt 144 by rw [show (144:ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt k0
  have sq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (by linarith)
  have l0 : 0 ≤ Real.log k / 2 := by have := Real.log_nonneg (by linarith : (1:ℝ) ≤ k); linarith
  have h1 : (2:ℝ) ^ ⌊Real.log k / 2⌋₊ ≤ Real.sqrt k := by
    calc (2:ℝ) ^ ⌊Real.log k / 2⌋₊ ≤ Real.exp 1 ^ ⌊Real.log k / 2⌋₊ :=
          pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (1:ℝ); linarith) _
      _ = Real.exp ⌊Real.log k / 2⌋₊ := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ Real.exp (Real.log k / 2) := Real.exp_le_exp.2 (Nat.floor_le l0)
      _ = Real.sqrt k := by rw [← Real.log_sqrt (by linarith), Real.exp_log (by linarith)]
  have h2 : (sbN k : ℝ) ≤ 2 * Real.sqrt k := by
    unfold sbN; push_cast; rw [pow_succ]; linarith
  have h3 : (2 * sbN k : ℕ) ≤ k := by
    have : ((2 * sbN k : ℕ) : ℝ) ≤ k := by push_cast; nlinarith
    exact_mod_cast this
  omega

theorem sb_code {k : ℕ} (hk : 144 ≤ k) {d g : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (hg : 1 / (k:ℝ) ^ 2 ≤ g) :
    max (d - g) 0 / d ≤ 12 * (sbC k d g + 1) / k := by
  have k0 : (144:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  rcases le_or_gt d g with h | h
  · rw [max_eq_right (by linarith), zero_div]; positivity
  have g0 : 0 < g := lt_of_lt_of_le (by positivity) hg
  have dp : 0 < d := g0.trans h
  rw [max_eq_left (by linarith), sub_div, div_self dp.ne']
  obtain ⟨m, hm⟩ : ∃ m, m = k / 2 := ⟨_, rfl⟩
  have m3 : (k:ℝ) ≤ 3 * m := by
    have : k ≤ 3 * m := by omega
    exact_mod_cast this
  have mp : (0:ℝ) < m := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = -Real.log d / 4 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -Real.log g / 4 := ⟨_, rfl⟩
  have lg : Real.log g < Real.log d := Real.log_lt_log g0 h
  have a0 : 0 ≤ a := by have := Real.log_nonpos d0 d1; linarith
  have up : 1 - g / d ≤ 4 * (b - a) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos dp g0)
    rw [inv_div, Real.log_div dp.ne' g0.ne'] at this
    linarith
  have up1 : 1 - g / d ≤ 1 := by have := div_pos g0 dp; linarith
  rcases lt_or_ge (b - a) 1 with hs | hs
  · have key := sb_par m (by linarith : a ≤ b) hs
    have card : ((Finset.range m).filter fun i : ℕ =>
        decide (Even ⌊a + (i:ℝ) / m⌋) ≠ decide (Even ⌊b + (i:ℝ) / m⌋)).card ≤ sbC k d g := by
      refine Finset.card_le_card_of_injOn (fun i => if h : i < k then ⟨i, h⟩ else ⟨0, by omega⟩) ?_ ?_
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
        have ik : i < k := by omega
        simp only [ik, dite_true, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        unfold sbQ
        simp only [← hm, hi.1, ite_true, ← ha, ← hb]; exact hi.2
      · intro i hi j hj hij
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
        have ik : i < k := by omega
        have jk : j < k := by omega
        simpa [ik, jk] using hij
    have card' : (((Finset.range m).filter fun i : ℕ =>
        decide (Even ⌊a + (i:ℝ) / m⌋) ≠ decide (Even ⌊b + (i:ℝ) / m⌋)).card : ℝ) ≤ sbC k d g := by exact_mod_cast card
    rw [le_div_iff₀ kp]
    have c0 : 0 ≤ b - a := by linarith
    have q1 : (1 - g / d) * k ≤ 4 * (b - a) * (3 * m) := by
      refine (mul_le_mul_of_nonneg_right up kp.le).trans (mul_le_mul_of_nonneg_left m3 (by linarith))
    nlinarith
  · have uv : ⌊a⌋₊ ≠ ⌊b⌋₊ := by
      have : ⌊a⌋₊ + 1 ≤ ⌊b⌋₊ := by
        rw [← Nat.floor_add_one a0]; exact Nat.floor_le_floor (by linarith)
      omega
    have ub : ⌊a⌋₊ < ⌊Real.log k / 2⌋₊ + 1 := by
      refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      have h1 : Real.log (1 / (k:ℝ) ^ 2) ≤ Real.log g := Real.log_le_log (by positivity) hg
      rw [one_div, Real.log_inv, Real.log_pow] at h1
      push_cast at h1; linarith
    have half := sb_half ub uv
    have key := sb_cycle (N := sbN k) (m := m) (fun j => Nat.testBit j ⌊a⌋₊ ≠ Nat.testBit j ⌊b⌋₊) (by unfold sbN; positivity)
      (by unfold sbN; exact half.ge) (hm ▸ sb_size hk)
    have card : ((Finset.range m).filter fun j => Nat.testBit (j % sbN k) ⌊a⌋₊ ≠ Nat.testBit (j % sbN k) ⌊b⌋₊).card ≤ sbC k d g := by
      refine Finset.card_le_card_of_injOn (fun i => if h : m + i < k then ⟨m + i, h⟩ else ⟨0, by omega⟩) ?_ ?_
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
        have ik : m + i < k := by omega
        simp only [ik, dite_true, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        unfold sbQ
        have nl : ¬ (m + i < m) := by omega
        simp only [← hm, nl, ite_false, ← ha, ← hb, Nat.add_sub_cancel_left]; exact hi.2
      · intro i hi j hj hij
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
        have ik : m + i < k := by omega
        have jk : m + j < k := by omega
        simpa [ik, jk] using hij
    have c1 : (m:ℝ) ≤ 4 * sbC k d g := by
      have : m ≤ 4 * sbC k d g := key.trans (Nat.mul_le_mul_left 4 card)
      exact_mod_cast this
    rw [le_div_iff₀ kp]
    nlinarith

end Full
