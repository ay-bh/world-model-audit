import Full.Appendix.FiniteLowerStat

open scoped BigOperators

noncomputable section
namespace Full

theorem tl_mean_one {Ω : Type*} [Fintype Ω] {m g : Ω → ℝ} (m0 : ∀ w, 0 ≤ m w) (m1 : ∑ w, m w = 1) (g1 : ∀ w, g w ≤ 1)
    (h : ∑ w, g w * m w = 1) : ∀ w, 0 < m w → g w = 1 := by
  have h1 : ∑ w, m w * (1 - g w) = 0 := by
    have : ∀ w, m w * (1 - g w) = m w - g w * m w := fun w => by ring
    simp_rw [this]; rw [Finset.sum_sub_distrib, m1, h]; ring
  intro w hw
  have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => mul_nonneg (m0 w) (by linarith [g1 w])).1 h1 w (Finset.mem_univ w)
  have := (mul_eq_zero.1 this).resolve_left hw.ne'
  linarith

theorem tl_mean_eq_one {Ω : Type*} [Fintype Ω] {m g : Ω → ℝ} (m0 : ∀ w, 0 ≤ m w) (m1 : ∑ w, m w = 1)
    (h : ∀ w, 0 < m w → g w = 1) : ∑ w, g w * m w = 1 := by
  rw [← m1]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases (m0 w).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
  · rw [h w h0, one_mul]

theorem tl_stat_one : ∀ (T : Tree) (P Q : ℝ) (p q π : Tab T) (g : Path T → ℝ), 0 ≤ P → 0 ≤ Q → Rows false T p →
    Rows false T q → Rows true T π → tl_Stat T P Q p q π g → (∀ w, 0 ≤ g w) → (∀ w, g w ≤ 1) →
    (∀ w, Q * mass q π w < P * mass p π w → g w = 1) → (∀ w, P * mass p π w < Q * mass q π w → g w = 0) →
    0 < ∑ w, g w * (P * mass p π w - Q * mass q π w) → ∀ w, 0 < mass p π w → g w = 1
  | .leaf, P, Q, p, q, π, g, _, _, _, _, _, _, _, _, hi, lo, pos, w, _ => by
    have e : ∑ v : Path .leaf, g v * (P * mass p π v - Q * mass q π v) = g w * (P * mass p π w - Q * mass q π w) :=
      Fintype.sum_eq_single (α := Unit) (f := fun v : Unit => g v * (P * mass p π v - Q * mass q π v)) w fun v hv => absurd rfl hv
    rw [e] at pos
    rcases lt_trichotomy (Q * mass q π w) (P * mass p π w) with h | h | h
    · exact hi w h
    · rw [h, sub_self, mul_zero] at pos; exact absurd pos (lt_irrefl _)
    · rw [lo w h, zero_mul] at pos; exact absurd pos (lt_irrefl _)
  | .node false k f, P, Q, p, q, π, g, hP, hQ, hp, hq, hπ, st, g0, g1, hi, lo, pos, ⟨j, w⟩, hw => by
    have rp : p.1 ∈ Simplex _ := by simpa using hp.1
    have rq : q.1 ∈ Simplex _ := by simpa using hq.1
    have mp : ∀ i w, mass p π (⟨i, w⟩ : Path (.node false k f)) = p.1 i * mass (p.2 i) (π.2 i) w := fun i w => by
      rw [mass_node]; simp
    have mq : ∀ i w, mass q π (⟨i, w⟩ : Path (.node false k f)) = q.1 i * mass (q.2 i) (π.2 i) w := fun i w => by
      rw [mass_node]; simp
    have np : ∀ i w, 0 ≤ mass (p.2 i) (π.2 i) w := fun i w => mass_nonneg (hp.2 i) (hπ.2 i) w
    have nq : ∀ i w, 0 ≤ mass (q.2 i) (π.2 i) w := fun i w => mass_nonneg (hq.2 i) (hπ.2 i) w
    rw [sum_path] at pos
    obtain ⟨i, _, hpos⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0:ℝ)) (s := Finset.univ) (by simpa using pos)
    have Pi0 : 0 < P * p.1 i := by
      by_contra hn
      have h0 : P * p.1 i = 0 := le_antisymm (not_lt.1 hn) (mul_nonneg hP (rp.1 i))
      refine absurd hpos (not_lt.2 (Finset.sum_nonpos fun w _ => mul_nonpos_of_nonneg_of_nonpos (g0 _) ?_))
      rw [mp, mq, ← mul_assoc, h0, zero_mul, zero_sub, neg_nonpos]
      exact mul_nonneg hQ (mul_nonneg (rq.1 i) (nq i w))
    have pi0 : 0 < p.1 i := lt_of_le_of_ne (rp.1 i) fun h => by rw [← h, mul_zero] at Pi0; exact lt_irrefl _ Pi0
    have P0 : 0 < P := lt_of_le_of_ne hP fun h => by rw [← h, zero_mul] at Pi0; exact lt_irrefl _ Pi0
    have sc := tl_stat_child st i
    simp only [Bool.false_eq_true, ite_false] at sc
    have one := tl_stat_one (f i) (P * p.1 i) (Q * q.1 i) (p.2 i) (q.2 i) (π.2 i) (fun w => g ⟨i, w⟩) Pi0.le
      (mul_nonneg hQ (rq.1 i)) (hp.2 i) (hq.2 i) (hπ.2 i) sc (fun w => g0 _) (fun w => g1 _)
      (fun w h => hi ⟨i, w⟩ (by rw [mp, mq]; linarith)) (fun w h => lo ⟨i, w⟩ (by rw [mp, mq]; linarith))
      (hpos.trans_le (le_of_eq (Finset.sum_congr rfl fun w _ => by rw [mp, mq]; ring)))
    have A1 := tl_mean_eq_one (np i) (mass_sum _ _ _ (hp.2 i) (hπ.2 i)) one
    have eq := tl_stat_obs st rp P0.ne'
    rw [mp] at hw
    have pj : 0 < p.1 j := lt_of_le_of_ne (rp.1 j) fun h => by rw [← h, zero_mul] at hw; exact lt_irrefl _ hw
    have mj : 0 < mass (p.2 j) (π.2 j) w := lt_of_le_of_ne (np j w) fun h => by rw [← h, mul_zero] at hw; exact lt_irrefl _ hw
    exact tl_mean_one (np j) (mass_sum _ _ _ (hp.2 j) (hπ.2 j)) (fun w => g1 ⟨j, w⟩) (((eq j pj).trans (eq i pi0).symm).trans A1) w mj
  | .node true k f, P, Q, p, q, π, g, hP, hQ, hp, hq, hπ, st, g0, g1, hi, lo, pos, ⟨j, w⟩, hw => by
    have rπ : π.1 ∈ Simplex _ := by simpa using hπ.1
    have mp : ∀ i w, mass p π (⟨i, w⟩ : Path (.node true k f)) = π.1 i * mass (p.2 i) (π.2 i) w := fun i w => by
      rw [mass_node]; simp
    have mq : ∀ i w, mass q π (⟨i, w⟩ : Path (.node true k f)) = π.1 i * mass (q.2 i) (π.2 i) w := fun i w => by
      rw [mass_node]; simp
    have np : ∀ i w, 0 ≤ mass (p.2 i) (π.2 i) w := fun i w => mass_nonneg (hp.2 i) (hπ.2 i) w
    have e1 : ∀ i, ∑ w, g ⟨i, w⟩ * (P * mass p π ⟨i, w⟩ - Q * mass q π ⟨i, w⟩)
        = π.1 i * (P * ∑ w, g ⟨i, w⟩ * mass (p.2 i) (π.2 i) w - Q * ∑ w, g ⟨i, w⟩ * mass (q.2 i) (π.2 i) w) := fun i => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [mp, mq]; ring
    rw [sum_path] at pos
    simp_rw [e1] at pos
    have eq := tl_stat_act st rπ
    rw [mp] at hw
    have πj : 0 < π.1 j := lt_of_le_of_ne (rπ.1 j) fun h => by rw [← h, zero_mul] at hw; exact lt_irrefl _ hw
    have mj : 0 < mass (p.2 j) (π.2 j) w := lt_of_le_of_ne (np j w) fun h => by rw [← h, mul_zero] at hw; exact lt_irrefl _ hw
    have sc := tl_stat_child st j
    simp only [ite_true] at sc
    exact tl_stat_one (f j) (P * π.1 j) (Q * π.1 j) (p.2 j) (q.2 j) (π.2 j) (fun w => g ⟨j, w⟩) (mul_nonneg hP (rπ.1 j))
      (mul_nonneg hQ (rπ.1 j)) (hp.2 j) (hq.2 j) (hπ.2 j) sc (fun w => g0 _) (fun w => g1 _)
      (fun w h => hi ⟨j, w⟩ (by rw [mp, mq]; linarith)) (fun w h => lo ⟨j, w⟩ (by rw [mp, mq]; linarith))
      (by
        have h2 : 0 < π.1 j * (P * ∑ w, g ⟨j, w⟩ * mass (p.2 j) (π.2 j) w - Q * ∑ w, g ⟨j, w⟩ * mass (q.2 j) (π.2 j) w) :=
          mul_pos πj (by rw [eq j πj]; exact pos)
        rw [← e1] at h2
        exact h2.trans_le (le_of_eq (Finset.sum_congr rfl fun w _ => by rw [mp, mq]; ring))) w mj

theorem tl_stat_opt : ∀ (T : Tree) (P Q : ℝ) (p q π : Tab T) (g : Path T → ℝ), 0 < P → 0 ≤ Q → Rows false T p →
    Rows false T q → Rows true T π → tl_Stat T P Q p q π g → (∀ w, 0 < mass p π w → g w = 1) → (∀ w, mass p π w = 0 → g w = 0) →
    ∀ ρ, Rows true T ρ → Q * ∑ w, g w * mass q ρ w ≤ Q * ∑ w, g w * mass q π w
  | .leaf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => le_rfl
  | .node false k f, P, Q, p, q, π, g, hP, hQ, hp, hq, hπ, st, g1, g0, ρ, hρ => by
    have rp : p.1 ∈ Simplex _ := by simpa using hp.1
    have rq : q.1 ∈ Simplex _ := by simpa using hq.1
    have mp : ∀ i w, mass p π (⟨i, w⟩ : Path (.node false k f)) = p.1 i * mass (p.2 i) (π.2 i) w := fun i w => by
      rw [mass_node]; simp
    have mq : ∀ (ρ : Tab (.node false k f)) i w, mass q ρ (⟨i, w⟩ : Path (.node false k f)) = q.1 i * mass (q.2 i) (ρ.2 i) w := fun ρ i w => by
      rw [mass_node]; simp
    have e1 : ∀ (ρ : Tab (.node false k f)) i, Q * ∑ w, g ⟨i, w⟩ * mass q ρ ⟨i, w⟩
        = Q * q.1 i * ∑ w, g ⟨i, w⟩ * mass (q.2 i) (ρ.2 i) w := fun ρ i => by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [mq]; ring
    rw [sum_path, sum_path, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (rp.1 i).eq_or_lt with h0 | h0
    · have z : ∀ w, g ⟨i, w⟩ = 0 := fun w => g0 _ (by rw [mp, ← h0, zero_mul])
      simp [z]
    · rw [e1, e1]
      have sc := tl_stat_child st i
      simp only [Bool.false_eq_true, ite_false] at sc
      exact tl_stat_opt (f i) (P * p.1 i) (Q * q.1 i) (p.2 i) (q.2 i) (π.2 i) (fun w => g ⟨i, w⟩) (mul_pos hP h0)
        (mul_nonneg hQ (rq.1 i)) (hp.2 i) (hq.2 i) (hπ.2 i) sc (fun w h => g1 _ (by rw [mp]; exact mul_pos h0 h))
        (fun w h => g0 _ (by rw [mp, h, mul_zero])) (ρ.2 i) (hρ.2 i)
  | .node true k f, P, Q, p, q, π, g, hP, hQ, hp, hq, hπ, st, g1, g0, ρ, hρ => by
    have rπ : π.1 ∈ Simplex _ := by simpa using hπ.1
    have rρ : ρ.1 ∈ Simplex _ := by simpa using hρ.1
    have mp : ∀ i w, mass p π (⟨i, w⟩ : Path (.node true k f)) = π.1 i * mass (p.2 i) (π.2 i) w := fun i w => by
      rw [mass_node]; simp
    have np : ∀ i w, 0 ≤ mass (p.2 i) (π.2 i) w := fun i w => mass_nonneg (hp.2 i) (hπ.2 i) w
    have gn : ∀ w, 0 ≤ g w := fun w => by
      rcases (mass_nonneg (p := p) hp hπ w).eq_or_lt with h | h
      · rw [g0 w h.symm]
      · rw [g1 w h]; exact zero_le_one
    let S : Tab (.node true k f) → Fin (k+1) → ℝ := fun ρ i => ∑ w, g ⟨i, w⟩ * mass (q.2 i) (ρ.2 i) w
    have e1 : ∀ (ρ : Tab (.node true k f)), Q * ∑ w, g w * mass q ρ w = ∑ i, ρ.1 i * (Q * S ρ i) := fun ρ => by
      rw [sum_path, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [S]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mass_node]; simp only [ite_true]; ring
    have A1 : ∀ i, 0 < π.1 i → ∑ w, g ⟨i, w⟩ * mass (p.2 i) (π.2 i) w = 1 := fun i hi =>
      tl_mean_eq_one (np i) (mass_sum _ _ _ (hp.2 i) (hπ.2 i)) fun w h => g1 _ (by rw [mp]; exact mul_pos hi h)
    have eq := tl_stat_act st rπ
    set m := ∑ j, π.1 j * (P * ∑ w, g ⟨j, w⟩ * mass (p.2 j) (π.2 j) w - Q * ∑ w, g ⟨j, w⟩ * mass (q.2 j) (π.2 j) w) with hm
    have const : ∀ i, 0 < π.1 i → Q * S π i = P - m := fun i hi => by
      have := eq i hi
      rw [A1 i hi] at this
      simp only [S]; linarith
    have tot : ∑ i, π.1 i * (Q * S π i) = P - m := by
      calc _ = ∑ i, π.1 i * (P - m) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases (rπ.1 i).eq_or_lt with h | h
            · rw [← h, zero_mul, zero_mul]
            · rw [const i h]
        _ = _ := by rw [← Finset.sum_mul, rπ.2, one_mul]
    have S0 : ∀ i, 0 ≤ S π i := fun i => Finset.sum_nonneg fun w _ => mul_nonneg (gn _) (mass_nonneg (hq.2 i) (hπ.2 i) w)
    have m0 : 0 ≤ P - m := by
      rw [← tot]; exact Finset.sum_nonneg fun i _ => mul_nonneg (rπ.1 i) (mul_nonneg hQ (S0 i))
    rw [e1, e1, tot]
    calc _ ≤ ∑ i, ρ.1 i * (P - m) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (rρ.1 i)
          rcases (rπ.1 i).eq_or_lt with h0 | h0
          · have z : ∀ w, g ⟨i, w⟩ = 0 := fun w => g0 _ (by rw [mp, ← h0, zero_mul])
            have : S ρ i = 0 := by simp [S, z]
            rw [this, mul_zero]; exact m0
          · have sc := tl_stat_child st i
            simp only [ite_true] at sc
            have := tl_stat_opt (f i) (P * π.1 i) (Q * π.1 i) (p.2 i) (q.2 i) (π.2 i) (fun w => g ⟨i, w⟩) (mul_pos hP h0)
              (mul_nonneg hQ (rπ.1 i)) (hp.2 i) (hq.2 i) (hπ.2 i) sc (fun w h => g1 _ (by rw [mp]; exact mul_pos h0 h))
              (fun w h => g0 _ (by rw [mp, h, mul_zero])) (ρ.2 i) (hρ.2 i)
            rw [← const i h0]
            refine le_of_mul_le_mul_left ?_ h0
            simp only [S]; linarith
      _ = _ := by rw [← Finset.sum_mul, rρ.2, one_mul]

end Full
