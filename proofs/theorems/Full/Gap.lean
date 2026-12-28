import Full.Order

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem sum_leaf (g : Path .leaf → ℝ) : ∑ w, g w = g () :=
  Fintype.sum_eq_single (α := Unit) (f := g) () fun v hv => absurd rfl hv

def Path.via {c : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (i : Fin (k+1)) (w : Path (f i)) :
    Path (.node c k f) := ⟨i, w⟩

theorem sum_via {c : Bool} {k : ℕ} {f : Fin (k+1) → Tree} {M : Type*} [AddCommMonoid M]
    (g : Path (.node c k f) → M) : ∑ w, g w = ∑ i, ∑ w : Path (f i), g (.via i w) := sum_path f g

theorem mass_via {c : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (p π : Tab (.node c k f))
    (i : Fin (k+1)) (w : Path (f i)) :
    mass p π (.via i w) = (if c then π.1 i else p.1 i) * mass (p.2 i) (π.2 i) w := mass_node f p π i w

theorem ftv_eq_min {Ω : Type*} [Fintype Ω] (z w : Ω → ℝ) : ftv z w = ∑ i, z i - ∑ i, min (z i) (w i) := by
  unfold ftv
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => max_sub_eq _ _

theorem gap_quarter {q p π ρ : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
    (hρ : Rows true T ρ) : ftv (mass p π) (mass q π) - ftv (mass p π) (mass q ρ) ≤ 1 / 4 := by
  rw [ftv_eq_min, ftv_eq_min]
  have h1 : (1:ℝ)/4 = ∑ w, mass p ρ w / 4 := by rw [← Finset.sum_div, mass_sum _ _ _ hp hρ]
  have : ∑ w, (min (mass p π w) (mass q ρ w) - min (mass p π w) (mass q π w)) ≤ 1/4 := by
    rw [h1]
    refine Finset.sum_le_sum fun w _ => ?_
    have P0 := fac_nonneg _ _ _ hp w
    have Q0 := fac_nonneg _ _ _ hq w
    have d0 := fac_nonneg _ _ _ hπ w
    have b0 := fac_nonneg _ _ _ hρ w
    have b1 := fac_le_one _ _ _ hρ w
    unfold mass
    set P := fac false T p w; set Q := fac false T q w; set d := fac true T π w; set b := fac true T ρ w
    rcases le_total P Q with h | h
    · rw [min_eq_left (mul_le_mul_of_nonneg_right h d0)]
      have := min_le_left (P * d) (Q * b)
      have := mul_nonneg P0 b0
      linarith
    · rw [min_eq_right (a := P * d) (mul_le_mul_of_nonneg_right h d0)]
      rcases P0.eq_or_lt with h0 | h0
      · have hQ : Q = 0 := le_antisymm (h0 ▸ h) Q0
        rw [← h0, hQ]; simp
      ·
        have key : P * min (P * d) (Q * b) ≤ Q * (P * d) + (P - Q) * (Q * b) := by
          have := mul_le_mul_of_nonneg_left (min_le_left (P * d) (Q * b)) Q0
          have := mul_le_mul_of_nonneg_left (min_le_right (P * d) (Q * b)) (sub_nonneg.2 h)
          nlinarith
        have k2 : (P - Q) * Q ≤ P * P / 4 := by nlinarith [sq_nonneg (P - 2 * Q)]
        have k3 : P * (min (P * d) (Q * b) - Q * d) ≤ P * (P * b / 4) := by
          have := mul_le_mul_of_nonneg_right k2 b0
          nlinarith
        exact le_of_mul_le_mul_left k3 h0
  rw [Finset.sum_sub_distrib] at this
  linarith

theorem vec_bound {m : ℕ} {p r : Fin (m+1) → ℝ} (hp : p ∈ Simplex (Fin (m+1))) (hr : r ∈ Simplex (Fin (m+1)))
    (hz : ∀ i, p i = 0 → r i = 0) :
    ∑ i, p i * (2 * r i - p i) + 4 * ∑ i, (1 - min 1 (r i / p i)) * r i ≤
      1 + (∑ i, (p i - 1/((m:ℝ)+1))^2) / 2 := by
  classical
  set σ := ∑ i, (p i - 1/((m:ℝ)+1))^2 with hσ
  have σ0 : 0 ≤ σ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let G : Finset (Fin (m+1)) := Finset.univ.filter fun i => p i ≤ r i
  have hG : G.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ i, r i < ∑ i, p i := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
      by_contra h2
      have : i ∈ G := by simp [G]; linarith
      rw [h] at this; simp at this
    rw [hp.2, hr.2] at this; exact lt_irrefl _ this
  obtain ⟨j, hj, jmax⟩ := G.exists_max_image p hG
  have sσ : ∀ i, i ≠ j → (p i - p j)^2 ≤ 2 * σ := by
    intro i hi
    have h1 : (p i - 1/((m:ℝ)+1))^2 + (p j - 1/((m:ℝ)+1))^2 ≤ σ := by
      rw [hσ, ← Finset.sum_pair hi (f := fun i => (p i - 1/((m:ℝ)+1))^2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    nlinarith [sq_nonneg ((p i - 1/((m:ℝ)+1)) + (p j - 1/((m:ℝ)+1)))]
  have zero : ∀ i, p i ≤ r i → (1 - min 1 (r i / p i)) * r i = 0 := by
    intro i hi
    rcases (hp.1 i).eq_or_lt with h0 | h0
    · rw [hz i h0.symm, mul_zero]
    · have : (1:ℝ) ≤ r i / p i := by rw [le_div_iff₀ h0]; linarith
      rw [min_eq_left this, sub_self, zero_mul]
  have term : ∀ i, (p i - p j) * (2 * r i - p i) + 4 * ((1 - min 1 (r i / p i)) * r i)
      ≤ if i = j then 0 else p i * (1 + σ / 2) := by
    intro i
    have pi0 := hp.1 i; have ri0 := hr.1 i; have pj0 := hp.1 j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, sub_self, zero_mul, zero_add, zero i (Finset.mem_filter.1 hj).2, mul_zero]
    · rw [ite_eq_right hij]
      by_cases hi : p i ≤ r i
      · have l1 : p i ≤ p j := jmax i (by simp [G, hi])
        have l2 : (p i - p j) * (2 * r i - p i) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        rw [zero i hi]
        have : 0 ≤ p i * (1 + σ / 2) := by positivity
        linarith
      · push Not at hi
        have h0 : 0 < p i := lt_of_le_of_lt ri0 hi
        have : r i / p i ≤ 1 := by rw [div_le_one h0]; exact hi.le
        rw [min_eq_right this]
        have e1 : (1 - r i / p i) * r i = (p i - r i) * r i / p i := by field_simp
        have h2 := sσ i hij
        rw [e1]
        have : p i * ((p i - p j) * (2 * r i - p i) + 4 * ((p i - r i) * r i / p i))
            ≤ p i * (p i * (1 + σ / 2)) := by
          have e2 : p i * (4 * ((p i - r i) * r i / p i)) = 4 * ((p i - r i) * r i) := by field_simp
          have h3 : p i * p i * (p i - p j)^2 ≤ p i * p i * (2 * σ) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          rw [mul_add, e2]
          nlinarith [sq_nonneg ((2 * r i - p i) - p i * (p i - p j) / 2)]
        exact le_of_mul_le_mul_left this h0
  have e1 : ∑ i, p i * (2 * r i - p i) + 4 * ∑ i, (1 - min 1 (r i / p i)) * r i
      = p j + ∑ i, ((p i - p j) * (2 * r i - p i) + 4 * ((1 - min 1 (r i / p i)) * r i)) := by
    have e2 : ∑ i, (2 * r i - p i) = 1 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, hr.2]; norm_num
    have e3 : p j = ∑ i, p j * (2 * r i - p i) := by rw [← Finset.mul_sum, e2, mul_one]
    have e5 : ∑ i, ((p i - p j) * (2 * r i - p i) + 4 * ((1 - min 1 (r i / p i)) * r i))
        = ∑ i, p i * (2 * r i - p i) + ∑ i, 4 * ((1 - min 1 (r i / p i)) * r i)
          - ∑ i, p j * (2 * r i - p i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e5, ← e3, Finset.mul_sum]; ring
  have e4 : ∑ i, (if i = j then 0 else p i * (1 + σ / 2)) = (1 - p j) * (1 + σ / 2) := by
    have : ∀ i, (if i = j then 0 else p i * (1 + σ / 2))
        = p i * (1 + σ / 2) - (if i = j then p j * (1 + σ / 2) else 0) := fun i => by
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2]; simp; ring
  rw [e1]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [e4] at this
  have := mul_nonneg (hp.1 j) σ0
  nlinarith

theorem gap_report {m : ℕ} {a : Fin (m+1) → ℕ} {b : (i : Fin (m+1)) → Fin (a i + 1) → ℕ}
    {q p π : Tab (reportTree m a b)} (hq : Rows false _ q) (hp : Rows false _ p) (hπ : Rows true _ π)
    {θ : Path (reportTree m a b) → Strat (reportTree m a b) → ℝ} (hθ : θ ∈ Alloc _) :
    ftv (mass p π) (mass q π) - allocCost (mass p π) (fac false _ q) θ ≤ m / (4 * (m + 1)) := by
  classical
  set z := mass p π with hz
  set aq := fac false _ q with haq
  have z0 : ∀ w, 0 ≤ z w := mass_nonneg hp hπ
  have a0 : ∀ w, 0 ≤ aq w := fac_nonneg _ _ _ hq
  let P : Fin (m+1) → ℝ := p.1
  have hP : P ∈ Simplex (Fin (m+1)) := by simpa using hp.1
  let B : Strat (reportTree m a b) → ℝ := bal z θ
  let R' : Strat (reportTree m a b) → Fin (m+1) → ℝ := fun t i =>
    ∑ v : Path (.node true (a i) fun j => .node false (b i j) fun _ => .leaf), z (.via i v) * θ (.via i v) t
  have zt0 : ∀ w t, 0 ≤ z w * θ w t := fun w t => mul_nonneg (z0 w) ((hθ w).1 t)
  have R0 : ∀ t i, 0 ≤ R' t i := fun t i => Finset.sum_nonneg fun v _ => zt0 _ t
  have BR : ∀ t, B t = ∑ i, R' t i := fun t => sum_via _
  have B0 : ∀ t, 0 ≤ B t := fun t => by rw [BR]; exact Finset.sum_nonneg fun i _ => R0 t i
  have zt1 : ∀ t i v, z (.via i v) * θ (.via i v) t ≤ R' t i := fun t i v =>
    Finset.single_le_sum (f := fun v => z (.via i v) * θ (.via i v) t) (fun v _ => zt0 (.via i v) t) (Finset.mem_univ v)
  have RB : ∀ t i, R' t i ≤ B t := fun t i => by
    rw [BR]; exact Finset.single_le_sum (fun i _ => R0 t i) (Finset.mem_univ i)
  have PR : ∀ i, P i = ∑ t, R' t i := by
    intro i
    simp only [R']
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hθ _).2.1, mul_one]
    have : ∀ v, z (.via i v) = P i * mass (p.2 i) (π.2 i) v := fun v => by
      rw [hz, mass_via]; rfl
    simp_rw [this]
    rw [← Finset.mul_sum, mass_sum _ _ _ (hp.2 i) (hπ.2 i), mul_one]
  have Pz : ∀ i, P i = 0 → ∀ t, R' t i = 0 := fun i h t => by
    have h2 := PR i; rw [h] at h2
    exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ => R0 t i).1 h2.symm t (Finset.mem_univ t)
  have B1 : ∑ t, B t = 1 := by
    simp_rw [BR]; rw [Finset.sum_comm]; simp_rw [← PR]; exact hP.2

  have indf : ∀ (t : Strat (reportTree m a b)) i j v, ind _ t (.via i (.via j v) : Path (reportTree m a b))
      = if j = (t i).1 then 1 else 0 := by
    intro t i j v
    obtain ⟨y, u⟩ := v
    change (1:ℝ) * ((Pi.single (t i).1 1 : Fin (a i + 1) → ℝ) j * (1 * 1)) = _
    rw [Pi.single_apply]; simp
  have pif : ∀ i j v, fac true _ π (.via i (.via j v) : Path (reportTree m a b)) = (π.2 i).1 j := by
    intro i j v
    obtain ⟨y, u⟩ := v
    change (1:ℝ) * ((π.2 i).1 j * (1 * 1)) = _
    ring
  have A : ∀ i j v, P i * fac true _ π (.via i (.via j v) : Path (reportTree m a b))
      = ∑ t, ind _ t (.via i (.via j v) : Path (reportTree m a b)) * R' t i := by
    intro i j v
    have h1 : ∀ t, ind _ t (.via i (.via j v) : Path (reportTree m a b)) * R' t i
        = ∑ u : Path (.node false (b i j) fun _ => .leaf), z (.via i (.via j u)) * θ (.via i (.via j u)) t := by
      intro t
      simp only [R']
      rw [sum_via, Finset.mul_sum]
      rw [Finset.sum_eq_single j]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : j = (t i).1
        · rw [indf, ite_eq_left h, one_mul]
        · have : θ (.via i (.via j u)) t = 0 := (hθ _).2.2 t (by
            have := indf t i j u; rw [ite_eq_right h] at this; exact this)
          rw [this]; ring
      · intro j' _ hj'
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases h : j = (t i).1
        · have : θ (.via i (.via j' u)) t = 0 := (hθ _).2.2 t (by
            have := indf t i j' u; rw [ite_eq_right (by rw [← h]; exact hj')] at this; exact this)
          rw [this]; ring
        · rw [indf, ite_eq_right h, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hθ _).2.1, mul_one]
    have : ∀ u, z (.via i (.via j u)) = P i * (π.2 i).1 j * mass ((p.2 i).2 j) ((π.2 i).2 j) u := fun u => by
      rw [hz, mass_via, mass_via]
      simp only [Bool.false_eq_true, ite_false, ite_true]; ring
    simp_rw [this]
    rw [← Finset.mul_sum, mass_sum _ _ _ ((hp.2 i).2 j) ((hπ.2 i).2 j), mul_one, pif]
  let c : Strat (reportTree m a b) → Fin (m+1) → ℝ := fun t i => min 1 (R' t i / B t / P i)
  have c0 : ∀ t i, 0 ≤ c t i := fun t i =>
    le_min zero_le_one (div_nonneg (div_nonneg (R0 t i) (B0 t)) (hP.1 i))
  let M : Strat (reportTree m a b) → Path (reportTree m a b) → ℝ := fun t w =>
    min (z w * θ w t) (B t * (aq w * ind _ t w))
  have M0 : ∀ t w, 0 ≤ M t w := fun t w =>
    le_min (zt0 w t) (mul_nonneg (B0 t) (mul_nonneg (a0 w) (ind_nonneg t w)))
  have ovl : ∀ i j v, ∑ t, c t i * M t (.via i (.via j v)) ≤
      min (z (.via i (.via j v))) (mass q π (.via i (.via j v) : Path (reportTree m a b))) := by
    intro i j v
    set w : Path (reportTree m a b) := (.via i (.via j v)) with hw
    have zs : z w = ∑ t, z w * θ w t := by rw [← Finset.mul_sum, (hθ w).2.1, mul_one]
    refine le_min ?_ ?_
    · conv_rhs => rw [zs]
      refine Finset.sum_le_sum fun t _ => ?_
      exact (mul_le_of_le_one_left (M0 t w) (min_le_left _ _)).trans (min_le_left _ _)
    · rcases (hP.1 i).eq_or_lt with h | h
      · have : ∀ t, c t i * M t w = 0 := fun t => by
          have h1 : z w * θ w t = 0 := le_antisymm ((zt1 t i (.via j v)).trans (Pz i h.symm t).le) (zt0 w t)
          have : M t w = 0 := le_antisymm ((min_le_left _ _).trans h1.le) (M0 t w)
          rw [this, mul_zero]
        simp_rw [this]; simp only [Finset.sum_const_zero]; exact mass_nonneg hq hπ w
      · have e1 : mass q π w = ∑ t, aq w * ind _ t w * (R' t i / P i) := by
          have := A i j v
          unfold mass
          have h2 : fac true _ π w = (∑ t, ind _ t w * R' t i) / P i := by
            rw [← this]; change _ = P i * fac true _ π w / P i; field_simp
          rw [h2, Finset.sum_div, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [e1]
        refine Finset.sum_le_sum fun t _ => ?_
        have n0 := mul_nonneg (a0 w) (ind_nonneg t w)
        rcases (B0 t).eq_or_lt with hb | hb
        · have : M t w = 0 := le_antisymm ((min_le_right _ _).trans (by rw [← hb]; simp)) (M0 t w)
          rw [this, mul_zero]
          exact mul_nonneg n0 (div_nonneg (R0 t i) (hP.1 i))
        · calc c t i * M t w ≤ (R' t i / B t / P i) * (B t * (aq w * ind _ t w)) :=
                mul_le_mul (min_le_right _ _) (min_le_right _ _) (M0 t w)
                  (div_nonneg (div_nonneg (R0 t i) (B0 t)) (hP.1 i))
            _ = _ := by field_simp

  have cost : allocCost z aq θ = 1 - ∑ t, ∑ w, M t w := by
    unfold allocCost
    rw [← B1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    change _ = bal z θ t - _
    conv_rhs => rw [show bal z θ t = ∑ w, z w * θ w t from rfl]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => max_sub_eq _ _
  have vv : ftv z (mass q π) = 1 - ∑ w, min (z w) (mass q π w) := by
    rw [ftv_eq_min, mass_sum _ _ _ hp hπ]
  have ov : ∑ i, ∑ v, ∑ t, c t i * M t (.via i v) ≤ ∑ w, min (z w) (mass q π w) := by
    rw [sum_via]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ⟨j, v⟩ _ => ovl i j v
  have re : ∑ t, ∑ w, M t w = ∑ i, ∑ v, ∑ t, M t (.via i v) := by
    rw [Finset.sum_comm, sum_via]
  have loss : ∑ i, ∑ v, ∑ t, M t (.via i v : Path (reportTree m a b)) - ∑ i, ∑ v, ∑ t, c t i * M t (.via i v)
      ≤ ∑ t, ∑ i, (1 - c t i) * R' t i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_comm (s := (Finset.univ : Finset (Strat _)))]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    calc _ = ∑ t, ∑ v, (1 - c t i) * M t (.via i v) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun t _ => ?_
          simp only [R']; rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (min_le_left _ _)
            (sub_nonneg.2 (min_le_left _ _))
  set σ := ∑ i, (P i - 1/((m:ℝ)+1))^2 with hσ
  have each : ∀ t, ∑ i, (1 - c t i) * R' t i ≤
      (B t * (1 + σ / 2 + ∑ i, P i ^ 2) - 2 * ∑ i, P i * R' t i) / 4 := by
    intro t
    rcases (B0 t).eq_or_lt with hb | hb
    · have : ∀ i, R' t i = 0 := fun i => le_antisymm ((RB t i).trans hb.symm.le) (R0 t i)
      simp [this, ← hb]
    · have hr : (fun i => R' t i / B t) ∈ Simplex (Fin (m+1)) :=
        ⟨fun i => div_nonneg (R0 t i) hb.le, by rw [← Finset.sum_div, ← BR, div_self hb.ne']⟩
      have := vec_bound hP hr fun i h => by simp only [Pz i h t, zero_div]
      have e1 : ∑ i, (1 - c t i) * R' t i = B t * ∑ i, (1 - min 1 (R' t i / B t / P i)) * (R' t i / B t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [c]; field_simp
      have e2 : ∑ i, P i * (2 * (R' t i / B t) - P i) = 2 * (∑ i, P i * R' t i) / B t - ∑ i, P i ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e2] at this
      rw [e1]
      set X := ∑ i, (1 - min 1 (R' t i / B t / P i)) * (R' t i / B t)
      set Y := ∑ i, P i * R' t i
      have h3 : B t * (2 * Y / B t) = 2 * Y := by field_simp
      have := mul_le_mul_of_nonneg_left this hb.le
      nlinarith
  have tot : ∑ t, ∑ i, (1 - c t i) * R' t i ≤ (1 + σ / 2 - ∑ i, P i ^ 2) / 4 := by
    refine (Finset.sum_le_sum fun t _ => each t).trans (le_of_eq ?_)
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, B1, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← PR]
    have : ∑ i, P i * P i = ∑ i, P i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have sq : ∑ i, P i ^ 2 = σ + 1/((m:ℝ)+1) := by
    have : ∀ i, (P i - 1/((m:ℝ)+1))^2 = P i ^ 2 - 2/((m:ℝ)+1) * P i + (1/((m:ℝ)+1))^2 := fun i => by ring
    rw [hσ]; simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; ring
  have σ0 : 0 ≤ σ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have fin : (m:ℝ) / (4 * (m+1)) = (1 - 1/((m:ℝ)+1)) / 4 := by field_simp; ring
  rw [vv, cost, fin, re]
  rw [sq] at tot
  linarith

theorem gap_report_env {m : ℕ} {a : Fin (m+1) → ℕ} {b : (i : Fin (m+1)) → Fin (a i + 1) → ℕ}
    {q p π : Tab (reportTree m a b)} (hq : Rows false _ q) (hp : Rows false _ p) (hπ : Rows true _ π) :
    ftv (mass p π) (mass q π) - envelope q (mass p π) ≤ m / (4 * (m + 1)) := by
  rw [sub_le_comm]
  refine le_csInf ⟨_, splits_self q hp hπ⟩ fun c hc => ?_
  obtain ⟨θ, hθ, h⟩ := split_alloc hc
  have := gap_report hq hp hπ hθ
  linarith

end Full
