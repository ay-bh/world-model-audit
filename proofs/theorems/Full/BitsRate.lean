import Full.Pilot

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem rate_n {n k : ℕ} : 1 / Real.sqrt n ≤ rate n k := by unfold rate; linarith [show (0:ℝ) ≤ 1 / k by positivity]
theorem rate_k {n k : ℕ} : 1 / (k:ℝ) ≤ rate n k := by unfold rate; linarith [show (0:ℝ) ≤ 1 / Real.sqrt n by positivity]
theorem rate_nonneg (n k : ℕ) : 0 ≤ rate n k := by unfold rate; positivity

theorem nb_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < nb n k := by unfold nb; omega

theorem nb_rate {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 1 / (nb n k : ℝ) ≤ 2 * rate n k := by
  have h1 : k ≤ 2 * nb n k := by unfold nb; omega
  have h2 : (k:ℝ) ≤ 2 * nb n k := by exact_mod_cast h1
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have m0 : (0:ℝ) < nb n k := by exact_mod_cast nb_pos hk hkn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rate_k (n := n) (k := k)) (by norm_num))
  rw [mul_one_div, div_le_div_iff₀ m0 k0]; linarith

theorem sqrt_rate {n N : ℕ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ c * N) :
    Real.sqrt (1 / (a * N)) ≤ Real.sqrt (c / a) * (1 / Real.sqrt n) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have N0 : (0:ℝ) < N := by
    by_contra h
    push Not at h
    nlinarith
  rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, ← Real.sqrt_mul (by positivity), Real.sqrt_one]
  refine Real.sqrt_le_sqrt ?_
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

section
variable {μ : Measure 𝒳} [IsProbabilityMeasure μ] {p : Dyn 𝒳 T} {π : Pol 𝒳 T} {p₀ π₀ : Tab T}

theorem design_mean (hp : ∀ x, p.tab x = p₀) (hπ : ∀ x, π.tab x = π₀) (g : Path T → ℝ) :
    ∫ y, g y.2 ∂(law μ p π) = ∑ w, mass p₀ π₀ w * g w := by
  have b : ∀ y : 𝒳 × Path T, |g y.2| ≤ ∑ w, |g w| := fun y =>
    Finset.single_le_sum (f := fun w => |g w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y.2)
  have mg : Measurable fun y : 𝒳 × Path T => g y.2 := (measurable_of_countable g).comp measurable_snd
  rw [int_law μ p π mg b]
  simp_rw [hp, hπ]
  simp

theorem design_rows (hp : ∀ x, p.tab x = p₀) (hπ : ∀ x, π.tab x = π₀) (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    Rows false T p₀ ∧ Rows true T π₀ := by
  obtain ⟨x⟩ : Nonempty 𝒳 := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : μ Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at this
    exact zero_ne_one this
  exact ⟨hp x ▸ p.rows x, hπ x ▸ π.rows x⟩

variable {W : Target 𝒳 T} {θ : Par T} (h : ValidFor W θ) {B g₀ : ℝ}
include h

theorem mS_lower (hp : ∀ x, p.tab x = p₀) (hπ : ∀ x, π.tab x = π₀) (g0 : 0 < g₀) (hB : θ.2.2 ≤ B) (hG : ∀ w, g₀ ≤ θ.1.2 w)
    {m : ℕ} (hm : 0 < m) : ∑ w, mass p₀ π₀ w * θ.1.1 w - B / g₀ * (1 / m) ≤ mS m θ (law μ p π) := by
  obtain ⟨r1, r2⟩ := design_rows hp hπ μ
  have m0 : (0:ℝ) < m := Nat.cast_pos.2 hm
  have B0 : 0 < B := h.b0.trans_le hB
  have e : mS m θ (law μ p π) = ∑ w, mass p₀ π₀ w * (θ.1.1 w * (θ.1.2 w / up m (θ.1.2 w))) :=
    design_mean hp hπ fun w => θ.1.1 w * (θ.1.2 w / up m (θ.1.2 w))
  rw [e, sub_le_iff_le_add]
  have e1 : B / g₀ * (1 / m) = ∑ w, mass p₀ π₀ w * (B / g₀ * (1 / m)) := by rw [← Finset.sum_mul, mass_sum T p₀ π₀ r1 r2, one_mul]
  rw [e1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg r1 r2 w)
  have h1 := ratio_near hm (h.G0 w)
  have h2 : θ.1.1 w * (1 / (m * θ.1.2 w)) ≤ B * (1 / (m * g₀)) := by
    have := h.G0 w
    refine mul_le_mul ((h.Fb w).trans hB) ?_ (by positivity) B0.le
    refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (hG w) m0.le)
  have h3 := mul_le_mul_of_nonneg_left h1 (h.F0 w)
  have h4 : B * (1 / (m * g₀)) = B / g₀ * (1 / m) := by field_simp
  rw [mul_sub, mul_one] at h3
  linarith

theorem mZ_upper (hp : ∀ x, p.tab x = p₀) (hπ : ∀ x, π.tab x = π₀) (g0 : 0 < g₀) (hB : θ.2.2 ≤ B)
    (hD : ∀ w, g₀ ≤ fac true T π₀ w) {e : ℝ} (hG : ∀ w, |θ.1.2 w - fac true T π₀ w| ≤ e)
    {m : ℕ} (hm : 0 < m) : mZ m θ π (law μ p π) / m ≤ B / g₀ * (e + 1 / m) := by
  obtain ⟨r1, r2⟩ := design_rows hp hπ μ
  have m0 : (0:ℝ) < m := Nat.cast_pos.2 hm
  have B0 : 0 < B := h.b0.trans_le hB
  have e0 : 0 ≤ e := (abs_nonneg _).trans (hG (instNonemptyPath T).some)
  have e1 : ∀ j : Fin m, ∫ y, tZ m θ π j y ∂(law μ p π) = ∑ w, mass p₀ π₀ w * (θ.1.1 w *
      (m * chg m (θ.1.2 w) j (decide (((j:ℕ):ℝ) / m < fac true T π₀ w)))) := fun j => by
    rw [← design_mean (μ := μ) hp hπ fun w => θ.1.1 w * (m * chg m (θ.1.2 w) j (decide (((j:ℕ):ℝ) / m < fac true T π₀ w)))]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change sZ m θ j (decide (((j:ℕ):ℝ) / m < fac true T (π.tab y.1) y.2)) y = _
    rw [hπ]; rfl
  have e2 : mZ m θ π (law μ p π) / m = ∑ w, mass p₀ π₀ w * (θ.1.1 w *
      ∑ i ∈ Finset.range m, chg m (θ.1.2 w) i (decide ((i:ℝ) / m < fac true T π₀ w))) := by
    unfold mZ
    simp_rw [e1]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => chg m (θ.1.2 w) i (decide ((i:ℝ) / m < fac true T π₀ w))) m,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e2]
  have e3 : B / g₀ * (e + 1 / m) = ∑ w, mass p₀ π₀ w * (B / g₀ * (e + 1 / m)) := by
    rw [← Finset.sum_mul, mass_sum T p₀ π₀ r1 r2, one_mul]
  rw [e3]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (mass_nonneg r1 r2 w)
  have d0 : 0 < fac true T π₀ w := g0.trans_le (hD w)
  have c1 := chg_small hm (h.G0 w) d0 (fac_le_one true T _ r2 w)
  have c2 : (|θ.1.2 w - fac true T π₀ w| + 1 / m) / fac true T π₀ w ≤ (e + 1 / m) / g₀ :=
    div_le_div₀ (by positivity) (by linarith [hG w]) g0 (hD w)
  have c3 : 0 ≤ ∑ i ∈ Finset.range m, chg m (θ.1.2 w) i (decide ((i:ℝ) / m < fac true T π₀ w)) :=
    Finset.sum_nonneg fun i _ => chg_nonneg m (h.G0 w) i _
  calc _ ≤ B * ((e + 1 / m) / g₀) := mul_le_mul ((h.Fb w).trans hB) (c1.trans c2) c3 B0.le
    _ = _ := by ring

end

structure Near (th : (Path T → ℝ) → Par T) (z D : Path T → ℝ) (v C₀ δ₀ B g₀ : ℝ) : Prop where
  C0 : 0 ≤ C₀
  d0 : 0 < δ₀
  g0 : 0 < g₀
  near : ∀ m, ‖m - z‖ ≤ δ₀ → (th m).2.2 ≤ B ∧ (∀ w, g₀ ≤ (th m).1.2 w) ∧ (∀ w, |(th m).1.2 w - D w| ≤ C₀ * ‖m - z‖) ∧
    v - C₀ * ‖m - z‖ ≤ ∑ w, z w * (th m).1.1 w - (th m).2.1

theorem rate_main {α : ℝ} (hα : 0 < α) {th : (Path T → ℝ) → Par T} (mth : Measurable th) {W : Target 𝒳 T}
    (val : ∀ m, ValidFor W (th m)) {μ : Measure 𝒳} [IsProbabilityMeasure μ] {p : Dyn 𝒳 T} {π : Pol 𝒳 T} {p₀ π₀ : Tab T}
    (hp : ∀ x, p.tab x = p₀) (hπ : ∀ x, π.tab x = π₀) {v C₀ δ₀ B g₀ : ℝ}
    (hN : Near th (mass p₀ π₀) (fac true T π₀) v C₀ δ₀ B g₀) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ E C : ℝ, 0 < E ∧ 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n → 2 ≤ n → E * (1 / Real.sqrt n) ≤ δ₀ →
      ENNReal.ofReal (1 - β) ≤ (bitRule α mth n k).pr μ p π {l | v - C * rate n k ≤ l} := by
  let M : ℝ := (Fintype.card (Path T) : ℕ)
  have M0 : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  have g0 := hN.g0
  have C00 := hN.C0
  have hD : ∀ w, g₀ ≤ fac true T π₀ w := fun w => by
    obtain ⟨_, h1, h2, _⟩ := hN.near (mass p₀ π₀) (by rw [sub_self, norm_zero]; exact hN.d0.le)
    have := h2 w
    rw [sub_self, norm_zero, mul_zero] at this
    have := abs_nonpos_iff.1 this
    linarith [h1 w]
  have B0 : 0 < B := by
    obtain ⟨h1, _⟩ := hN.near (mass p₀ π₀) (by rw [sub_self, norm_zero]; exact hN.d0.le)
    exact (val _).b0.trans_le h1
  let δ' : ℝ := β / (2 * M)
  have δ0 : 0 < δ' := by positivity
  let E : ℝ := Real.sqrt (3 / δ')
  have E0 : 0 < E := Real.sqrt_pos.2 (by positivity)
  let s1 : ℝ := Real.sqrt (2 / (α / 2))
  let s2 : ℝ := Real.sqrt (2 / (β / 2 / 2))
  have s10 : 0 ≤ s1 := Real.sqrt_nonneg _
  have s20 : 0 ≤ s2 := Real.sqrt_nonneg _
  let C : ℝ := C₀ * E + B / g₀ * 2 + B * s1 + B * s2 + 8 / β * (B / g₀ * (C₀ * E + 2)) + 16 * B / α
  have hC : 0 < C := by positivity
  refine ⟨E, C, E0, hC, fun n k hk hkn hn hE => ?_⟩
  have hm := nb_pos hk hkn
  have m0 : (0:ℝ) < nb n k := Nat.cast_pos.2 hm
  have n1 : 1 ≤ n := hk.trans hkn
  have hr := rate_n (n := n) (k := k)
  have r0 := rate_nonneg n k
  have hmr := nb_rate hk hkn
  have ne1 : Nonempty (Pi1 n) := ⟨⟨⟨0, by omega⟩, by change 0 < n / 2; omega⟩⟩
  have ne2 : Nonempty (Pi2 n) := ⟨mark n k ⟨0, hm⟩⟩
  have c1 : (Fintype.card (Pi1 n) : ℝ) = ((n / 2 : ℕ) : ℝ) := by rw [card_pi1]
  have c2 : (Fintype.card (Pi2 n) : ℝ) = ((n - n / 2 : ℕ) : ℝ) := by rw [card_pi2]
  have q1 : Real.sqrt (1 / (δ' * Fintype.card (Pi1 n))) ≤ E * (1 / Real.sqrt n) := by
    have h3 : (n:ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 3 * (n / 2) := by omega
      exact_mod_cast this
    rw [c1]; exact sqrt_rate (c := 3) δ0 (by norm_num) n1 h3
  have q2 : ∀ a : ℝ, 0 < a → Real.sqrt (1 / (a * Fintype.card (Pi2 n))) ≤ Real.sqrt (2 / a) * rate n k := fun a ha => by
    have h3 : (n:ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - n / 2) := by omega
      exact_mod_cast this
    rw [c2]
    refine (sqrt_rate (c := 2) ha (by norm_num) n1 h3).trans ?_
    exact mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)
  have hz : ∀ w, ∫ y, (if y.2 = w then (1:ℝ) else 0) ∂(law μ p π) = mass p₀ π₀ w := fun w => by
    rw [design_mean hp hπ fun w' => if w' = w then (1:ℝ) else 0]; simp
  refine bitRule_power α mth hm.ne' μ p π hβ hβ1 (G := {u | ‖freq u - mass p₀ π₀‖ ≤ E * (1 / Real.sqrt n)}) ?_ fun u hu => ?_
  · refine (measure_mono fun u hu => ?_).trans ((freq_close (ι := Pi1 n) (law μ p π) hz δ0).trans (le_of_eq ?_))
    · have hu' : ¬ ‖freq u - mass p₀ π₀‖ ≤ E * (1 / Real.sqrt n) := hu
      exact lt_of_le_of_lt q1 (not_le.1 hu')
    · congr 1
      have e1 : ((Fintype.card (Path T) : ℕ) : ℝ) = M := rfl
      rw [e1]; simp only [δ']; field_simp
  · have hu' : ‖freq u - mass p₀ π₀‖ ≤ E * (1 / Real.sqrt n) := hu
    set e := ‖freq u - mass p₀ π₀‖ with he
    have e0 : 0 ≤ e := norm_nonneg _
    have er : e ≤ E * rate n k := hu'.trans (mul_le_mul_of_nonneg_left hr E0.le)
    obtain ⟨nB, nG, nD, nv⟩ := hN.near (freq u) (hu'.trans hE)
    rw [← he] at nv
    have V := val (freq u)
    have key := core_power V hm (mark_inj n k) (α := α) (half_pos hβ) μ p π
    refine (measure_mono fun y hy => ?_).trans key
    have hy' : halfRep α th n k π u y < v - C * rate n k := hy
    have t1 := mS_lower (μ := μ) V hp hπ g0 nB nG hm
    have t2 := mZ_upper (μ := μ) V hp hπ g0 nB hD nD hm
    have b0 := V.b0
    have u1 : (th (freq u)).2.2 * Real.sqrt (1 / (α / 2 * Fintype.card (Pi2 n))) ≤ B * (s1 * rate n k) :=
      mul_le_mul nB (q2 _ (by positivity)) (Real.sqrt_nonneg _) B0.le
    have u2 : (th (freq u)).2.2 * Real.sqrt (1 / (β / 2 / 2 * Fintype.card (Pi2 n))) ≤ B * (s2 * rate n k) :=
      mul_le_mul nB (q2 _ (by positivity)) (Real.sqrt_nonneg _) B0.le
    have u3 : B / g₀ * (1 / (nb n k : ℝ)) ≤ B / g₀ * (2 * rate n k) := mul_le_mul_of_nonneg_left hmr (by positivity)
    have u4 : C₀ * e ≤ C₀ * E * rate n k := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left er C00
    have u5 : mZ (nb n k) (th (freq u)) π (law μ p π) / nb n k ≤ B / g₀ * ((C₀ * E + 2) * rate n k) := by
      refine t2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [add_mul]; exact add_le_add u4 hmr
    have u6 : (2 * (mZ (nb n k) (th (freq u)) π (law μ p π) / (β / 2 / 2)) + 4 * (th (freq u)).2.2 / (α / 2)) / nb n k
        ≤ 8 / β * (B / g₀ * ((C₀ * E + 2) * rate n k)) + 16 * B / α * rate n k := by
      have e1 : (2 * (mZ (nb n k) (th (freq u)) π (law μ p π) / (β / 2 / 2)) + 4 * (th (freq u)).2.2 / (α / 2)) / nb n k
          = 8 / β * (mZ (nb n k) (th (freq u)) π (law μ p π) / nb n k) + 8 * (th (freq u)).2.2 / α * (1 / nb n k) := by
        field_simp; ring
      rw [e1]
      refine add_le_add (mul_le_mul_of_nonneg_left u5 (by positivity)) ?_
      calc 8 * (th (freq u)).2.2 / α * (1 / nb n k) ≤ 8 * B / α * (2 * rate n k) :=
            mul_le_mul (by gcongr) hmr (by positivity) (by positivity)
        _ = _ := by ring
    have eC : C * rate n k = C₀ * E * rate n k + B / g₀ * (2 * rate n k) + B * (s1 * rate n k) + B * (s2 * rate n k)
        + 8 / β * (B / g₀ * ((C₀ * E + 2) * rate n k)) + 16 * B / α * rate n k := by simp only [C]; ring
    have fin : v - C * rate n k ≤ mS (nb n k) (th (freq u)) (law μ p π) - (th (freq u)).2.1
        - (th (freq u)).2.2 * Real.sqrt (1 / (α / 2 * Fintype.card (Pi2 n)))
        - (th (freq u)).2.2 * Real.sqrt (1 / (β / 2 / 2 * Fintype.card (Pi2 n)))
        - (2 * (mZ (nb n k) (th (freq u)) π (law μ p π) / (β / 2 / 2)) + 4 * (th (freq u)).2.2 / (α / 2)) / nb n k := by
      rw [eC]; linarith
    exact lt_of_lt_of_le hy' fin

theorem bitRule_nonneg (α : ℝ) {th : (Path T → ℝ) → Par T} (mth : Measurable th) (n k : ℕ)
    (q : (Fin n → 𝒳 × Path T) × (Fin (nb n k) → Bool)) : 0 ≤ (bitRule α mth n k).out q := by
  change 0 ≤ if nb n k = 0 then _ else _
  split_ifs
  · exact le_rfl
  · unfold rep; exact le_max_left _ _

theorem bits_rate {W : Target 𝒳 T} (W0 : ∀ μ p π, 0 ≤ W μ p π) {th : (Path T → ℝ) → Par T} (mth : Measurable th)
    (val : ∀ m, ValidFor W (th m)) {𝒬 : Class 𝒳 T}
    (near : ∀ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T), 𝒬 μ p π → ∃ p₀ π₀, (∀ x, p.tab x = p₀) ∧
      (∀ x, π.tab x = π₀) ∧ ∃ C₀ δ₀ B g₀, Near th (mass p₀ π₀) (fac true T π₀) (W μ p π) C₀ δ₀ B g₀) {α : ℝ} (hα : 0 < α) :
    UniformBits sched W α 𝒬 := by
  refine ⟨fun n k => bitRule α mth n k, fun n k μ _ p π => bitRule_honest α hα mth W0 val n k μ p π, fun μ _ p π hQ β hβ => ?_⟩
  obtain ⟨p₀, π₀, hp, hπ, C₀, δ₀, B, g₀, hN⟩ := near μ p π hQ
  obtain ⟨E, C, E0, C0, main⟩ := rate_main (β := min β 1) hα mth val (μ := μ) hp hπ hN (lt_min hβ one_pos) (min_le_right _ _)
  have d0 := hN.d0
  have v0 := W0 μ p π
  refine ⟨C + W μ p π * (E / δ₀ + 1), by positivity, fun n k hk hkn => ?_⟩
  have r0 := rate_nonneg n k
  have hr := rate_n (n := n) (k := k)
  have n0 : (0:ℝ) < n := by exact_mod_cast hk.trans hkn
  have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  by_cases hc : 2 ≤ n ∧ E * (1 / Real.sqrt n) ≤ δ₀
  · have h1 := main n k hk hkn hc.1 hc.2
    refine le_trans (ENNReal.ofReal_le_ofReal (by linarith [min_le_left β 1])) (h1.trans (measure_mono fun w hw => ?_))
    have hw' : W μ p π - C * rate n k ≤ (bitRule α mth n k).out (w, fun i => bit π ((sched n k).thr i) (w ((sched n k).run i))) := hw
    refine le_trans ?_ hw'
    have : 0 ≤ W μ p π * (E / δ₀ + 1) * rate n k := by positivity
    linarith
  · have big : W μ p π ≤ (C + W μ p π * (E / δ₀ + 1)) * rate n k := by
      have h1 : 1 ≤ (E / δ₀ + 1) * rate n k := by
        by_cases h2 : 2 ≤ n
        · have h3 : δ₀ < E * (1 / Real.sqrt n) := by
            by_contra h; exact hc ⟨h2, not_lt.1 h⟩
          have h4 : 1 ≤ E / δ₀ * (1 / Real.sqrt n) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ d0]; linarith
          have h5 : E / δ₀ * (1 / Real.sqrt n) ≤ E / δ₀ * rate n k := mul_le_mul_of_nonneg_left hr (by positivity)
          rw [add_mul, one_mul]; linarith
        · have h3 : n = 1 := by omega
          have h4 : 1 ≤ rate n k := by refine le_trans ?_ hr; rw [h3]; simp
          have h5 : 0 ≤ E / δ₀ * rate n k := by positivity
          rw [add_mul, one_mul]; linarith
      have h2 : 0 ≤ C * rate n k := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 v0
      rw [add_mul, mul_assoc]; linarith
    have : (Measure.pi fun _ : Fin n => law μ p π) {w | (bitRule α mth n k).out (w, fun i => bit π ((sched n k).thr i) (w ((sched n k).run i)))
        ∈ {l | W μ p π - (C + W μ p π * (E / δ₀ + 1)) * rate n k ≤ l}} = 1 := by
      have e : {w | (bitRule α mth n k).out (w, fun i => bit π ((sched n k).thr i) (w ((sched n k).run i)))
        ∈ {l | W μ p π - (C + W μ p π * (E / δ₀ + 1)) * rate n k ≤ l}} = Set.univ := Set.eq_univ_of_forall fun w => by
          change _ ≤ (bitRule α mth n k).out _
          exact le_trans (by linarith) (bitRule_nonneg α mth n k _)
      rw [e]; exact measure_univ
    change _ ≤ (Measure.pi fun _ : Fin n => law μ p π) _
    rw [this, ENNReal.ofReal_le_one]; linarith

end Full
