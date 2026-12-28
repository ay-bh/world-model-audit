import Full.Appendix.Defs
import Full.Order
import Full.Soft

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

theorem tl_realize : ∀ (T : Tree) (u : Path T → ℝ), (∀ w, 0 ≤ u w) →
    ∃ p π, Rows false T p ∧ Rows true T π ∧ ∀ w, u w = (∑ v, u v) * mass p π w
  | .leaf, u, _ => ⟨(), (), trivial, trivial, fun w => by
      have e : ∑ v : Path .leaf, u v = u w := Fintype.sum_eq_single (α := Unit) (f := u) w fun v hv => absurd rfl hv
      rw [e]; change u w = u w * (1 * 1); ring⟩
  | .node c k f, u, hu => by
    choose p π hp hπ e using fun i => tl_realize (f i) (fun w => u ⟨i, w⟩) fun w => hu _
    set S := ∑ v, u v with hS
    let s : Fin (k+1) → ℝ := fun i => ∑ w, u ⟨i, w⟩
    have s0 : ∀ i, 0 ≤ s i := fun i => Finset.sum_nonneg fun w _ => hu _
    have hs : ∑ i, s i = S := (sum_path f u).symm
    let r : Fin (k+1) → ℝ := if S = 0 then Pi.single 0 1 else fun i => s i / S
    have hr : r ∈ Simplex _ := by
      by_cases h : S = 0
      · simp only [r, ite_eq_left h]; exact single_simplex 0
      · simp only [r, ite_eq_right h]
        refine ⟨fun i => div_nonneg (s0 i) (by rw [← hs]; exact Finset.sum_nonneg fun i _ => s0 i), ?_⟩
        rw [← Finset.sum_div, hs, div_self h]
    have rs : ∀ i, S * r i = s i := by
      intro i
      by_cases h : S = 0
      · rw [h, zero_mul]
        exact ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => s0 i).1 (hs.trans h) i (Finset.mem_univ i)).symm
      · simp only [r, ite_eq_right h]; field_simp
    have fin : ∀ i w, u ⟨i, w⟩ = S * (r i * mass (p i) (π i) w) := fun i w => by
      rw [← mul_assoc, rs]; exact e i w
    cases c
    · refine ⟨(r, p), ((0 : Fin (k+1) → ℝ), π), ⟨by simpa using hr, hp⟩, ⟨by simp, hπ⟩, ?_⟩
      rintro ⟨i, w⟩
      have h := mass_node (c := false) f (show Tab (.node false k f) from (r, p)) (show Tab (.node false k f) from ((0 : Fin (k+1) → ℝ), π)) i w
      simp only [Bool.false_eq_true, ite_false] at h
      exact (fin i w).trans (congrArg (S * ·) h.symm)
    · refine ⟨((0 : Fin (k+1) → ℝ), p), (r, π), ⟨by simp, hp⟩, ⟨by simpa using hr, hπ⟩, ?_⟩
      rintro ⟨i, w⟩
      have h := mass_node (c := true) f (show Tab (.node true k f) from ((0 : Fin (k+1) → ℝ), p)) (show Tab (.node true k f) from (r, π)) i w
      simp only [ite_true] at h
      exact (fin i w).trans (congrArg (S * ·) h.symm)

def tl_Types (q : Tab T) (z : Path T → ℝ) (v : ℝ) (U : Prop) : Prop :=
  ∃ (D : ℕ) (s : Fin D → ℝ) (p π : Fin D → Tab T), 1 ≤ D ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, Rows false T (p i)) ∧ (∀ i, Rows true T (π i)) ∧
    (∀ w, ∑ i, s i * mass (p i) (π i) w = D * z w) ∧
    ∑ i, ftv (fun w => s i * mass (p i) (π i) w) (mass q (π i)) < D * v ∧ (U → ∀ i, s i = 1)

theorem tl_equalize {q : Tab T} (hq : Rows false T q) {z : Path T → ℝ} {v : ℝ} {J : Type} [Fintype J] {l s : J → ℝ} (hl : l ∈ Simplex J)
    (s0 : ∀ j, 0 ≤ s j) {p π : J → Tab T} (hp : ∀ j, Rows false T (p j)) (hπ : ∀ j, Rows true T (π j))
    (hz : ∀ w, ∑ j, l j * (s j * mass (p j) (π j) w) = z w)
    (hc : ∑ j, l j * ftv (fun w => s j * mass (p j) (π j) w) (mass q (π j)) < v) : tl_Types q z v (∀ j, s j = 1) := by
  classical
  set cost := ∑ j, l j * ftv (fun w => s j * mass (p j) (π j) w) (mass q (π j)) with hcost
  obtain ⟨D, hD⟩ := exists_nat_gt ((∑ j, s j) / (v - cost))
  have g0 : 0 < v - cost := by linarith
  have C0 : 0 ≤ ∑ j, s j := Finset.sum_nonneg fun j _ => s0 j
  have D0 : (0:ℝ) < D := lt_of_le_of_lt (by positivity) hD
  have D1 : 1 ≤ D := by exact_mod_cast D0
  rw [div_lt_iff₀ g0] at hD
  let cnt : J → ℕ := fun j => ⌊(D:ℝ) * l j⌋₊
  let fr : J → ℝ := fun j => D * l j - cnt j
  have fr0 : ∀ j, 0 ≤ fr j := fun j => sub_nonneg.2 (Nat.floor_le (mul_nonneg D0.le (hl.1 j)))
  have fr1 : ∀ j, fr j ≤ 1 := fun j => by have := (Nat.lt_floor_add_one ((D:ℝ) * l j)).le; simp only [fr, cnt]; linarith
  have hsum : ∑ j, (cnt j : ℝ) + ∑ j, fr j = D := by
    simp only [fr]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hl.2]; ring
  have cntle : ∑ j, cnt j ≤ D := by
    have : ((∑ j, cnt j : ℕ) : ℝ) ≤ D := by
      push_cast; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => fr0 j]
    exact_mod_cast this
  set Rn := D - ∑ j, cnt j with hRn
  have hRr : (Rn : ℝ) = ∑ j, fr j := by rw [hRn, Nat.cast_sub cntle]; push_cast; linarith
  let y : Path T → ℝ := fun w => ∑ j, fr j * (s j * mass (p j) (π j) w)
  have y0 : ∀ w, 0 ≤ y w := fun w => Finset.sum_nonneg fun j _ => mul_nonneg (fr0 j) (mul_nonneg (s0 j) (mass_nonneg (hp j) (hπ j) w))
  obtain ⟨p₀, π₀, hp₀, hπ₀, ey⟩ := tl_realize T y y0
  set Y := ∑ w, y w with hY
  have eY : Y = ∑ j, fr j * s j := by
    rw [hY]; simp only [y]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, mass_sum _ _ _ (hp j) (hπ j), mul_one]
  have Y0 : 0 ≤ Y := Finset.sum_nonneg fun w _ => y0 w
  have YC : Y ≤ ∑ j, s j := by
    rw [eY]; exact Finset.sum_le_sum fun j _ => by nlinarith [fr1 j, s0 j]
  have RY : (Rn : ℝ) * (Y / Rn) = Y := by
    by_cases h : (Rn : ℝ) = 0
    · have h1 : ∑ j, fr j = 0 := hRr ▸ h
      have h2 : Y = 0 := by
        rw [eY]; exact Finset.sum_eq_zero fun j _ => by
          rw [(Finset.sum_eq_zero_iff_of_nonneg fun j _ => fr0 j).1 h1 j (Finset.mem_univ j), zero_mul]
      rw [h, h2]; simp
    · field_simp

  let cnt' : Option J → ℕ := fun o => o.elim Rn cnt
  let s' : Option J → ℝ := fun o => o.elim (Y / Rn) s
  let p' : Option J → Tab T := fun o => o.elim p₀ p
  let π' : Option J → Tab T := fun o => o.elim π₀ π
  let I := (o : Option J) × Fin (cnt' o)
  have cI : Fintype.card I = D := by
    change Fintype.card ((o : Option J) × Fin (cnt' o)) = D
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fintype.sum_option]
    change Rn + ∑ j, cnt j = D
    omega
  let e : Fin D ≃ I := (Fintype.equivFinOfCardEq cI).symm
  have sumI : ∀ F : Option J → ℝ, ∑ i : Fin D, F (e i).1 = Rn * F none + ∑ j, cnt j * F (some j) := by
    intro F
    rw [e.sum_comp fun a : I => F a.1]
    change ∑ a : (o : Option J) × Fin (cnt' o), F a.1 = _
    rw [Fintype.sum_sigma]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fintype.sum_option]
    rfl
  refine ⟨D, fun i => s' (e i).1, fun i => p' (e i).1, fun i => π' (e i).1, D1, fun i => ?_, fun i => ?_, fun i => ?_, fun w => ?_, ?_, fun hU i => ?_⟩
  · beta_reduce
    cases (e i).1 with
    | none => exact div_nonneg Y0 (Nat.cast_nonneg _)
    | some j => exact s0 j
  · beta_reduce
    cases (e i).1 with
    | none => exact hp₀
    | some j => exact hp j
  · beta_reduce
    cases (e i).1 with
    | none => exact hπ₀
    | some j => exact hπ j
  · rw [sumI fun o => s' o * mass (p' o) (π' o) w]
    simp only [s', p', π', Option.elim]
    rw [← mul_assoc, RY, ← ey, ← hz w, Finset.mul_sum]
    simp only [y]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [fr]; ring
  · rw [sumI fun o => ftv (fun w => s' o * mass (p' o) (π' o) w) (mass q (π' o))]
    simp only [s', p', π', Option.elim]
    have c1 : (Rn : ℝ) * ftv (fun w => Y / Rn * mass p₀ π₀ w) (mass q π₀) ≤ ∑ j, s j := by
      have := ftv_le_sum (z := fun w => Y / Rn * mass p₀ π₀ w) (w := mass q π₀)
        (fun w => mul_nonneg (div_nonneg Y0 (Nat.cast_nonneg _)) (mass_nonneg hp₀ hπ₀ w)) (mass_nonneg hq hπ₀)
      rw [← Finset.mul_sum, mass_sum _ _ _ hp₀ hπ₀, mul_one] at this
      calc _ ≤ (Rn : ℝ) * (Y / Rn) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = Y := RY
        _ ≤ _ := YC
    have c2 : ∑ j, (cnt j : ℝ) * ftv (fun w => s j * mass (p j) (π j) w) (mass q (π j)) ≤ D * cost := by
      rw [hcost, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by have := fr0 j; simp only [fr] at this; linarith) (ftv_nonneg _ _)
    have : (D:ℝ) * (v - cost) = D * v - D * cost := by ring
    linarith
  · beta_reduce
    generalize e i = a
    obtain ⟨o, m⟩ := a
    cases o with
    | none =>
      have hR : (0:ℝ) < Rn := by
        have : 0 < Rn := lt_of_le_of_lt (Nat.zero_le _) (show m.1 < Rn from m.2)
        exact_mod_cast this
      change Y / Rn = 1
      rw [eY, hRr]
      simp_rw [hU, mul_one]
      rw [← hRr]; exact div_self hR.ne'
    | some j => exact hU j

theorem tl_types_gen {q : Tab T} (hq : Rows false T q) {z : Path T → ℝ} (z0 : ∀ w, 0 ≤ z w) {v : ℝ} (h : proj q z < v) :
    ∃ U, tl_Types q z v U := by
  have ne : Nonempty {ρ : Tab T // Rows true T ρ} := ⟨⟨_, (rows_true_nonempty T).some_mem⟩⟩
  obtain ⟨⟨ρ, hρ⟩, h1⟩ := exists_lt_of_ciInf_lt h
  obtain ⟨ρs, c, hc, low, cl⟩ := exists_soft (Rule.const Unit ρ hρ) (δ := (v - ftv z (mass q ρ)) / 2) (by linarith)
  set r := ρs.tab () with hr
  have rr : Rows true T r := ρs.rows ()
  have pos : ∀ w, 0 < fac true T r w := fun w => hc.trans_le (low () w)
  have h2 := ftv_soft hq z hρ (ρ' := r) (δ := (v - ftv z (mass q ρ)) / 2) (by linarith) fun w => cl () w
  have h3 : ftv z (fun w => fac false T q w * fac true T r w) < v := by
    refine h2.trans_lt ?_
    change ftv z (mass q ρ) + _ < v
    linarith
  let y : Strat T → Path T → ℝ := fun t w => z w * ind T t w / fac true T r w
  have y0 : ∀ t w, 0 ≤ y t w := fun t w => div_nonneg (mul_nonneg (z0 w) (ind_nonneg t w)) (pos w).le
  have ym : ∀ t w, (∑ v, y t v) * mass (dis T t (y t)) (pure T t) w = y t w := fun t w =>
    dis_mass T t (y t) (y0 t) (fun w h => by simp only [y]; rw [show ind T t w = 0 from h]; simp) w
  refine ⟨_, tl_equalize hq (l := wt T r) (s := fun t => ∑ v, y t v) (p := fun t => dis T t (y t)) (π := fun t => pure T t)
    ⟨wt_nonneg T r rr, wt_sum T r rr⟩ (fun t => Finset.sum_nonneg fun w _ => y0 t w) (fun t => dis_rows T t _ (y0 t)) (fun t => pure_rows T t)
    (fun w => ?_) ?_⟩
  · simp_rw [ym]
    have : ∀ t, wt T r t * y t w = (wt T r t * fac true T (pure T t) w) * (z w / fac true T r w) := fun t => by simp only [y]; ring
    simp_rw [this]
    rw [← Finset.sum_mul, wt_fac T r rr w]
    have := (pos w).ne'
    field_simp
  · refine lt_of_eq_of_lt ?_ h3
    simp_rw [ym]
    unfold ftv
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e1 : ∀ t, wt T r t * max (y t w - mass q (pure T t) w) 0
        = (wt T r t * fac true T (pure T t) w) * max (z w / fac true T r w - fac false T q w) 0 := fun t => by
      rw [mul_assoc, mul_max_zero (ind_nonneg t w)]
      congr 2; simp only [y]; unfold mass; ring
    simp_rw [e1]
    rw [← Finset.sum_mul, wt_fac T r rr w, mul_max_zero (pos w).le]
    congr 1
    have := (pos w).ne'
    field_simp

theorem tl_types_rec {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) {v : ℝ}
    (h : envelope q (mass p π) < v) : tl_Types q (mass p π) v True := by
  obtain ⟨c, ⟨m, l, p', π', hl, hp', hπ', hz, rfl⟩, h1⟩ := exists_lt_of_csInf_lt ⟨_, splits_self q hp hπ⟩ h
  obtain ⟨D, s, a, b, h2, h3, h4, h5, h6, h7, h8⟩ := tl_equalize hq (l := l) (s := fun _ => 1) hl (fun _ => zero_le_one) hp' hπ'
    (z := mass p π) (v := v) (fun w => by simpa using hz w) (by simpa using h1)
  exact ⟨D, s, a, b, h2, h3, h4, h5, h6, h7, fun _ => h8 fun _ => rfl⟩

end Full
