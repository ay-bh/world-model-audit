import Full.Appendix.FiniteLowerSum
import Full.Appendix.FiniteLowerMix
import Full.Appendix.FiniteLowerTypes
import Full.Appendix.FiniteLowerArith
import Full.Appendix.FiniteLowerPar

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

theorem tl_bad_block {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) {U : Prop}
    (ty : tl_Types q (mass p π) (ftv (mass p π) (mass q π)) U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ → 1 ≤ M * ε ^ 2 → ∀ n : ℕ,
      (n:ℝ) < c * (Real.sqrt M / ε) → tl_Bad hM hq hp hπ δ ε n U := by
  classical
  obtain ⟨D, s, pt, πt, hD, s0, hpt, hπt, avg, cost, hU⟩ := ty
  set z := mass p π with hz
  set v := ftv z (mass q π) with hv
  have zsimp : z ∈ Simplex (Path T) := ⟨mass_nonneg hp hπ, mass_sum _ _ _ hp hπ⟩
  have D0 : (D:ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have yn : ∀ i w, 0 ≤ s i * mass (pt i) (πt i) w := fun i w => mul_nonneg (s0 i) (mass_nonneg (hpt i) (hπt i) w)
  let l : Fin D → Path T → ℝ := fun i w => s i * mass (pt i) (πt i) w / z w
  have l0 : ∀ i w, 0 ≤ l i w := fun i w => div_nonneg (yn i w) (zsimp.1 w)
  have lz : ∀ i w, s i * mass (pt i) (πt i) w = z w * l i w := by
    intro i w
    by_cases h : z w = 0
    · have := avg w
      rw [h, mul_zero] at this
      rw [h, zero_mul]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => yn i w).1 this i (Finset.mem_univ i)
    · simp only [l]; field_simp
  have lavg : ∀ w, 0 < z w → (∑ i, l i w) / D = 1 := by
    intro w hw
    simp only [l]
    rw [← Finset.sum_div, avg]
    have := hw.ne'
    field_simp
  have ssum : ∑ i, s i = D := by
    have h1 : ∑ w, ∑ i, s i * mass (pt i) (πt i) w = D := by
      simp_rw [avg]; rw [← Finset.mul_sum, zsimp.2, mul_one]
    rw [Finset.sum_comm] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, mass_sum _ _ _ (hpt i) (hπt i), mul_one]
  set r := ∑ i, ftv (fun w => s i * mass (pt i) (πt i) w) (mass q (πt i)) with hr
  have g0 : 0 < D * v - r := by linarith
  obtain ⟨K, hK, core⟩ := tl_core hD (G := fun t t' => tl_form z l (some t) (some t')) (G' := fun _ _ => 1)
    (fun t t' => tl_form_nonneg zsimp.1 l0 _ _) (fun _ _ => zero_le_one) (tl_form_both hD zsimp lavg) (by simp [sq])
  have lg0 : 0 < Real.log (1 + 4 * δ ^ 2) := Real.log_pos (by nlinarith [sq_pos_of_pos hδ])
  obtain ⟨c, ε₀, hc, hε₀, ar⟩ := tl_arith hD g0 hK lg0
  refine ⟨c, ε₀, hc, hε₀, fun M hM ε hε hεε hMε n hn => ?_⟩
  haveI := uni_prob hM
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  obtain ⟨k, hk, hkg, small⟩ := ar M ε hM hε hεε hMε
  have small := small n hn
  let A := Arrange (M / D) D k
  have ne : Nonempty A := by
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (M / D)))) (n := k) (by simpa using hk)
    exact ⟨⟨⟨S, hS⟩, fun _ => 1⟩⟩
  letI mA : MeasurableSpace A := ⊤
  haveI : DiscreteMeasurableSpace A := ⟨fun _ => trivial⟩

  let so : Option (Fin D) → ℝ := fun o => o.elim 1 s
  let po : Option (Fin D) → Tab T := fun o => o.elim p pt
  let πo : Option (Fin D) → Tab T := fun o => o.elim π πt
  have so0 : ∀ o, 0 ≤ so o := fun o => by cases o with
    | none => exact zero_le_one
    | some i => exact s0 i
  have hpo : ∀ o, Rows false T (po o) := fun o => by cases o with
    | none => exact hp
    | some i => exact hpt i
  have hπo : ∀ o, Rows true T (πo o) := fun o => by cases o with
    | none => exact hπ
    | some i => exact hπt i
  have so1 : ∀ a : A, ∑ x : Fin M, so (typeAt a x) = M := fun a => by
    rw [tl_sum_one a so]
    change ((M:ℝ) - k * D) * 1 + k * ∑ i, s i = M
    rw [ssum]; ring
  let θ : A → World (Fin M) T := fun a => tl_world (fun x : Fin M => so (typeAt a x))
    (tl_start_prob hM (fun x => so0 _) (so1 a)) (fun x => po (typeAt a x)) (fun x => πo (typeAt a x)) (fun x => hpo _) fun x => hπo _
  let ℓ : A → Fin M × Path T → ℝ := fun a y => tl_opt l (typeAt a y.1) y.2
  have hℓ : ∀ o w, so o * mass (po o) (πo o) w = z w * tl_opt l o w := fun o w => by cases o with
    | none => change 1 * mass p π w = z w * 1; rw [hz]; ring
    | some i => exact lz i w
  set P := law (uni M) (.const _ p hp) (.const _ π hπ) with hP
  have eL : ∀ a, law (θ a).1.1 (θ a).2.1 (θ a).2.2 = P.withDensity fun y => ENNReal.ofReal (ℓ a y) := fun a =>
    tl_world_law hM (fun x => so0 _) hp hπ (Λ := ℓ a) fun x w => hℓ _ w
  refine ⟨A, mA, tl_unif A, tl_unif_prob A, θ, fun a => ?_, fun u a => ?_, fun E hE => ?_, fun E _ => .of_discrete⟩
  · have e := tl_world_V (hs := tl_start_prob hM (fun x : Fin M => so0 (typeAt a x)) (so1 a)) (p := fun x : Fin M => po (typeAt a x))
      (π := fun x : Fin M => πo (typeAt a x)) (hp := fun x => hpo _) (hπ := fun x => hπo _) hM (fun x => so0 _) (so1 a) hq
    refine lt_of_eq_of_lt e ?_
    rw [tl_sum_one a fun o => ftv (fun w => so o * mass (po o) (πo o) w) (mass q (πo o))]
    have e0 : ftv (fun w => so none * mass (po none) (πo none) w) (mass q (πo none)) = v := by
      change ftv (fun w => 1 * mass p π w) (mass q π) = v
      simp only [one_mul]; rfl
    rw [e0]
    change (((M:ℝ) - k * D) * v + k * r) / M < v - ε
    rw [div_lt_iff₀ M0]
    nlinarith
  · change (uni M).withDensity (fun x => ENNReal.ofReal (so (typeAt a x))) = uni M
    have : ∀ o, so o = 1 := fun o => by cases o with
      | none => rfl
      | some i => exact hU u i
    simp [this]
  · simp_rw [eL]
    refine tl_mix_close P (ℓ := ℓ) (fun a y => tl_opt_nonneg l0 _ _) (fun a => ?_) hδ.le ?_ E
    · rw [← eL a]; haveI := (θ a).1.2; exact law_prob _ _ _
    · have pair : ∀ a a' : A, ∫ y, ℓ a y * ℓ a' y ∂P = 1 + (D:ℝ) / M * tl_common (fun t t' => tl_form z l (some t) (some t')) a a' := by
        intro a a'
        rw [hP, tl_int_law hM hp hπ]
        have := tl_sum_pair hM hD a a' (tl_form z l) (tl_form_none zsimp) (tl_form_left hD zsimp lavg) (tl_form_right hD zsimp lavg)
        change (∑ x : Fin M, tl_form z l (typeAt a x) (typeAt a' x)) / M = _
        rw [this, mul_div_cancel_left₀ _ M0.ne']
      have triv : ∀ a a' : A, tl_common (fun _ _ => (1:ℝ)) a a' = 0 := fun a a' => by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [tl_exc, D0]
      have key := core M n k hM hk
      simp_rw [triv] at key
      simp only [mul_zero, add_zero, one_pow, mul_one] at key
      simp_rw [pair]
      refine key.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      calc _ ≤ Real.exp (Real.log (1 + 4 * δ ^ 2)) := Real.exp_le_exp.2 small
        _ = _ := Real.exp_log (by positivity)

end Full
