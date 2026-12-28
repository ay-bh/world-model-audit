import Full.Appendix.FiniteUpperTaylor
import Full.Appendix.FiniteUpperKnown
import Full.Appendix.FiniteUpperRep

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

theorem tu_aug_real {M : ℕ} (μ : Measure (Fin M)) [IsProbabilityMeasure μ] (p' : Dyn (Fin M) T) (π' : Pol (Fin M) T) (q' : Dyn (Fin M) T)
    (x : Fin M) (a : Run1 T) :
    (augLaw (reps 1) μ p' π' q').real {(x, a)} = μ.real {x} * augMass (reps 1) T (p'.tab x) (π'.tab x) (q'.tab x) a := by
  unfold augLaw
  rw [measureReal_def, tu_dens_single, ENNReal.toReal_mul, ENNReal.toReal_ofReal (augMass_nonneg T _ _ _ (p'.rows x) (π'.rows x) (q'.rows x) a)]
  rfl

theorem tu_real_sum {M : ℕ} (μ : Measure (Fin M)) [IsProbabilityMeasure μ] : ∑ x, μ.real {x} = 1 := by simp

theorem tu_gap {p π q : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (hq : Rows false T q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (_ : 1 ≤ M) (μ ν : Measure (Fin M)) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (p' : Dyn (Fin M) T) (π' : Pol (Fin M) T) (q' : Dyn (Fin M) T) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
      (∀ a, |∑ x, (augLaw (reps 1) μ p' π' q').real {(x, a)} - augMass (reps 1) T p π q a| ≤ τ) →
      (∀ a, (∑ x, (M * (augLaw (reps 1) μ p' π' q').real {(x, a)} - ∑ x', (augLaw (reps 1) μ p' π' q').real {(x', a)}) ^ 2) / M ≤ τ) →
      (∑ x, ((M:ℝ) * ν.real {x} - 1) ^ 2) / M ≤ τ →
      ftv (mass p π) (mass q π) - C * τ ≤ tv (law μ p' π') (law ν q' π') := by
  classical
  let F : Path T → Prop := fun w => mass q π w < mass p π w
  obtain ⟨A, K, K0, loc⟩ := tu_local hp hπ hq F fun w hw => (mass_nonneg hq hπ w).trans_lt hw
  set D : ℝ := ((Fintype.card (Run1 T) : ℕ) : ℝ) with hD
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  refine ⟨D + ‖A‖ + K * (2 * D + 1) + 1, by positivity, fun M hM μ ν hμ hν p' π' q' τ τ0 τ1 h1 h2 h3 => ?_⟩
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  set u := augMass (reps 1) T p π q with hu
  let m : Fin M → Run1 T → ℝ := fun x a => (augLaw (reps 1) μ p' π' q').real {(x, a)}
  have em : ∀ x a, m x a = μ.real {x} * augMass (reps 1) T (p'.tab x) (π'.tab x) (q'.tab x) a := fun x a => tu_aug_real μ p' π' q' x a
  let b : Run1 T → ℝ := fun a => ∑ x, m x a
  let S : Fin M → ℝ := fun x => ∑ w, if F w then mass (q'.tab x) (π'.tab x) w else 0
  set s := ∑ w, (if F w then mass q π w else 0) with hs

  have model : ∑ x, ν.real {x} * S x ≤ s + ‖A‖ * τ + K * ((2 * D + 1) * τ) := by
    have pt : ∀ x, (M * ν.real {x}) * S x ≤ s * (M * ν.real {x}) + A ((fun a => M * m x a) - u) +
        K * (∑ a, (M * m x a - u a) ^ 2 + (M * ν.real {x} - 1) ^ 2) := fun x => by
      have h := loc (p'.tab x) (π'.tab x) (q'.tab x) (p'.rows x) (π'.rows x) (q'.rows x) (M * μ.real {x}) (M * ν.real {x})
        (by positivity) (by positivity)
      have e : ∀ a, M * μ.real {x} * augMass (reps 1) T (p'.tab x) (π'.tab x) (q'.tab x) a = M * m x a := fun a => by rw [em]; ring
      simp_rw [e] at h
      exact h
    have sum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => pt x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, tu_real_sum ν, mul_one, ← Finset.mul_sum,
      ← map_sum, Finset.sum_add_distrib] at sum
    have e1 : ∑ x, (M * ν.real {x}) * S x = M * ∑ x, ν.real {x} * S x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ x : Fin M, ((fun a => M * m x a) - u) = (M:ℝ) • (b - u) := by
      funext a
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp; ring
    have e3 : A (b - u) ≤ ‖A‖ * τ := by
      refine (le_abs_self _).trans ((A.le_opNorm (b - u)).trans ?_)
      gcongr
      exact (pi_norm_le_iff_of_nonneg τ0).2 fun a => h1 a
    have e4 : ∑ x, ∑ a, (M * m x a - u a) ^ 2 ≤ M * (2 * D * τ) := by
      rw [Finset.sum_comm]
      have each : ∀ a, ∑ x, (M * m x a - u a) ^ 2 ≤ M * (2 * τ) := fun a => by
        have e : ∑ x, (M * m x a - u a) ^ 2 = ∑ x, (M * m x a - b a) ^ 2 + M * (b a - u a) ^ 2 := by
          have : ∀ x, (M * m x a - u a) ^ 2 = (M * m x a - b a) ^ 2 + 2 * (b a - u a) * (M * m x a) + ((b a - u a) ^ 2 - 2 * (b a - u a) * b a) := fun x => by ring
          simp_rw [this]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          change _ + 2 * (b a - u a) * (M * b a) + _ = _
          simp; ring
        have a1 : ∑ x, (M * m x a - b a) ^ 2 ≤ τ * M := (div_le_iff₀ M0).1 (h2 a)
        have a2 : (b a - u a) ^ 2 ≤ τ := by
          have h4 : |b a - u a| ≤ τ := h1 a
          rw [← sq_abs]
          calc _ ≤ τ ^ 2 := by gcongr
            _ ≤ τ := by nlinarith
        rw [e]; nlinarith
      calc _ ≤ ∑ _a : Run1 T, M * (2 * τ) := Finset.sum_le_sum fun a _ => each a
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hD]; ring
    have e5 : ∑ x, ((M:ℝ) * ν.real {x} - 1) ^ 2 ≤ τ * M := (div_le_iff₀ M0).1 h3
    rw [e1, e2, map_smul, smul_eq_mul] at sum
    have e6 : K * (∑ x, ∑ a, (M * m x a - u a) ^ 2 + ∑ x, ((M:ℝ) * ν.real {x} - 1) ^ 2) ≤ K * (M * (2 * D * τ) + τ * M) := by gcongr
    have : M * ∑ x, ν.real {x} * S x ≤ M * (s + ‖A‖ * τ + K * ((2 * D + 1) * τ)) := by nlinarith [mul_le_mul_of_nonneg_left e3 M0.le]
    exact le_of_mul_le_mul_left this M0

  have real : (∑ w, if F w then mass p π w else 0) - D * τ ≤ ∑ x, μ.real {x} * ∑ w, (if F w then mass (p'.tab x) (π'.tab x) w else 0) := by
    let g : Path T → ℝ := fun w => if F w then 1 else 0
    have g1 : ∀ (p' π' q' : Tab T), Rows false T p' → Rows true T π' → Rows false T q' →
        (∑ w, if F w then mass p' π' w else 0) = ∑ a, augMass (reps 1) T p' π' q' a * g (Aug.run T a) := fun p' π' q' a1 a2 a3 => by
      rw [augMass_run T p' π' q' a1 a2 a3 g]
      exact Finset.sum_congr rfl fun w _ => by simp only [g]; split_ifs <;> simp
    have e1 : ∑ x, μ.real {x} * ∑ w, (if F w then mass (p'.tab x) (π'.tab x) w else 0) = ∑ a, b a * g (Aug.run T a) := by
      simp only [b]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [g1 _ _ (q'.tab x) (p'.rows x) (π'.rows x) (q'.rows x), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [em]; ring
    rw [e1, g1 p π q hp hπ hq]
    have e2 : D * τ = ∑ _a : Run1 T, τ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := (abs_le.1 (h1 a)).1
    change -τ ≤ b a - u a at h
    simp only [g]
    split_ifs <;> linarith

  have mE : MeasurableSet {y : Fin M × Path T | F y.2} := .of_discrete
  have low := le_tv (law μ p' π') (law ν q' π') mE
  rw [tu_law_event, tu_law_event, integral_fintype .of_finite, integral_fintype .of_finite] at low
  simp only [smul_eq_mul] at low
  have val : ftv (mass p π) (mass q π) = (∑ w, if F w then mass p π w else 0) - s := by
    rw [hs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with h
    · exact max_eq_left (by have : mass q π w < mass p π w := h; linarith)
    · rw [sub_zero]; exact max_eq_right (by have := not_lt.1 h; linarith)
  rw [val]
  nlinarith

end Full
