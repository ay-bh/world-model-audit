import Full.Appendix.FiniteLowerLin
import Full.Appendix.FiniteLowerBlock

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree} {q p π : Tab T}

theorem tl_order (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) :
    0 ≤ suppGap q (mass p π) ∧ suppGap q (mass p π) ≤ proj q (mass p π) ∧ proj q (mass p π) ≤ envelope q (mass p π) ∧
      envelope q (mass p π) ≤ ftv (mass p π) (mass q π) := by
  haveI : Nonempty {ρ : Tab T // Rows true T ρ} := ⟨⟨π, hπ⟩⟩
  have le1 : ∀ ρ : {ρ : Tab T // Rows true T ρ}, 0 ≤ 1 - ∑ w, if 0 < mass p π w then mass q ρ.1 w else 0 := fun ρ => by
    have : ∑ w, (if 0 < mass p π w then mass q ρ.1 w else 0) ≤ ∑ w, mass q ρ.1 w := Finset.sum_le_sum fun w _ => by
      split_ifs
      · exact le_rfl
      · exact mass_nonneg hq ρ.2 w
    rw [mass_sum _ _ _ hq ρ.2] at this; linarith
  refine ⟨le_ciInf le1, ?_, ?_, envelope_le_ftv q hp hπ⟩
  · refine ciInf_mono ⟨0, by rintro _ ⟨ρ, rfl⟩; exact le1 ρ⟩ fun ρ => ?_
    have e : 1 - ∑ w, (if 0 < mass p π w then mass q ρ.1 w else 0) = ∑ w, (mass p π w - if 0 < mass p π w then mass q ρ.1 w else 0) := by
      rw [Finset.sum_sub_distrib, mass_sum _ _ _ hp hπ]
    rw [e]
    refine Finset.sum_le_sum fun w _ => ?_
    rcases (mass_nonneg hp hπ w).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [ite_eq_left h]; exact le_max_left _ _
  · refine le_trans ?_ (projv_le_envelope q hp hπ)
    exact le_projv _ _ fun t ht => ciInf_le (f := fun ρ : {ρ : Tab T // Rows true T ρ} => ftv (mass p π) (mass q ρ.1))
      ⟨0, by rintro _ ⟨ρ, rfl⟩; exact ftv_nonneg _ _⟩ ⟨t, ht⟩

variable (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : α + β < 1)
include hα hβ hs

theorem tl_gen_block (h : proj q (mass p π) < ftv (mass p π) (mass q π)) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ → 1 ≤ M * ε ^ 2 →
      ∀ n ∈ genKnown M (.const _ q hq) (finDesign hM hp hπ) α β ε, c * (Real.sqrt M / ε) ≤ n := by
  obtain ⟨U, ty⟩ := tl_types_gen hq (mass_nonneg hp hπ) h
  obtain ⟨c, ε₀, hc, hε₀, key⟩ := tl_bad_block hq hp hπ ty (δ := (1 - α - β) / 2) (by linarith)
  refine ⟨c, ε₀, hc, hε₀, fun M hM ε h1 h2 h3 n hn => ?_⟩
  by_contra hlt
  exact tl_bad_gen (key M hM ε h1 h2 h3 n (not_le.1 hlt)) (by linarith) hα.le (by linarith) hn

theorem tl_gen_par (h0 : 0 < ftv (mass p π) (mass q π)) (h : suppGap q (mass p π) < ftv (mass p π) (mass q π)) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      ∀ n ∈ genKnown M (.const _ q hq) (finDesign hM hp hπ) α β ε, c * (1 / ε ^ 2) ≤ n := by
  obtain ⟨c, ε₀, hc, hε₀, key⟩ := tl_bad_par hq hp hπ h0 h (δ := (1 - α - β) / 2) (by linarith)
  refine ⟨c, ε₀, hc, hε₀, fun M hM ε h1 h2 n hn => ?_⟩
  by_contra hlt
  exact tl_bad_gen (key M hM ε h1 h2 n (not_le.1 hlt)) (by linarith) hα.le (by linarith) hn

theorem tl_gen_lin (h0 : 0 < ftv (mass p π) (mass q π)) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      ∀ n ∈ genKnown M (.const _ q hq) (finDesign hM hp hπ) α β ε, c * (1 / ε) ≤ n := by
  obtain ⟨c, ε₀, hc, hε₀, key⟩ := tl_bad_lin hq hp hπ h0 (δ := (1 - α - β) / 2) (by linarith)
  refine ⟨c, ε₀, hc, hε₀, fun M hM ε h1 h2 n hn => ?_⟩
  by_contra hlt
  exact tl_bad_gen (key M hM ε h1 h2 n (not_le.1 hlt)) (by linarith) hα.le (by linarith) hn

theorem tl_rec_block' (known : Bool) (h : envelope q (mass p π) < ftv (mass p π) (mass q π)) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ → 1 ≤ M * ε ^ 2 →
      ∀ n ∈ recKnown known M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε, c * (Real.sqrt M / ε) ≤ n := by
  obtain ⟨c, ε₀, hc, hε₀, key⟩ := tl_bad_block hq hp hπ (tl_types_rec hq hp hπ h) (δ := (1 - α - β) / 2) (by linarith)
  refine ⟨c, ε₀, hc, hε₀, fun M hM ε h1 h2 h3 n hn => ?_⟩
  by_contra hlt
  exact tl_bad_rec known (key M hM ε h1 h2 h3 n (not_le.1 hlt)) trivial (by linarith) hα.le (by linarith) hn

theorem tl_rec_par' (known : Bool) (h0 : 0 < ftv (mass p π) (mass q π)) (h : suppGap q (mass p π) < ftv (mass p π) (mass q π)) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      ∀ n ∈ recKnown known M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε, c * (1 / ε ^ 2) ≤ n := by
  obtain ⟨c, ε₀, hc, hε₀, key⟩ := tl_bad_par hq hp hπ h0 h (δ := (1 - α - β) / 2) (by linarith)
  refine ⟨c, ε₀, hc, hε₀, fun M hM ε h1 h2 n hn => ?_⟩
  by_contra hlt
  exact tl_bad_rec known (key M hM ε h1 h2 n (not_le.1 hlt)) trivial (by linarith) hα.le (by linarith) hn

theorem tl_rec_lin' (known : Bool) (h0 : 0 < ftv (mass p π) (mass q π)) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      ∀ n ∈ recKnown known M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε, c * (1 / ε) ≤ n := by
  obtain ⟨c, ε₀, hc, hε₀, key⟩ := tl_bad_lin hq hp hπ h0 (δ := (1 - α - β) / 2) (by linarith)
  refine ⟨c, ε₀, hc, hε₀, fun M hM ε h1 h2 n hn => ?_⟩
  by_contra hlt
  exact tl_bad_rec known (key M hM ε h1 h2 n (not_le.1 hlt)) trivial (by linarith) hα.le (by linarith) hn

theorem tl_rec_block (h : envelope q (mass p π) < ftv (mass p π) (mass q π)) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ → 1 ≤ M * ε ^ 2 →
      ∀ n ∈ recKnown true M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε, c * (Real.sqrt M / ε) ≤ n :=
  tl_rec_block' hq hp hπ hα hβ hs true h

theorem tl_rec_par (h0 : 0 < ftv (mass p π) (mass q π)) (h : suppGap q (mass p π) < ftv (mass p π) (mass q π)) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      ∀ n ∈ recKnown true M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε, c * (1 / ε ^ 2) ≤ n :=
  tl_rec_par' hq hp hπ hα hβ hs true h0 h

theorem tl_rec_lin (h0 : 0 < ftv (mass p π) (mass q π)) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      ∀ n ∈ recKnown true M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε, c * (1 / ε) ≤ n :=
  tl_rec_lin' hq hp hπ hα hβ hs true h0

end Full
