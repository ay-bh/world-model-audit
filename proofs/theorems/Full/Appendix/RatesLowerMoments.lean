import Full.Appendix.RatesLowerTypes

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem rl_square {Ω : Type*} [Fintype Ω] (a b z : Ω → ℝ) : ∑ w, ((a w + b w) / 2) ^ 2 / z w
    = ((∑ w, a w * a w / z w + ∑ w, a w * b w / z w) + (∑ w, b w * a w / z w + ∑ w, b w * b w / z w)) / 4 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem rl_scale {Ω : Type*} [Fintype Ω] (a b z : Ω → ℝ) (c c' : ℝ) :
    ∑ w, (c * a w) * (c' * b w) / z w = c * c' * ∑ w, a w * b w / z w := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring

namespace rl_Tilt
variable {T : Tree} {ε : ℝ} {q p π : Tab T}

theorem value (X : rl_Tilt ε T q p π (rl_ev (mass p π) (mass q π))) (hε : ε = 0 ∨ ε = 1) {t δ : ℝ}
    (best : ∀ s w, max (rl_c ε t s * mass (X.pt t s) (X.at' t δ s) w - mass q (X.at' t δ s) w) 0
        = (rl_c ε t s * mass (X.pt t s) (X.at' t δ s) w - mass q (X.at' t δ s) w) * rl_ev (mass p π) (mass q π) w) :
    (ftv (fun w => rl_c ε t true * mass (X.pt t true) (X.at' t δ true) w) (mass q (X.at' t δ true)) +
      ftv (fun w => rl_c ε t false * mass (X.pt t false) (X.at' t δ false) w) (mass q (X.at' t δ false))) / 2
      = ftv (mass p π) (mass q π) - δ * t * ∑ w, fac false T q w * X.U w * rl_ev (mass p π) (mass q π) w := by
  rw [rl_ev_ftv (mass p π) (mass q π), Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold ftv
  simp_rw [best]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 := X.avg_real hε t δ w
  have h2 := X.avg_model t δ w
  linear_combination (h1 - h2) * rl_ev (mass p π) (mass q π) w

variable {g : Path T → ℝ} (X : rl_Tilt ε T q p π g)

theorem S_type (hε : ε = 0 ∨ ε = 1) (m : ℕ) (t δ : ℝ) (s r : Bool) :
    rl_c ε t s * rl_c ε t r * rl_S m T q p π (X.pt t s) (X.at' t δ s) (X.pt t r) (X.at' t δ r)
      = (1 + (1 - ε) * (rl_sg s * t)) * (1 + (1 - ε) * (rl_sg r * t)) + ε * (rl_sg s * rl_sg r * t ^ 2 * X.E) +
        X.ρ * ((1 + rl_sg s * t) * (1 + rl_sg r * t) *
          ((1 + δ ^ 2 * X.J * ((t - rl_sg s) * (t - rl_sg r))) ^ (m+1) - 1)) := by
  unfold pt at' rl_c
  rw [X.S]
  have e : δ * (t - rl_sg s) * (δ * (t - rl_sg r)) * X.J = δ ^ 2 * X.J * ((t - rl_sg s) * (t - rl_sg r)) := by ring
  rw [e]
  rcases hε with rfl | rfl <;> ring

theorem chi_aug (hε : ε = 0 ∨ ε = 1) {t δ : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (m : ℕ)
    (small : 4 * (((m+1 : ℕ):ℝ) * (δ ^ 2 * X.J)) ≤ 1) :
    ∑ a : Aug (acts m) T, ((rl_c ε t true * augMass (acts m) T (X.pt t true) (X.at' t δ true) q a +
      rl_c ε t false * augMass (acts m) T (X.pt t false) (X.at' t δ false) q a) / 2) ^ 2 / augMass (acts m) T p π q a
      ≤ 1 + (((m+1 : ℕ):ℝ) * (δ ^ 2 * X.J)) ^ 2 := by
  have mom := rl_moment (y := δ ^ 2 * X.J) (t := t) (k := m+1) (Nat.succ_pos m) (mul_nonneg (sq_nonneg _) X.J0) small t0 t1
  rw [rl_square, rl_scale, rl_scale, rl_scale, rl_scale]
  have h := X.S_type hε m t δ
  unfold rl_S at h
  rw [h true true, h true false, h false true, h false false]
  simp only [rl_sg, ite_true, Bool.false_eq_true, ite_false]
  have e1 : t + 1 = t - -1 := by ring
  have e2 : 1 - t = 1 + -1 * t := by ring
  rw [e1, e2] at mom
  simp only [one_mul] at mom ⊢
  set M := ((1 + t) * (1 + t) * ((1 + δ ^ 2 * X.J * ((t - 1) * (t - 1))) ^ (m + 1) - 1) +
        (1 + t) * (1 + -1 * t) * ((1 + δ ^ 2 * X.J * ((t - 1) * (t - -1))) ^ (m + 1) - 1) +
      ((1 + -1 * t) * (1 + t) * ((1 + δ ^ 2 * X.J * ((t - -1) * (t - 1))) ^ (m + 1) - 1) +
        (1 + -1 * t) * (1 + -1 * t) * ((1 + δ ^ 2 * X.J * ((t - -1) * (t - -1))) ^ (m + 1) - 1))) / 4 with hM
  have r1 : X.ρ * M ≤ (((m+1 : ℕ):ℝ) * (δ ^ 2 * X.J)) ^ 2 :=
    (mul_le_mul_of_nonneg_left mom X.ρ0).trans (mul_le_of_le_one_left (sq_nonneg _) X.ρ1)
  refine le_trans (le_of_eq ?_) (add_le_add_right r1 1)
  rw [hM]
  rcases hε with rfl | rfl <;> ring

theorem chi_runs (X : rl_Tilt 0 T q p π g) (hp : Rows false T p) (hπ : Rows true T π) (pos : ∀ w, 0 < mass p π w)
    {t δ : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d0 : 0 ≤ δ) (hd : 2 * δ ≤ X.τ) (b : ℕ) (hb : 1 ≤ b) {J : ℝ}
    (hJ : J = ∑ w, (fac false T p w * X.U w) ^ 2 / mass p π w) (small : 4 * ((b:ℝ) * (δ ^ 2 * J)) ≤ 1) :
    ∑ a : Fin b → Path T, ((rl_c 0 t true * ∏ j, mass (X.pt t true) (X.at' t δ true) (a j) +
      rl_c 0 t false * ∏ j, mass (X.pt t false) (X.at' t δ false) (a j)) / 2) ^ 2 / ∏ j, mass p π (a j)
      ≤ 1 + ((b:ℝ) * (δ ^ 2 * J)) ^ 2 := by
  have J0 : 0 ≤ J := by rw [hJ]; exact Finset.sum_nonneg fun w _ => div_nonneg (sq_nonneg _) (pos w).le
  have ms : ∀ s w, mass (X.pt t s) (X.at' t δ s) w = mass p π w + δ * (t - rl_sg s) * (fac false T p w * X.U w) := fun s w => by
    unfold mass pt at'; rw [X.fP, X.fD]; ring
  have one : ∑ w, mass p π w = 1 := mass_sum T p π hp hπ

  have zero : ∑ w, fac false T p w * X.U w = 0 := by
    have h : ∑ w, mass p (X.D X.τ) w = 1 := mass_sum T p _ hp (X.rD _ (by rw [abs_of_pos X.τ0]))
    have e : ∀ w, mass p (X.D X.τ) w = mass p π w + X.τ * (fac false T p w * X.U w) := fun w => by
      unfold mass; rw [X.fD]; ring
    simp_rw [e, Finset.sum_add_distrib, one, ← Finset.mul_sum] at h
    have := X.τ0.ne'
    have h2 : X.τ * ∑ w, fac false T p w * X.U w = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left this
  have pair : ∀ s r, ∑ w, mass (X.pt t s) (X.at' t δ s) w * mass (X.pt t r) (X.at' t δ r) w / mass p π w
      = 1 + δ ^ 2 * J * ((t - rl_sg s) * (t - rl_sg r)) := fun s r => by
    simp_rw [ms]
    rw [rl_row (fun w => (pos w).ne') one zero, hJ]; ring
  have prod : ∀ s r, ∑ a : Fin b → Path T, (∏ j, mass (X.pt t s) (X.at' t δ s) (a j)) * (∏ j, mass (X.pt t r) (X.at' t δ r) (a j)) /
      ∏ j, mass p π (a j) = (1 + δ ^ 2 * J * ((t - rl_sg s) * (t - rl_sg r))) ^ b := fun s r => by
    rw [← pair, Fintype.sum_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have mom := rl_moment (y := δ ^ 2 * J) (t := t) (k := b) hb (mul_nonneg (sq_nonneg _) J0) small t0 t1
  rw [rl_square, rl_scale, rl_scale, rl_scale, rl_scale, prod, prod, prod, prod]
  simp only [rl_c, rl_sg, ite_true, Bool.false_eq_true, ite_false]
  have e1 : t + 1 = t - -1 := by ring
  have e2 : 1 - t = 1 + -1 * t := by ring
  rw [e1, e2] at mom
  linarith

end rl_Tilt
end Full
