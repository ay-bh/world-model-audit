import Full.Appendix.Runs
import Full.Appendix.RatesLowerFlat

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def rl_S (m : ℕ) (T : Tree) (q p π p₁ π₁ p₂ π₂ : Tab T) : ℝ :=
  ∑ a : Aug (acts m) T, augMass (acts m) T p₁ π₁ q a * augMass (acts m) T p₂ π₂ q a / augMass (acts m) T p π q a

theorem rl_S_self {m : ℕ} {T : Tree} {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π) :
    rl_S m T q p π p π p π = 1 := by
  unfold rl_S
  rw [← augMass_sum (e := acts m) T hp hπ hq]
  exact Finset.sum_congr rfl fun a _ => mul_self_div_self _

theorem rl_S_act {m k : ℕ} (f : Fin (k+1) → Tree) (q p π p₁ π₁ p₂ π₂ : Tab (.node true k f)) :
    rl_S m (.node true k f) q p π p₁ π₁ p₂ π₂
      = (∑ i, π₁.1 i * π₂.1 i / π.1 i * rl_S m (f i) (q.2 i) (p.2 i) (π.2 i) (p₁.2 i) (π₁.2 i) (p₂.2 i) (π₂.2 i)) *
        (∑ i, π₁.1 i * π₂.1 i / π.1 i) ^ m := by
  unfold rl_S
  rw [sum_aug, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (∑ i, π₁.1 i * π₂.1 i / π.1 i) ^ m = ∑ r : Fin (acts m true) → Fin (k+1), ∏ j, (π₁.1 (r j) * π₂.1 (r j) / π.1 (r j)) := by
    change (∑ i, π₁.1 i * π₂.1 i / π.1 i) ^ (acts m true) = _
    exact Fintype.sum_pow _ _
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (π₁.1 i * (∏ j, π₁.1 (r j)) * augMass (acts m) (f i) (p₁.2 i) (π₁.2 i) (q.2 i) a) *
    (π₂.1 i * (∏ j, π₂.1 (r j)) * augMass (acts m) (f i) (p₂.2 i) (π₂.2 i) (q.2 i) a) /
    (π.1 i * (∏ j, π.1 (r j)) * augMass (acts m) (f i) (p.2 i) (π.2 i) (q.2 i) a) = _
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, mul_mul_mul_comm, mul_div_mul_comm, mul_mul_mul_comm, mul_div_mul_comm]
  ring

theorem rl_S_obs {m k : ℕ} (f : Fin (k+1) → Tree) (q p π p₁ π₁ p₂ π₂ : Tab (.node false k f)) :
    rl_S m (.node false k f) q p π p₁ π₁ p₂ π₂
      = ∑ i, p₁.1 i * p₂.1 i / p.1 i * rl_S m (f i) (q.2 i) (p.2 i) (π.2 i) (p₁.2 i) (π₁.2 i) (p₂.2 i) (π₂.2 i) := by
  unfold rl_S
  rw [sum_aug]
  refine Finset.sum_congr rfl fun i _ => ?_
  have u : ∀ F : (Fin (acts m false) → Fin (k+1)) → ℝ, ∑ r, F r = F fun j => absurd j.2 (Nat.not_lt_zero _) := fun F => by
    have : Subsingleton (Fin (acts m false) → Fin (k+1)) := ⟨fun a b => funext fun j => absurd j.2 (Nat.not_lt_zero _)⟩
    exact Fintype.sum_subsingleton _ _
  rw [u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have o : ∀ F : Fin (acts m false) → ℝ, ∏ j, F j = 1 := fun F => Finset.prod_eq_one fun j _ => absurd j.2 (Nat.not_lt_zero _)
  change (p₁.1 i * (∏ j, _) * augMass (acts m) (f i) (p₁.2 i) (π₁.2 i) (q.2 i) a) *
    (p₂.1 i * (∏ j, _) * augMass (acts m) (f i) (p₂.2 i) (π₂.2 i) (q.2 i) a) /
    (p.1 i * (∏ j, _) * augMass (acts m) (f i) (p.2 i) (π.2 i) (q.2 i) a) = _
  rw [o, o, o, mul_one, mul_one, mul_one, mul_mul_mul_comm, mul_div_mul_comm]

theorem rl_row {J : Type*} [Fintype J] {a l : J → ℝ} (ha : ∀ j, a j ≠ 0) (h1 : ∑ j, a j = 1) (hl : ∑ j, l j = 0) (r r' : ℝ) :
    ∑ j, (a j + r * l j) * (a j + r' * l j) / a j = 1 + r * r' * ∑ j, l j ^ 2 / a j := by
  have e : ∀ j, (a j + r * l j) * (a j + r' * l j) / a j = a j + (r + r') * l j + r * r' * (l j ^ 2 / a j) := fun j => by
    have := ha j; field_simp; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, h1, hl]; ring

structure rl_Tilt (ε : ℝ) (T : Tree) (q p π : Tab T) (g : Path T → ℝ) where
  P : ℝ → Tab T
  D : ℝ → Tab T
  A : Path T → ℝ
  U : Path T → ℝ
  E : ℝ
  ρ : ℝ
  J : ℝ
  τ : ℝ
  τ0 : 0 < τ
  ρ0 : 0 ≤ ρ
  ρ1 : ρ ≤ 1
  J0 : 0 ≤ J
  P0 : P 0 = p
  rP : ∀ u, |u| ≤ τ → Rows false T (P u)
  rD : ∀ r, |r| ≤ τ → Rows true T (D r)
  fP : ∀ u w, fac false T (P u) w = fac false T p w * (1 + ε * u * A w)
  fD : ∀ r w, fac true T (D r) w = fac true T π w + r * U w
  AU : ∀ w, A w * U w = U w
  gain : 0 < ∑ w, fac false T q w * U w * g w
  S : ∀ (m : ℕ) (u r u' r' : ℝ), rl_S m T q p π (P u) (D r) (P u') (D r')
    = 1 + ε * (u * u' * E) + ρ * (1 + ε * u) * (1 + ε * u') * ((1 + r * r' * J) ^ (m+1) - 1)

theorem rl_pos_node {b c : Bool} {k : ℕ} {f : Fin (k+1) → Tree} {t : Tab (.node c k f)} (ht : Rows b (.node c k f) t)
    (h : ∀ w, 0 < fac b (.node c k f) t w) : (c = b → ∀ i, 0 < t.1 i) ∧ ∀ i w, 0 < fac b (f i) (t.2 i) w := by
  have key : ∀ i w, 0 < (if c = b then t.1 i else 1) * fac b (f i) (t.2 i) w := fun i w => by
    have := h ⟨i, w⟩; rwa [fac_node] at this
  have nn : ∀ i w, 0 ≤ fac b (f i) (t.2 i) w := fun i w => fac_nonneg b (f i) _ (ht.2 i) w
  constructor
  · intro hc i
    obtain ⟨w⟩ := instNonemptyPath (f i)
    have := key i w
    rw [ite_eq_left hc] at this
    exact pos_of_mul_pos_left this (nn i w)
  · intro i w
    exact lt_of_le_of_ne (nn i w) fun h0 => by have := key i w; rw [← h0, mul_zero] at this; exact lt_irrefl _ this

end Full
