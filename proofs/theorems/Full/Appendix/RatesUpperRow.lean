import Full.Appendix.RatesUpperAug
import Full.Appendix.RatesUpperLemma1

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

section draws
variable {X : Type} [Fintype X] [DecidableEq X]

theorem ru_sum_cons {M : Type*} [AddCommMonoid M] {n : ℕ} (F : (Fin (n+1) → X) → M) :
    ∑ r, F r = ∑ x, ∑ r : Fin n → X, F (Fin.cons x r) := by
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => X).sum_comp, Fintype.sum_prod_type]; rfl

theorem ru_sum_append {M : Type*} [AddCommMonoid M] {a b : ℕ} (F : (Fin (a+b) → X) → M) :
    ∑ r, F r = ∑ r : Fin a → X, ∑ s : Fin b → X, F (Fin.append r s) := by
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]; rfl

variable {π : X → ℝ} (h1 : ∑ x, π x = 1)
include h1

theorem ru_m1 (g : X → ℝ) : ∀ n : ℕ, ∑ r : Fin n → X, (∏ j, π (r j)) * ∑ j, g (r j) = n * ∑ x, π x * g x
  | 0 => by simp
  | n+1 => by
    have ih := ru_m1 g n
    have dr := ru_draws h1 n
    rw [ru_sum_cons]
    simp_rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have : ∀ x, ∑ r : Fin n → X, (π x * ∏ j, π (r j)) * (g x + ∑ j, g (r j)) = π x * g x + π x * (n * ∑ x, π x * g x) := fun x => by
      rw [← ih, Finset.mul_sum]
      calc _ = ∑ r : Fin n → X, ((π x * g x) * ∏ j, π (r j) + π x * ((∏ j, π (r j)) * ∑ j, g (r j))) :=
            Finset.sum_congr rfl fun r _ => by ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, dr, mul_one]
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1]
    push_cast; ring

theorem ru_m2 (g : X → ℝ) : ∀ n : ℕ, ∑ r : Fin n → X, (∏ j, π (r j)) * (∑ j, g (r j)) ^ 2 =
    n * ∑ x, π x * g x ^ 2 + n * (n - 1) * (∑ x, π x * g x) ^ 2
  | 0 => by simp
  | n+1 => by
    have ih := ru_m2 g n
    have m1 := ru_m1 h1 g n
    have dr := ru_draws h1 n
    rw [ru_sum_cons]
    simp_rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    set μ := ∑ x, π x * g x
    set v := ∑ x, π x * g x ^ 2
    have : ∀ x, ∑ r : Fin n → X, (π x * ∏ j, π (r j)) * (g x + ∑ j, g (r j)) ^ 2 =
        π x * g x ^ 2 + 2 * (n * μ) * (π x * g x) + π x * (n * v + n * (n - 1) * μ ^ 2) := fun x => by
      rw [← ih, ← m1]
      calc _ = ∑ r : Fin n → X, ((π x * g x ^ 2) * ∏ j, π (r j) + 2 * (π x * g x) * ((∏ j, π (r j)) * ∑ j, g (r j))
              + π x * ((∏ j, π (r j)) * (∑ j, g (r j)) ^ 2)) :=
            Finset.sum_congr rfl fun r _ => by ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, dr, mul_one, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h1, ← Finset.mul_sum]
    push_cast; ring

end draws

section row
variable {k : ℕ}

def ru_dev (γ : Fin (k+1) → ℝ) {n : ℕ} (r : Fin n → Fin (k+1)) (l : Fin (k+1)) : ℝ :=
  (∑ j, ((if r j = l then 1 else 0) - γ l)) / n

variable {π γ : Fin (k+1) → ℝ} (hπ : π ∈ Simplex (Fin (k+1)))
include hπ

theorem ru_dev_mean {n : ℕ} (hn : 1 ≤ n) (l : Fin (k+1)) :
    ∑ r : Fin n → Fin (k+1), (∏ j, π (r j)) * ru_dev γ r l = π l - γ l := by
  have n0 : (n:ℝ) ≠ 0 := by positivity
  have h := ru_m1 hπ.2 (fun x => (if x = l then 1 else 0) - γ l) n
  unfold ru_dev
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, h, mul_div_cancel_left₀ _ n0]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.2]; simp

theorem ru_dev_sq (hγ : γ ∈ Simplex (Fin (k+1))) {n : ℕ} (hn : 1 ≤ n) :
    ∑ r : Fin n → Fin (k+1), (∏ j, π (r j)) * ∑ l, ru_dev γ r l ^ 2 ≤ ∑ l, (π l - γ l) ^ 2 + 1 / n := by
  have n0 : (0:ℝ) < n := by positivity
  have each : ∀ l, ∑ r : Fin n → Fin (k+1), (∏ j, π (r j)) * ru_dev γ r l ^ 2 ≤ (π l - γ l) ^ 2 + π l * (1 / n) := fun l => by
    have h := ru_m2 hπ.2 (fun x => (if x = l then 1 else 0) - γ l) n
    have e1 : ∑ x, π x * ((if x = l then 1 else 0) - γ l) = π l - γ l := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.2]; simp
    have e2 : ∑ x, π x * ((if x = l then (1:ℝ) else 0) - γ l) ^ 2 = (π l - γ l) ^ 2 + (π l - π l ^ 2) := by
      have : ∀ x, π x * ((if x = l then (1:ℝ) else 0) - γ l) ^ 2 = π x * (if x = l then (1:ℝ) else 0) * (1 - 2 * γ l) + π x * γ l ^ 2 := fun x => by
        split_ifs <;> ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hπ.2]; simp; ring
    unfold ru_dev
    simp_rw [div_pow, ← mul_div_assoc]
    rw [← Finset.sum_div, h, e1, e2, div_le_iff₀ (by positivity)]
    have : ((π l - γ l) ^ 2 + π l * 1 / n) * (n:ℝ) ^ 2 = n ^ 2 * (π l - γ l) ^ 2 + n * π l := by field_simp
    rw [this]
    nlinarith [mul_nonneg n0.le (sq_nonneg (π l))]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun l _ => each l).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hπ.2, one_mul]

omit hπ in

def ru_rowU (a b : ℕ) (γ : Fin (k+1) → ℝ) (i : Fin (k+1)) (r : Fin (a+b) → Fin (k+1)) : ℝ :=
  ∑ l, ru_dev γ (n := a+1) (Fin.cons i fun j => r (Fin.castAdd b j)) l * ru_dev γ (fun j => r (Fin.natAdd a j)) l

omit hπ in
theorem ru_row_split {a b : ℕ} (H : (Fin (a+1) → Fin (k+1)) → (Fin b → Fin (k+1)) → ℝ) :
    ∑ i, ∑ r : Fin (a+b) → Fin (k+1), (π i * ∏ j, π (r j)) * H (Fin.cons i fun j => r (Fin.castAdd b j)) (fun j => r (Fin.natAdd a j)) =
      ∑ r : Fin (a+1) → Fin (k+1), ∑ s : Fin b → Fin (k+1), (∏ j, π (r j)) * (∏ j, π (s j)) * H r s := by
  rw [ru_sum_cons]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ru_sum_append]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem ru_rowU_mean {a b : ℕ} (hb : 1 ≤ b) :
    ∑ i, ∑ r : Fin (a+b) → Fin (k+1), (π i * ∏ j, π (r j)) * ru_rowU a b γ i r = ∑ l, (π l - γ l) ^ 2 := by
  refine (ru_row_split (π := π) fun r s => ∑ l, ru_dev γ r l * ru_dev γ s l).trans ?_
  have : ∀ (r : Fin (a+1) → Fin (k+1)) (s : Fin b → Fin (k+1)), (∏ j, π (r j)) * (∏ j, π (s j)) * ∑ l, ru_dev γ r l * ru_dev γ s l
      = ∑ l, ((∏ j, π (r j)) * ru_dev γ r l) * ((∏ j, π (s j)) * ru_dev γ s l) := fun r s => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [this]
  have : ∀ r : Fin (a+1) → Fin (k+1), ∑ s : Fin b → Fin (k+1), ∑ l, ((∏ j, π (r j)) * ru_dev γ r l) * ((∏ j, π (s j)) * ru_dev γ s l)
      = ∑ l, ((∏ j, π (r j)) * ru_dev γ r l) * (π l - γ l) := fun r => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum, ru_dev_mean hπ hb]
  simp_rw [this]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_mul, ru_dev_mean hπ (Nat.le_add_left 1 a), pow_two]

omit hπ in
theorem ru_prod_le {A B : Type} [Fintype A] [Fintype B] {P F : A → ℝ} {Q G : B → ℝ} {H : A → B → ℝ} (hP : ∀ r, 0 ≤ P r)
    (hQ : ∀ s, 0 ≤ Q s) (h : ∀ r s, H r s ≤ F r * G s) :
    ∑ r, ∑ s, P r * Q s * H r s ≤ (∑ r, P r * F r) * ∑ s, Q s * G s := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
  refine (mul_le_mul_of_nonneg_left (h r s) (mul_nonneg (hP r) (hQ s))).trans (le_of_eq ?_)
  ring

theorem ru_rowU_sq (hγ : γ ∈ Simplex (Fin (k+1))) {a b : ℕ} (hb : 1 ≤ b) :
    ∑ i, ∑ r : Fin (a+b) → Fin (k+1), (π i * ∏ j, π (r j)) * ru_rowU a b γ i r ^ 2 ≤
      (∑ l, (π l - γ l) ^ 2 + 1 / ((a + 1 : ℕ) : ℝ)) * (∑ l, (π l - γ l) ^ 2 + 1 / (b:ℝ)) := by
  have p0 : ∀ {n : ℕ} (r : Fin n → Fin (k+1)), 0 ≤ ∏ j, π (r j) := fun r => Finset.prod_nonneg fun j _ => hπ.1 _
  have h1 := ru_dev_sq hπ hγ (n := a+1) (Nat.le_add_left 1 a)
  have h2 := ru_dev_sq hπ hγ hb
  have e := ru_row_split (π := π) (a := a) (b := b) fun r s => (∑ l, ru_dev γ r l * ru_dev γ s l) ^ 2
  have h3 := ru_prod_le (P := fun r : Fin (a+1) → Fin (k+1) => ∏ j, π (r j)) (Q := fun s : Fin b → Fin (k+1) => ∏ j, π (s j))
    (H := fun r s => (∑ l, ru_dev γ r l * ru_dev γ s l) ^ 2) (F := fun r => ∑ l, ru_dev γ r l ^ 2) (G := fun s => ∑ l, ru_dev γ s l ^ 2)
    p0 p0 fun r s => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (ru_dev γ r) (ru_dev γ s)
  have h4 : 0 ≤ ∑ s : Fin b → Fin (k+1), (∏ j, π (s j)) * ∑ l, ru_dev γ s l ^ 2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (p0 s) (Finset.sum_nonneg fun l _ => sq_nonneg _)
  have h5 : 0 ≤ ∑ l, (π l - γ l) ^ 2 + 1 / ((a + 1 : ℕ) : ℝ) :=
    add_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg _) (by positivity)
  exact (e.le.trans h3).trans (mul_le_mul h1 h2 h4 h5)

theorem ru_rowU_sq' (hγ : γ ∈ Simplex (Fin (k+1))) {m : ℕ} (hm : 1 ≤ m) {a b : ℕ} (hab : a + b = m) (h1 : a ≤ b) (h2 : b ≤ a + 1) :
    ∑ i, ∑ r : Fin (a+b) → Fin (k+1), (π i * ∏ j, π (r j)) * ru_rowU a b γ i r ^ 2 ≤ 8 * (∑ l, (π l - γ l) ^ 2 + 1 / (m:ℝ) ^ 2) := by
  have hb : 1 ≤ b := by omega
  refine (ru_rowU_sq hπ hγ hb).trans ?_
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have d0 : 0 ≤ ∑ l, (π l - γ l) ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have d2 : ∑ l, (π l - γ l) ^ 2 ≤ 2 := ru_rowSq_le hπ hγ 0
  have r1 : 1 / ((a + 1 : ℕ) : ℝ) ≤ 2 * (1 / m) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) m0]; exact_mod_cast (by omega : 1 * m ≤ 2 * (a + 1))
  have r2 : 1 / (b:ℝ) ≤ 2 * (1 / m) := by
    rw [mul_one_div, div_le_div_iff₀ b0 m0]; exact_mod_cast (by omega : 1 * m ≤ 2 * b)
  set D := ∑ l, (π l - γ l) ^ 2
  have e : 1 / (m:ℝ) ^ 2 = (1 / m) ^ 2 := by rw [div_pow, one_pow]
  have t0 : (0:ℝ) < 1 / m := by positivity
  rw [e]
  calc _ ≤ (D + 2 * (1 / m)) * (D + 2 * (1 / m)) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (D - 2 * (1 / m))]

end row

end Full
