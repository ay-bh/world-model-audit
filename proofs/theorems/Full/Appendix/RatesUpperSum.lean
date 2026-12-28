import Full.Appendix.RatesUpperRow

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree} {e : Bool → ℕ}

abbrev RowSt (n : ℕ) := (k : ℕ) → (Fin (k+1) → ℝ) → Fin (k+1) → (Fin n → Fin (k+1)) → ℝ

def ru_sumA (F : RowSt (e true)) : (T : Tree) → Tab T → Aug e T → ℝ
  | .leaf, _, _ => 0
  | .node true k f, γ, x => F k γ.1 x.1 x.2.1 + ru_sumA F (f x.1) (γ.2 x.1) x.2.2
  | .node false _ f, γ, x => ru_sumA F (f x.1) (γ.2 x.1) x.2.2

def ru_rowE {n : ℕ} (F : RowSt n) : RowFn := fun k a b _ => ∑ i, ∑ r : Fin n → Fin (k+1), (a i * ∏ j, a (r j)) * F k b i r

theorem ru_sumA_mean (F : RowSt (e true)) : ∀ (T : Tree) (p π q γ : Tab T), Rows false T p → Rows true T π → Rows false T q →
    ∑ a, augMass e T p π q a * ru_sumA F T γ a = ∑ w, mass p π w * along true (ru_rowE F) T π γ w
  | .leaf, _, _, _, _, _, _, _ => by
    change ∑ _a : Unit, (1:ℝ) * 0 = ∑ _w : Unit, (1 * 1 : ℝ) * 0; simp
  | .node true k f, p, π, q, γ, hp, hπ, hq => by
    have e1 := ru_aug_node (e := e) f hp hπ hq (fun i r => F k γ.1 i r) fun i a => ru_sumA F (f i) (γ.2 i) a
    have e2 := ru_mean_node f hp hπ (fun i => ru_rowE F k π.1 γ.1 i) fun i w => along true (ru_rowE F) (f i) (π.2 i) (γ.2 i) w
    refine e1.trans (Eq.trans ?_ e2.symm)
    congr 1
    · have h1 : ∑ i, π.1 i = 1 := (show π.1 ∈ Simplex _ from hπ.1).2
      change _ = ∑ i, π.1 i * ru_rowE F k π.1 γ.1 0
      rw [← Finset.sum_mul, h1, one_mul]; rfl
    · exact Finset.sum_congr rfl fun i _ => by rw [ru_sumA_mean F (f i) _ _ _ _ (hp.2 i) (hπ.2 i) (hq.2 i)]; rfl
  | .node false k f, p, π, q, γ, hp, hπ, hq => by
    have e1 := ru_aug_node (e := e) f hp hπ hq (fun _ _ => 0) fun i a => ru_sumA F (f i) (γ.2 i) a
    have e2 := ru_mean_node f hp hπ (fun _ => 0) fun i w => along true (ru_rowE F) (f i) (π.2 i) (γ.2 i) w
    have e3 : ∑ a : Aug e (.node false k f), augMass e _ p π q a * ru_sumA F _ γ a =
        ∑ a : Aug e (.node false k f), augMass e _ p π q a * (0 + ru_sumA F (f a.1) (γ.2 a.1) a.2.2) :=
      Finset.sum_congr rfl fun a _ => by rw [zero_add]; rfl
    have e4 : ∑ w : Path (.node false k f), mass p π w * along true (ru_rowE F) _ π γ w =
        ∑ w : Path (.node false k f), mass p π w * (0 + along true (ru_rowE F) (f w.1) (π.2 w.1) (γ.2 w.1) w.2) :=
      Finset.sum_congr rfl fun w _ => rfl
    refine e3.trans (e1.trans (Eq.trans ?_ (e2.symm.trans e4.symm)))
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun i _ => by rw [ru_sumA_mean F (f i) _ _ _ _ (hp.2 i) (hπ.2 i) (hq.2 i)]; rfl

theorem ru_sq_step {a A B : ℝ} {n : ℕ} (h : A ^ 2 ≤ n * B) (B0 : 0 ≤ B) : (a + A) ^ 2 ≤ ((1 + n : ℕ) : ℝ) * (a ^ 2 + B) := by
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have h2 : 2 * a * A ≤ n * a ^ 2 + B := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (2 * a * A) ^ 2 = 4 * a ^ 2 * A ^ 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * a ^ 2 by positivity)
    nlinarith [sq_nonneg (n * a ^ 2 - B)]
  push_cast; nlinarith

theorem ru_sumA_sq (F : RowSt (e true)) : ∀ (T : Tree) (γ : Tab T) (a : Aug e T),
    0 ≤ ru_sumA (fun k g i r => F k g i r ^ 2) T γ a ∧
    ru_sumA F T γ a ^ 2 ≤ visits true T (Aug.run T a) * ru_sumA (fun k g i r => F k g i r ^ 2) T γ a
  | .leaf, _, _ => by change 0 ≤ (0:ℝ) ∧ (0:ℝ) ^ 2 ≤ ((0:ℕ):ℝ) * 0; simp
  | .node true k f, γ, ⟨i, r, a⟩ => by
    obtain ⟨h0, h1⟩ := ru_sumA_sq F (f i) (γ.2 i) a
    exact ⟨add_nonneg (sq_nonneg _) h0, ru_sq_step h1 h0⟩
  | .node false k f, γ, ⟨i, r, a⟩ => by
    obtain ⟨h0, h1⟩ := ru_sumA_sq F (f i) (γ.2 i) a
    refine ⟨h0, ?_⟩
    have e : visits true (.node false k f) (Aug.run (.node false k f) (⟨i, r, a⟩ : Aug e (.node false k f))) = visits true (f i) (Aug.run (f i) a) := by
      change 0 + _ = _; rw [zero_add]; rfl
    rw [e]; exact h1

theorem ru_along_congr {g h : RowFn} (gh : ∀ k a b i, a ∈ Simplex (Fin (k+1)) → b ∈ Simplex (Fin (k+1)) → g k a b i = h k a b i)
    (T : Tree) (t u : Tab T) (ht : Rows true T t) (hu : Rows true T u) (w : Path T) : along true g T t u w = along true h T t u w :=
  le_antisymm (ru_along_mono (fun k a b i ha hb => (gh k a b i ha hb).le) T t u ht hu w)
    (ru_along_mono (fun k a b i ha hb => (gh k a b i ha hb).ge) T t u ht hu w)

def ru_Uacts (a b : ℕ) (T : Tree) (γ : Tab T) (x : Aug (acts (a+b)) T) : ℝ :=
  ru_sumA (e := acts (a+b)) (fun _ g i r => ru_rowU a b g i r) T γ x

variable {p π q γ : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (hq : Rows false T q) (hγ : Rows true T γ)
include hp hπ hq hγ

theorem ru_Uacts_mean {a b : ℕ} (hb : 1 ≤ b) :
    ∑ x, augMass (acts (a+b)) T p π q x * ru_Uacts a b T γ x = ∑ w, mass p π w * along true rowSq T π γ w := by
  refine (ru_sumA_mean (e := acts (a+b)) _ T p π q γ hp hπ hq).trans (Finset.sum_congr rfl fun w _ => ?_)
  congr 1
  exact ru_along_congr (fun k t u i ht _ => ru_rowU_mean ht hb) T π γ hπ hγ w

theorem ru_Uacts_sq {H : ℕ} (hH : ∀ w, visits true T w ≤ H) (H1 : 1 ≤ H) {m : ℕ} (hm : 1 ≤ m) {a b : ℕ} (hab : a + b = m) (h1 : a ≤ b) (h2 : b ≤ a + 1) :
    ∑ x, augMass (acts (a+b)) T p π q x * ru_Uacts a b T γ x ^ 2 ≤
      8 * (H:ℝ) ^ 2 * (∑ w, mass p π w * along true rowSq T π γ w + 1 / (m:ℝ) ^ 2) := by
  have HR : (1:ℝ) ≤ H := by exact_mod_cast H1
  have M0 := fun w => mass_nonneg hp hπ w
  have M1 := mass_sum T p π hp hπ
  let G : RowSt (a+b) := fun _ g i r => ru_rowU a b g i r ^ 2
  have s1 : ∑ x, augMass (acts (a+b)) T p π q x * ru_Uacts a b T γ x ^ 2 ≤
      ∑ x, H * (augMass (acts (a+b)) T p π q x * ru_sumA (e := acts (a+b)) G T γ x) := Finset.sum_le_sum fun x _ => by
    have n0 := augMass_nonneg T p π q hp hπ hq x
    obtain ⟨g0, g1⟩ := ru_sumA_sq (e := acts (a+b)) (fun _ g i r => ru_rowU a b g i r) T γ x
    have g2 : (visits true T (Aug.run T x) : ℝ) ≤ H := by exact_mod_cast hH _
    have := mul_le_mul_of_nonneg_left (g1.trans (mul_le_mul_of_nonneg_right g2 g0)) n0
    refine this.trans (le_of_eq ?_)
    change _ * (_ * ru_sumA (e := acts (a+b)) G T γ x) = _
    ring
  have s2 := ru_sumA_mean (e := acts (a+b)) G T p π q γ hp hπ hq
  have s3 : ∀ w, along true (ru_rowE G) T π γ w ≤ 8 * (along true rowSq T π γ w + 1 / (m:ℝ) ^ 2 * H) := fun w => by
    have r1 := ru_along_mono (h := fun k t u i => 8 * (rowSq k t u i + 1 / (m:ℝ) ^ 2)) (fun k t u i ht hu => ru_rowU_sq' ht hu hm hab h1 h2) T π γ hπ hγ w
    refine r1.trans ?_
    rw [ru_along_smul 8 (fun k t u i => rowSq k t u i + 1 / (m:ℝ) ^ 2), ru_along_add rowSq (fun _ _ _ _ => 1 / (m:ℝ) ^ 2), ru_along_const]
    have : (visits true T w : ℝ) ≤ H := by exact_mod_cast hH _
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 / (m:ℝ) ^ 2 by positivity)
    linarith
  have D0 : 0 ≤ ∑ w, mass p π w * along true rowSq T π γ w := Finset.sum_nonneg fun w _ =>
    mul_nonneg (M0 w) (ru_along_nonneg (fun k _ _ i _ _ => ru_rowSq_nonneg _ _ i) T π γ hπ hγ w)
  have s4 : ∑ w, mass p π w * along true (ru_rowE G) T π γ w ≤ 8 * (∑ w, mass p π w * along true rowSq T π γ w + 1 / (m:ℝ) ^ 2 * H) := by
    refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (s3 w) (M0 w)).trans (le_of_eq ?_)
    calc _ = ∑ w, (8 * (mass p π w * along true rowSq T π γ w) + 8 * (1 / (m:ℝ) ^ 2 * H) * mass p π w) := Finset.sum_congr rfl fun w _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, M1]; ring
  rw [← Finset.mul_sum, s2] at s1
  refine s1.trans ((mul_le_mul_of_nonneg_left s4 (by linarith)).trans ?_)
  set D := ∑ w, mass p π w * along true rowSq T π γ w
  have t0 : 0 ≤ 1 / (m:ℝ) ^ 2 := by positivity
  nlinarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ H by linarith) (show (0:ℝ) ≤ H - 1 by linarith)) D0]

end Full
