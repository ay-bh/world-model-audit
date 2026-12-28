import Full.Appendix.RatesUpperBase
import Full.Appendix.RatesUpperRow
import Full.Appendix.RatesUpperProp2

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

theorem ru_path_err : ∀ (T : Tree) (p' π' p π : Tab T), Rows false T p' → Rows true T π' → Rows false T p → Rows true T π →
    ∀ a' a : ℝ, 0 ≤ a' → 0 ≤ a → a' * ∑ w, mass p' π' w * along true rowTV T π' π w ≤ dep T * ∑ w, |a' * mass p' π' w - a * mass p π w|
  | .leaf, _, _, _, _, _, _, _, _, a', a, _, _ => by
    change a' * ∑ _w : Unit, (1 * 1 : ℝ) * 0 ≤ ((0:ℕ):ℝ) * _; simp
  | .node c k f, p', π', p, π, hp', hπ', hp, hπ, a', a, a0', a0 => by
    have s' := ru_s_mem hp' hπ'
    have s := ru_s_mem hp hπ
    set r' := ru_s c p'.1 π'.1 with hr'
    set r := ru_s c p.1 π.1 with hr
    have e2 := ru_mean_node f hp' hπ' (fun i => if c = true then rowTV k π'.1 π.1 i else 0) fun i w => along true rowTV (f i) (π'.2 i) (π.2 i) w
    have eS : ∑ w : Path (.node c k f), |a' * mass p' π' w - a * mass p π w| =
        ∑ i, ∑ w, |a' * r' i * mass (p'.2 i) (π'.2 i) w - a * r i * mass (p.2 i) (π.2 i) w| := by
      rw [sum_path]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
      rw [mass_node, mass_node, ← mul_assoc, ← mul_assoc]; rfl
    set S := ∑ w : Path (.node c k f), |a' * mass p' π' w - a * mass p π w| with hS
    have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let Si : Fin (k+1) → ℝ := fun i => ∑ w, |a' * r' i * mass (p'.2 i) (π'.2 i) w - a * r i * mass (p.2 i) (π.2 i) w|
    have Si0 : ∀ i, 0 ≤ Si i := fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have eS' : S = ∑ i, Si i := eS
    have rest : ∑ i, a' * r' i * ∑ w, mass (p'.2 i) (π'.2 i) w * along true rowTV (f i) (π'.2 i) (π.2 i) w ≤ (∑ i, dep (f i) : ℕ) * S := by
      rw [eS', Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (ru_path_err (f i) _ _ (p.2 i) (π.2 i) (hp'.2 i) (hπ'.2 i) (hp.2 i) (hπ.2 i) (a' * r' i) (a * r i) (mul_nonneg a0' (s'.1 i)) (mul_nonneg a0 (s.1 i))).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Si0 i)
      exact_mod_cast Finset.single_le_sum (fun i _ => Nat.zero_le (dep (f i))) (Finset.mem_univ i)
    have first : a' * ∑ i, r' i * (if c = true then rowTV k π'.1 π.1 i else 0) ≤ S := by
      cases c
      · simpa using S0
      · simp only [ite_true]
        have e1 : ∑ i, r' i * rowTV k π'.1 π.1 i = rowTV k r' r 0 := by
          change ∑ i, r' i * rowTV k r' r 0 = _
          rw [← Finset.sum_mul, s'.2, one_mul]
        rw [e1]
        have b1 : ∑ i, |a' * r' i - a * r i| ≤ S := by
          rw [eS']
          refine Finset.sum_le_sum fun i _ => ?_
          have : a' * r' i - a * r i = ∑ w, (a' * r' i * mass (p'.2 i) (π'.2 i) w - a * r i * mass (p.2 i) (π.2 i) w) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mass_sum _ _ _ (hp'.2 i) (hπ'.2 i), mass_sum _ _ _ (hp.2 i) (hπ.2 i),
              mul_one, mul_one]
          rw [this]; exact Finset.abs_sum_le_sum_abs _ _
        have b2 : |a' - a| ≤ ∑ i, |a' * r' i - a * r i| := by
          have : a' - a = ∑ i, (a' * r' i - a * r i) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s'.2, s.2, mul_one, mul_one]
          rw [this]; exact Finset.abs_sum_le_sum_abs _ _
        have b3 : ∑ i, a' * |r' i - r i| ≤ ∑ i, (|a' * r' i - a * r i| + r i * |a' - a|) := Finset.sum_le_sum fun i _ => by
          have h1 : a' * |r' i - r i| = |a' * (r' i - r i)| := by rw [abs_mul, abs_of_nonneg a0']
          have h2 : r i * |a' - a| = |r i * (a' - a)| := by rw [abs_mul, abs_of_nonneg (s.1 i)]
          have h3 : a' * (r' i - r i) = (a' * r' i - a * r i) - r i * (a' - a) := by ring
          rw [h1, h2, h3]; exact abs_sub _ _
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, s.2, one_mul, ← Finset.mul_sum] at b3
        unfold rowTV; linarith
    have tot : a' * ∑ w : Path (.node c k f), mass p' π' w * along true rowTV _ π' π w =
        a' * ∑ i, r' i * (if c = true then rowTV k π'.1 π.1 i else 0) +
          ∑ i, a' * r' i * ∑ w, mass (p'.2 i) (π'.2 i) w * along true rowTV (f i) (π'.2 i) (π.2 i) w := by
      refine (congrArg (a' * ·) e2).trans ?_
      rw [mul_add, Finset.mul_sum (s := Finset.univ) (f := fun i => (if c = true then π'.1 i else p'.1 i) * ∑ w, _)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [tot]
    have ed : ((dep (.node c k f) : ℕ) : ℝ) = 1 + (∑ i, dep (f i) : ℕ) := by
      change ((1 + ∑ i, dep (f i) : ℕ) : ℝ) = _; push_cast; ring
    rw [ed, add_mul, one_mul]
    exact add_le_add first rest

theorem ru_first_two {X : Type} [Fintype X] [DecidableEq X] {m : X → ℝ} (h1 : ∑ x, m x = 1) (b : ℕ) (g : X → X → ℝ) :
    ∑ w : Fin (b+2) → X, (∏ j, m (w j)) * g (w 0) (w 1) = ∑ u, ∑ v, m u * m v * g u v := by
  have dr := ru_draws h1 b
  rw [ru_sum_cons]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ru_sum_cons]
  refine Finset.sum_congr rfl fun v _ => ?_
  calc _ = ∑ r : Fin b → X, (∏ j, m (r j)) * (m u * m v * g u v) := Finset.sum_congr rfl fun r _ => by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        change (m u * (m v * ∏ j, m (r j))) * g u v = _
        ring
    _ = _ := by rw [← Finset.sum_mul, dr, one_mul]

def ru_rw : (T : Tree) → Tab T → Run1 T → ℝ
  | .leaf, _, _ => 1
  | .node true _ f, q, a => ru_rw (f a.1) (q.2 a.1) a.2.2
  | .node false _ f, q, a => q.1 (a.2.1 (0 : Fin 1)) * ru_rw (f a.1) (q.2 a.1) a.2.2

theorem ru_aug_rw : ∀ (T : Tree) (p π q : Tab T) (a : Run1 T), augMass (reps 1) T p π q a = mass p π (Aug.run T a) * ru_rw T q a
  | .leaf, _, _, _, _ => by change (1:ℝ) = 1 * 1 * 1; norm_num
  | .node true k f, p, π, q, ⟨i, r, a⟩ => by
    have ih := ru_aug_rw (f i) (p.2 i) (π.2 i) (q.2 i) a
    have e : mass p π (Aug.run (.node true k f) (⟨i, r, a⟩ : Run1 (.node true k f))) = π.1 i * mass (p.2 i) (π.2 i) (Aug.run (f i) a) :=
      mass_node f p π i _
    rw [e]
    change π.1 i * (∏ j : Fin 0, π.1 (r j)) * augMass (reps 1) (f i) _ _ _ a = _ * ru_rw (f i) (q.2 i) a
    rw [ih, Fin.prod_univ_zero]; ring
  | .node false k f, p, π, q, ⟨i, r, a⟩ => by
    have ih := ru_aug_rw (f i) (p.2 i) (π.2 i) (q.2 i) a
    have e : mass p π (Aug.run (.node false k f) (⟨i, r, a⟩ : Run1 (.node false k f))) = p.1 i * mass (p.2 i) (π.2 i) (Aug.run (f i) a) :=
      mass_node f p π i _
    rw [e]
    change p.1 i * (∏ j : Fin 1, q.1 (r j)) * augMass (reps 1) (f i) _ _ _ a = _ * (q.1 (r (0 : Fin 1)) * ru_rw (f i) (q.2 i) a)
    rw [ih, Fin.prod_univ_one]; ring

theorem ru_two_runs (T : Tree) {p q π : Tab T} (hp : Rows false T p) (hq : Rows false T q) (hπ : Rows true T π) :
    ∃ g : Path T → Path T → ℝ, (∑ u, ∑ v, mass p π u * mass p π v * g u v = ftv (mass p π) (mass q π)) ∧
      ∀ p' π' : Tab T, Rows false T p' → Rows true T π' →
        ∑ u, ∑ v, mass p' π' u * mass p' π' v * g u v ≤ ftv (mass p' π') (mass q π') := by
  classical
  obtain ⟨G, h1, h2⟩ := proposition2 T p q π hp hq hπ
  have L : ∀ (m : Path T → ℝ) (h : Run1 T → ℝ), ∑ u, m u * (∑ a, if Aug.run T a = u then h a else 0) = ∑ a, m (Aug.run T a) * h a := by
    intro m h
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  let g : Path T → Path T → ℝ := fun u v => ∑ a, if Aug.run T a = u then
    ru_rw T q a * (∑ b, if Aug.run T b = v then ru_rw T q b * G a b else 0) else 0
  have key : ∀ p' π' : Tab T, ∑ u, ∑ v, mass p' π' u * mass p' π' v * g u v =
      ∑ a, ∑ b, augMass (reps 1) T p' π' q a * augMass (reps 1) T p' π' q b * G a b := by
    intro p' π'
    rw [Finset.sum_comm]
    have e1 : ∀ v, ∑ u, mass p' π' u * mass p' π' v * g u v = mass p' π' v * ∑ a, mass p' π' (Aug.run T a) *
        (ru_rw T q a * (∑ b, if Aug.run T b = v then ru_rw T q b * G a b else 0)) := fun v => by
      rw [← L, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by simp only [g]; ring
    simp_rw [e1, Finset.mul_sum (s := (Finset.univ : Finset (Run1 T)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e2 := L (mass p' π') fun b => ru_rw T q b * G a b
    have e3 : ∀ v, mass p' π' v * (mass p' π' (Aug.run T a) * ∑ b, ru_rw T q a * (if Aug.run T b = v then ru_rw T q b * G a b else 0)) =
        mass p' π' (Aug.run T a) * ru_rw T q a * (mass p' π' v * ∑ b, if Aug.run T b = v then ru_rw T q b * G a b else 0) := fun v => by
      rw [← Finset.mul_sum]; ring
    have e4 : ∀ v, ∑ b, mass p' π' v * (mass p' π' (Aug.run T a) * (ru_rw T q a * (if Aug.run T b = v then ru_rw T q b * G a b else 0))) =
        mass p' π' (Aug.run T a) * ru_rw T q a * (mass p' π' v * ∑ b, if Aug.run T b = v then ru_rw T q b * G a b else 0) := fun v => by
      rw [← e3 v, Finset.mul_sum, Finset.mul_sum]
    simp only [e4]
    rw [← Finset.mul_sum, e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ru_aug_rw, ru_aug_rw]; ring
  refine ⟨g, (key p π).trans h1, fun p' π' hp' hπ' => (key p' π').le.trans (h2 p' q π' hp' hq hπ')⟩

end Full
