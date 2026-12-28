import Smooth

namespace Credit.Smooth
noncomputable section
open Finset Credit.Many Credit.Budget
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}

theorem distinct_labels (P : I → Prob J) (x : Fin n → I)
    (hx : Function.Injective x) (f : Fin n → J → ℝ) :
    (joint P).mean (fun a => ∏ j, f j (a (x j))) =
    ∏ j, (P (x j)).mean (f j) := by
  let k (i : I) (v : J) := ∏ j, if x j = i then f j v else 1
  have prodEq (a : I → J) : (∏ i, k i (a i)) = ∏ j, f j (a (x j)) := by
    unfold k
    rw [Finset.prod_comm]
    simp
  have one (i : I) : (P i).mean (k i) =
      ∏ j, if x j = i then (P i).mean (f j) else 1 := by
    by_cases h : i ∈ Set.range x
    · obtain ⟨j,rfl⟩ := h
      have eq : k (x j) = f j := by
        funext v
        simp [k,hx.eq_iff]
      rw [eq]
      simp [hx.eq_iff]
    · have z (j : Fin n) : x j ≠ i := fun e => h ⟨j,e⟩
      have eq : k i = fun _ => 1 := by funext v; simp [k,z]
      simp [eq,z,Prob.const]
  have h := factorization P k
  simp_rw [prodEq,one] at h
  rw [Finset.prod_comm] at h
  simpa using h

theorem transfer [Nonempty I] (g h : (Fin n → I) → ℝ) {a : ℝ}
    (hg : ∀ x, g x ≤ 1) (hh : ∀ x, 0 ≤ h x)
    (he : ∀ x, Function.Injective x → g x = h x)
    (ha : ((Prob.uniform I).iid n).mean h ≤ a) :
    ((Prob.uniform I).iid n).mean g ≤ a + (n.choose 2:ℝ) / Fintype.card I := by
  have aux (x : Fin n → I) : g x ≤ h x + clash x := by
    by_cases d : Function.Injective x
    · simp [he x d,clash,d]
    · rw [show clash x = 1 by simp [clash,d]]
      linarith [hh x,hg x]
  have hk := birthday (Prob.uniform I) n
  rw [uniform_concentration,← mul_div_assoc,mul_one] at hk
  refine le_trans (((Prob.uniform I).iid n).mono aux) ?_
  rw [Prob.mean_add]
  exact add_le_add ha hk

theorem loss_margin {r b c u v : ℝ}
    (hr : 1-70/512 ≤ r) (hb : b ≤ 53/10000) (hc : c ≤ 654/100000)
    (hu : u ≤ 43/10000) (hv : v ≤ 129/10000) :
    11/40 < 1/5+r/10-21/20*c-u ∧ 628/10000 < r/10-2*b-v := by
  constructor <;> linarith

theorem deficit : (96:ℝ)/512*(2/3 + 1/16) = 70/512 := by norm_num

theorem square_lip {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    |x^2-y^2| ≤ 2*|x-y| := by
  rw [show x^2-y^2 = (x+y)*(x-y) by ring,abs_mul,abs_of_nonneg (add_nonneg hx hy)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem signed_gap (x y a b : ℝ) (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x-y| ≤ a+b := by
  rw [abs_le]
  rw [abs_le] at hx hy
  constructor <;> linarith

end
end Credit.Smooth
#print axioms Credit.Smooth.distinct_labels
#print axioms Credit.Smooth.transfer
#print axioms Credit.Smooth.loss_margin
#print axioms Credit.Smooth.deficit
#print axioms Credit.Smooth.square_lip
#print axioms Credit.Smooth.signed_gap
