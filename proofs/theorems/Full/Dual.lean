import Full.Order
import Mathlib.Topology.Sion

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

def Cube (J : Type*) : Set (J → ℝ) := Set.univ.pi fun _ => Set.Icc (0:ℝ) 1

theorem cube_compact (J : Type*) : IsCompact (Cube J) := isCompact_univ_pi fun _ => isCompact_Icc
theorem cube_convex (J : Type*) : Convex ℝ (Cube J) := convex_pi fun _ _ => convex_Icc 0 1
theorem cube_nonempty (J : Type*) : (Cube J).Nonempty := ⟨fun _ => 0, fun _ _ => by simp⟩
theorem mem_cube {J : Type*} {v : J → ℝ} (h : v ∈ Cube J) (j : J) : v j ∈ Set.Icc (0:ℝ) 1 := h j trivial

theorem minimax {I J : Type*} [Finite I] [Finite J] {X : Set (I → ℝ)} {Y : Set (J → ℝ)}
    (nX : X.Nonempty) (cX : Convex ℝ X) (kX : IsCompact X) (nY : Y.Nonempty) (cY : Convex ℝ Y)
    (kY : IsCompact Y) {f : (I → ℝ) → (J → ℝ) → ℝ} (cont : Continuous fun y : (I → ℝ) × (J → ℝ) => f y.1 y.2)
    (affX : ∀ y x x' (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → f (a • x + b • x') y = a * f x y + b * f x' y)
    (affY : ∀ x y y' (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → f x (a • y + b • y') = a * f x y + b * f x y') :
    ∃ x₀ ∈ X, ∃ y₀ ∈ Y, ∀ x ∈ X, ∀ y ∈ Y, f x₀ y ≤ f x y₀ := by
  refine Sion.exists_isSaddlePointOn nX cX kX (fun y _ => ?_) (fun y _ => ?_) cY nY kY (fun x _ => ?_) fun x _ => ?_
  · exact (cont.comp (continuous_id.prodMk continuous_const)).lowerSemicontinuous.lowerSemicontinuousOn _
  · refine ConvexOn.quasiconvexOn ⟨cX, fun x _ x' _ a b ha hb hab => ?_⟩
    change f (a • x + b • x') y ≤ a * f x y + b * f x' y
    rw [affX y x x' a b ha hb hab]
  · exact (cont.comp (continuous_const.prodMk continuous_id)).upperSemicontinuous.upperSemicontinuousOn _
  · refine ConcaveOn.quasiconcaveOn ⟨cY, fun y _ y' _ a b ha hb hab => ?_⟩
    change a * f x y + b * f x y' ≤ f x (a • y + b • y')
    rw [affY x y y' a b ha hb hab]

theorem facs_compact (T : Tree) : IsCompact (Facs T) := by
  have : Facs T = (fun t => fac true T t) '' {t : Tab T | Rows true T t} := by
    ext d; constructor
    · rintro ⟨π, h, rfl⟩; exact ⟨π, h, rfl⟩
    · rintro ⟨π, h, rfl⟩; exact ⟨π, h, rfl⟩
  rw [this]
  exact (rows_compact true T).image (continuous_pi fun w => fac_cont true T w)

theorem facs_nonempty (T : Tree) : (Facs T).Nonempty := ⟨_, pure T (instNonemptyStrat T).some, pure_rows T _, rfl⟩

def price (a v : Path T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun t : Strat T => ∑ w, a w * ind T t w * v w

theorem price_ge (a v : Path T → ℝ) (t : Strat T) : ∑ w, a w * ind T t w * v w ≤ price a v :=
  Finset.le_sup' (fun t : Strat T => ∑ w, a w * ind T t w * v w) (Finset.mem_univ t)

theorem price_ctrl (a v : Path T → ℝ) {ρ : Tab T} (hρ : Rows true T ρ) :
    ∑ w, a w * fac true T ρ w * v w ≤ price a v := by
  have e : ∑ w, a w * fac true T ρ w * v w = ∑ t, wt T ρ t * ∑ w, a w * ind T t w * v w := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← wt_fac T ρ hρ w, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e]
  calc _ ≤ ∑ t, wt T ρ t * price a v := Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (price_ge a v t) (wt_nonneg T ρ hρ t)
    _ = price a v := by rw [← Finset.sum_mul, wt_sum T ρ hρ, one_mul]

theorem test_le_ftv {Ω : Type*} [Fintype Ω] (z y : Ω → ℝ) {v : Ω → ℝ} (hv : v ∈ Cube Ω) :
    ∑ w, (z w - y w) * v w ≤ ftv z y := by
  refine Finset.sum_le_sum fun w _ => ?_
  obtain ⟨h0, h1⟩ := mem_cube hv w
  exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) h0).trans (mul_le_of_le_one_right (le_max_right _ _) h1)

theorem ftv_test {Ω : Type*} [Fintype Ω] (z y : Ω → ℝ) :
    ∃ v ∈ Cube Ω, ∑ w, (z w - y w) * v w = ftv z y := by
  classical
  refine ⟨fun w => if y w ≤ z w then 1 else 0, fun w _ => by beta_reduce; split_ifs <;> simp, ?_⟩
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : y w ≤ z w
  · simp [h]
  · simp [h, (not_le.1 h).le]

theorem projv_dual (z a : Path T → ℝ) : ∃ v ∈ Cube (Path T), ∑ w, z w * v w - price a v = projv z a := by
  have dual := minimax (facs_nonempty T) (facs_convex T) (facs_compact T) (cube_nonempty (Path T))
    (cube_convex _) (cube_compact _) (f := fun d v => ∑ w, (z w - a w * d w) * v w) (by fun_prop)
    (fun v d d' s t hs ht hst => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : z w * v w = (s + t) * (z w * v w) := by rw [hst, one_mul]
      linear_combination this)
    (fun d v v' s t hs ht hst => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨d, ⟨ρ, hρ, rfl⟩, v, hv, h⟩ := dual
  refine ⟨v, hv, le_antisymm ?_ ?_⟩
  · refine le_projv z a fun t ht => ?_
    refine le_trans ?_ (test_le_ftv z (fun w => a w * fac true T t w) hv)
    have := price_ctrl a v ht
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]; linarith
  · obtain ⟨v', hv', e⟩ := ftv_test z fun w => a w * fac true T ρ w
    refine (projv_le z a hρ).trans ?_
    rw [← e]
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Strat T))
      fun t : Strat T => ∑ w, a w * ind T t w * v w
    refine (h (ind T t) ⟨pure T t, pure_rows T t, rfl⟩ v' hv').trans (le_of_eq ?_)
    unfold price
    rw [ht, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring

def netv (a : Path T → ℝ) (v : Path T × Strat T → ℝ) (w : Path T) (t : Strat T) : ℝ :=
  v (w, t) - ∑ w', a w' * ind T t w' * v (w', t)

theorem cons_nonempty (w : Path T) : (Finset.univ.filter fun t : Strat T => ind T t w = 1).Nonempty := by
  obtain ⟨t, h⟩ := exists_consistent T w
  exact ⟨t, by simpa using h⟩

def score (a : Path T → ℝ) (v : Path T × Strat T → ℝ) (w : Path T) : ℝ :=
  (Finset.univ.filter fun t : Strat T => ind T t w = 1).inf' (cons_nonempty w) (netv a v w)

theorem alloc_convex (T : Tree) : Convex ℝ (Alloc T) := by
  intro θ h θ' h' a b ha hb hab w
  refine ⟨fun t => add_nonneg (mul_nonneg ha ((h w).1 t)) (mul_nonneg hb ((h' w).1 t)), ?_, fun t ht => ?_⟩
  · change ∑ t, (a * θ w t + b * θ' w t) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (h w).2.1, (h' w).2.1]; linarith
  · change a * θ w t + b * θ' w t = 0
    rw [(h w).2.2 t ht, (h' w).2.2 t ht]; ring

theorem score_le_alloc {z a : Path T → ℝ} (hz : ∀ w, 0 ≤ z w) {v : Path T × Strat T → ℝ}
    {θ : Path T → Strat T → ℝ} (hθ : θ ∈ Alloc T) :
    ∑ w, z w * score a v w ≤ ∑ t, ∑ w, (z w * θ w t - bal z θ t * (a w * ind T t w)) * v (w, t) := by
  have e : ∑ t, ∑ w, (z w * θ w t - bal z θ t * (a w * ind T t w)) * v (w, t)
      = ∑ w, z w * ∑ t, θ w t * netv a v w t := by
    have h1 : ∀ t, ∑ w, (z w * θ w t - bal z θ t * (a w * ind T t w)) * v (w, t)
        = ∑ w, z w * (θ w t * netv a v w t) := by
      intro t
      have : ∑ w, (z w * θ w t - bal z θ t * (a w * ind T t w)) * v (w, t)
          = ∑ w, z w * θ w t * v (w, t) - bal z θ t * ∑ w', a w' * ind T t w' * v (w', t) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [this]
      unfold bal
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by unfold netv; ring
    simp_rw [h1, Finset.mul_sum]
    exact Finset.sum_comm
  rw [e]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hz w)
  calc score a v w = ∑ t, θ w t * score a v w := by rw [← Finset.sum_mul, (hθ w).2.1, one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun t _ => ?_
        rcases pure_fac T t w with h | h
        · rw [(hθ w).2.2 t h, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ ((hθ w).1 t)
          exact Finset.inf'_le _ (by simpa using h)

theorem score_valid {q : Tab T} {z : Path T → ℝ} (hz : ∀ w, 0 ≤ z w) (h1 : ∑ w, z w = 1)
    {v : Path T × Strat T → ℝ} (hv : v ∈ Cube (Path T × Strat T)) :
    ∑ w, z w * score (fac false T q) v w ≤ envelope q z := by
  rw [envelope_eq hz h1]
  refine le_csInf ((alloc_nonempty T).image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  refine (score_le_alloc hz hθ).trans ?_
  exact Finset.sum_le_sum fun t _ => test_le_ftv (fun w => z w * θ w t)
    (fun w => bal z θ t * (fac false T q w * ind T t w)) (v := fun w => v (w, t)) fun w _ => hv (w, t) trivial

theorem envelope_dual {q : Tab T} {z : Path T → ℝ} (hz : ∀ w, 0 ≤ z w) (h1 : ∑ w, z w = 1) :
    ∃ v ∈ Cube (Path T × Strat T), envelope q z ≤ ∑ w, z w * score (fac false T q) v w := by
  classical
  set a := fac false T q
  let cur : (Path T × Strat T → ℝ) → Path T → Strat T → ℝ := fun θ w t => θ (w, t)
  let X : Set (Path T × Strat T → ℝ) := {θ | cur θ ∈ Alloc T}
  let unc : (Path T → Strat T → ℝ) → (Path T × Strat T → ℝ) := fun θ y => θ y.1 y.2
  have eX : X = unc '' Alloc T := by
    ext θ; constructor
    · intro h; exact ⟨cur θ, h, rfl⟩
    · rintro ⟨θ', h, rfl⟩; exact h
  have kX : IsCompact X := by rw [eX]; exact (alloc_compact T).image (by fun_prop)
  have cX : Convex ℝ X := fun θ h θ' h' s t hs ht hst => alloc_convex T h h' hs ht hst
  have nX : X.Nonempty := by rw [eX]; exact (alloc_nonempty T).image _
  let f : (Path T × Strat T → ℝ) → (Path T × Strat T → ℝ) → ℝ := fun θ v =>
    ∑ t, ∑ w, (z w * θ (w, t) - (∑ w', z w' * θ (w', t)) * (a w * ind T t w)) * v (w, t)
  have dual := minimax nX cX kX (cube_nonempty _) (cube_convex _) (cube_compact _) (f := f) (by fun_prop)
    (fun v θ θ' s t hs ht hst => by
      simp only [f]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have : ∑ w', z w' * (s • θ + t • θ') (w', r)
          = s * ∑ w', z w' * θ (w', r) + t * ∑ w', z w' * θ' (w', r) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (fun θ v v' s t hs ht hst => by
      simp only [f]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨θ₀, hθ₀, v, hv, h⟩ := dual
  refine ⟨v, hv, ?_⟩

  have ch : ∀ w, ∃ t, ind T t w = 1 ∧ score a v w = netv a v w t := fun w => by
    obtain ⟨t, ht, e⟩ := Finset.exists_mem_eq_inf' (cons_nonempty w) (netv a v w)
    exact ⟨t, by simpa using ht, e⟩
  choose τ hτ eτ using ch
  let θ₁ : Path T → Strat T → ℝ := fun w => Pi.single (τ w) 1
  have hθ₁ : θ₁ ∈ Alloc T := fun w => ⟨(single_simplex (τ w)).1, (single_simplex (τ w)).2, fun s hs => by
    by_cases h : s = τ w
    · subst h; exact absurd ((hτ w).symm.trans hs) one_ne_zero
    · simp [θ₁, h]⟩
  have v₁ : f (unc θ₁) v = ∑ w, z w * score a v w := by
    have e1 : ∀ t, ∑ w, (z w * θ₁ w t - (∑ w', z w' * θ₁ w' t) * (a w * ind T t w)) * v (w, t)
        = ∑ w, z w * (θ₁ w t * netv a v w t) := by
      intro t
      have : ∑ w, (z w * θ₁ w t - (∑ w', z w' * θ₁ w' t) * (a w * ind T t w)) * v (w, t)
          = ∑ w, z w * θ₁ w t * v (w, t) - (∑ w', z w' * θ₁ w' t) * ∑ w', a w' * ind T t w' * v (w', t) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [this, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by unfold netv; ring
    change ∑ t, ∑ w, (z w * θ₁ w t - (∑ w', z w' * θ₁ w' t) * (a w * ind T t w)) * v (w, t) = _
    simp_rw [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum, eτ w, Finset.sum_eq_single (τ w)]
    · simp [θ₁]
    · intro t _ ht; simp [θ₁, ht]
    · intro h; exact absurd (Finset.mem_univ _) h

  let v' : Path T × Strat T → ℝ := fun y =>
    if bal z (cur θ₀) y.2 * (a y.1 * ind T y.2 y.1) ≤ z y.1 * θ₀ y then 1 else 0
  have hv' : v' ∈ Cube (Path T × Strat T) := fun y _ => by simp only [v']; split_ifs <;> simp
  have c0 : f θ₀ v' = allocCost z a (cur θ₀) := by
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => ?_
    change (z w * θ₀ (w, t) - bal z (cur θ₀) t * (a w * ind T t w)) *
      (if bal z (cur θ₀) t * (a w * ind T t w) ≤ z w * θ₀ (w, t) then 1 else 0)
      = max (z w * θ₀ (w, t) - bal z (cur θ₀) t * (a w * ind T t w)) 0
    split_ifs with hc
    · rw [mul_one, max_eq_left (sub_nonneg.2 hc)]
    · rw [mul_zero, max_eq_right (by linarith)]
  rw [envelope_eq hz h1, ← v₁]
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨cur θ₀, hθ₀, rfl⟩) ?_
  · rintro _ ⟨θ, _, rfl⟩; exact allocCost_nonneg _ _ _
  · change allocCost z a (cur θ₀) ≤ _
    rw [← c0]; exact h (unc θ₁) hθ₁ v' hv'

end Full
