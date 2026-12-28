import Full.Appendix.Procedures

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

section two
variable {S : Type} [MeasurableSpace S]

def ru_bound (φ U : S → ℝ) (t a K r : ℝ) (n : ℕ) (w : Fin n → S) : ℝ :=
  max 0 ((∑ i, φ (w i)) / n - t - a * Real.sqrt (max (2 * ((∑ i, U (w i)) / n)) (K * r)))

theorem ru_bound_meas {φ U : S → ℝ} (mφ : Measurable φ) (mU : Measurable U) (t a K r : ℝ) (n : ℕ) :
    Measurable (ru_bound φ U t a K r n) := by
  unfold ru_bound
  have h1 : Measurable fun w : Fin n → S => ∑ i, φ (w i) :=
    Finset.measurable_fun_sum _ fun i _ => mφ.comp (measurable_pi_apply i)
  have h2 : Measurable fun w : Fin n → S => ∑ i, U (w i) :=
    Finset.measurable_fun_sum _ fun i _ => mU.comp (measurable_pi_apply i)
  exact measurable_const.max (((h1.div_const _).sub_const _).sub
    ((Real.continuous_sqrt.measurable.comp (((h2.div_const _).const_mul 2).max measurable_const)).const_mul a))

theorem ru_avg_dev (P : Measure S) [IsProbabilityMeasure P] {φ : S → ℝ} (mφ : Measurable φ) {b : ℝ} (hb : 0 < b)
    (hφ : ∀ y, |φ y| ≤ b) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n => P) {w | b * Real.sqrt (1 / δ) * (1 / Real.sqrt n) ≤ |(∑ i, φ (w i)) / n - ∫ y, φ y ∂P|}
      ≤ ENNReal.ofReal δ := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := cheb_avg (ι := Fin n) P mφ hb hφ hδ
  simp only [Fintype.card_fin] at h
  have e : Real.sqrt (1 / (δ * n)) = Real.sqrt (1 / δ) * (1 / Real.sqrt n) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, ← Real.sqrt_mul (by positivity), Real.sqrt_one]
    congr 1; field_simp
  rw [e, ← mul_assoc] at h; exact h

theorem ru_sqrt_rate {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Real.sqrt (1 / ((m:ℝ) * Real.sqrt n) + 1 / n) ≤ 1 / Real.sqrt n + 1 / Real.sqrt m * quart n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have q0 : 0 ≤ quart n := by unfold quart; positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e1 : (1 / Real.sqrt n) ^ 2 = 1 / (n:ℝ) := by rw [div_pow, Real.sq_sqrt n0.le, one_pow]
  have e2 : (1 / Real.sqrt m * quart n) ^ 2 = 1 / ((m:ℝ) * Real.sqrt n) := by
    unfold quart
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt m0.le, Real.sq_sqrt (Real.sqrt_nonneg _), one_pow]; field_simp
  have := mul_nonneg (show 0 ≤ 1 / Real.sqrt n by positivity) (show 0 ≤ 1 / Real.sqrt m * quart n by positivity)
  nlinarith

theorem ru_second (P : Measure S) [IsProbabilityMeasure P] {U : S → ℝ} (mU : Measurable U) {B : ℝ} (hU : ∀ y, |U y| ≤ B)
    {D c α K : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (hK : 1 ≤ K) (hK' : 16 * c / α ≤ K) (e : ∫ y, U y ∂P = D) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h2 : ∫ y, U y ^ 2 ∂P ≤ c * (D + 1 / (m:ℝ) ^ 2)) :
    (Measure.pi fun _ : Fin n => P) {w | max (2 * ((∑ i, U (w i)) / n)) (K * (1 / ((m:ℝ) * Real.sqrt n) + 1 / n)) < D}
      ≤ ENNReal.ofReal (α / 2) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  have K0 : 0 < K := by linarith
  set r : ℝ := 1 / ((m:ℝ) * Real.sqrt n) + 1 / n with hr
  have r0 : 0 < r := by positivity
  by_cases hD : D ≤ K * r
  · have : {w : Fin n → S | max (2 * ((∑ i, U (w i)) / n)) (K * r) < D} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => absurd ((le_max_right _ _).trans_lt hw) (not_lt.2 hD)
    rw [this, measure_empty]; exact zero_le
  · push Not at hD
    have D0 : 0 < D := (by positivity : 0 < K * r).trans hD
    have h1 : K ≤ n * D := by
      have : K * (1 / n) ≤ D := (mul_le_mul_of_nonneg_left (by rw [hr]; linarith [show 0 ≤ 1 / ((m:ℝ) * Real.sqrt n) by positivity]) K0.le).trans hD.le
      rw [mul_one_div, div_le_iff₀ n0] at this; linarith
    have h3 : K ^ 2 ≤ n * (m:ℝ) ^ 2 * D ^ 2 := by
      have : K * (1 / ((m:ℝ) * Real.sqrt n)) ≤ D := (mul_le_mul_of_nonneg_left (by rw [hr]; linarith [show 0 ≤ 1 / (n:ℝ) by positivity]) K0.le).trans hD.le
      rw [mul_one_div, div_le_iff₀ (by positivity)] at this
      have := pow_le_pow_left₀ K0.le this 2
      rw [mul_pow, mul_pow, Real.sq_sqrt n0.le] at this; linarith
    have key := cheb (ι := Fin n) P (g := fun _ => U) (fun _ => mU) (fun _ => hU) (s := n * (c * (D + 1 / (m:ℝ) ^ 2)))
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_left h2 n0.le)
      (t := n * D / 2) (by positivity)
    refine (measure_mono fun w hw => ?_).trans (key.trans (ENNReal.ofReal_le_ofReal ?_))
    · have hw' : 2 * ((∑ i, U (w i)) / n) < D := (le_max_left _ _).trans_lt hw
      change n * D / 2 ≤ |∑ i, U (w i) - ∑ _i : Fin n, ∫ y, U y ∂P|
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e, abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      rw [← mul_div_assoc, div_lt_iff₀ n0] at hw'; linarith
    · have e1 : n * (c * (D + 1 / (m:ℝ) ^ 2)) / (n * D / 2) ^ 2 = 4 * c * (1 / (n * D)) + 4 * c * (1 / (n * (m:ℝ) ^ 2 * D ^ 2)) := by
        field_simp; ring
      have b1 : 1 / (n * D) ≤ 1 / K := one_div_le_one_div_of_le K0 h1
      have b2 : 1 / (n * (m:ℝ) ^ 2 * D ^ 2) ≤ 1 / K := one_div_le_one_div_of_le K0 (le_trans (by nlinarith) h3)
      have b3 : 8 * c * (1 / K) ≤ α / 2 := by
        rw [mul_one_div, div_le_iff₀ K0]; rw [div_le_iff₀ hα] at hK'; linarith
      rw [e1]
      have := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 4 * c by positivity)
      have := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 4 * c by positivity)
      linarith

theorem ru_second_design (P : Measure S) [IsProbabilityMeasure P] {U : S → ℝ} (mU : Measurable U) {B : ℝ} (hU : ∀ y, |U y| ≤ B)
    {c β : ℝ} (hβ : 0 < β) (hc : 0 < c) (e : ∫ y, U y ∂P = 0) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h2 : ∫ y, U y ^ 2 ∂P ≤ c * (1 / (m:ℝ) ^ 2)) :
    (Measure.pi fun _ : Fin n => P) {w | Real.sqrt (2 * c / β) * (1 / ((m:ℝ) * Real.sqrt n)) ≤ |(∑ i, U (w i)) / n|}
      ≤ ENNReal.ofReal (β / 2) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  have q0 : 0 < Real.sqrt (2 * c / β) := Real.sqrt_pos.2 (by positivity)
  have key := cheb (ι := Fin n) P (g := fun _ => U) (fun _ => mU) (fun _ => hU) (s := n * (c * (1 / (m:ℝ) ^ 2)))
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_left h2 n0.le)
    (t := n * (Real.sqrt (2 * c / β) * (1 / ((m:ℝ) * Real.sqrt n)))) (by positivity)
  refine (measure_mono fun w hw => ?_).trans (key.trans (le_of_eq ?_))
  · have hw' : Real.sqrt (2 * c / β) * (1 / ((m:ℝ) * Real.sqrt n)) ≤ |(∑ i, U (w i)) / n| := hw
    change _ ≤ |∑ i, U (w i) - ∑ _i : Fin n, ∫ y, U y ∂P|
    rw [e, Finset.sum_const_zero, sub_zero]
    rw [abs_div, abs_of_pos n0, le_div_iff₀ n0] at hw'; linarith
  · congr 1
    rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt n0.le, Real.sq_sqrt (by positivity)]
    field_simp

end two

theorem ru_two {α β a b c : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Type} [MeasurableSpace S] {Θ : Type} (P : Θ → Measure S) (v D : Θ → ℝ) (d : Θ) (φ U : S → ℝ) (B : ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) → Measurable φ → Measurable U → (∀ y, |φ y| ≤ b) → (∀ y, |U y| ≤ B) →
      (∀ θ, 0 ≤ v θ) → (∀ θ, ∫ y, U y ∂(P θ) = D θ) → (∀ θ, ∫ y, φ y ∂(P θ) - a * Real.sqrt (D θ) ≤ v θ) →
      v d ≤ ∫ y, φ y ∂(P d) → D d = 0 → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (∀ θ, ∫ y, U y ^ 2 ∂(P θ) ≤ c * (D θ + 1 / (m:ℝ) ^ 2)) →
      short P v d α β n ≤ C * (1 / Real.sqrt n + 1 / Real.sqrt m * quart n) := by
  let K : ℝ := 1 + 16 * c / α
  let K' : ℝ := K + 2 * Real.sqrt (2 * c / β)
  have K1 : 1 ≤ K := by have : 0 ≤ 16 * c / α := by positivity
                        simp only [K]; linarith
  have K2 : 16 * c / α ≤ K := by simp only [K]; linarith
  have K0 : 0 ≤ K' := by have := Real.sqrt_nonneg (2 * c / β); simp only [K']; linarith
  let dα : ℝ := b * Real.sqrt (1 / (α / 2))
  let dβ : ℝ := b * Real.sqrt (1 / (β / 2))
  have dα0 : 0 < dα := mul_pos hb (Real.sqrt_pos.2 (by positivity))
  have dβ0 : 0 < dβ := mul_pos hb (Real.sqrt_pos.2 (by positivity))
  refine ⟨dα + dβ + a * Real.sqrt K', by positivity, ?_⟩
  intro S _ Θ P v D d φ U B hP mφ mU hφ hU v0 eU valid tight Dd n m hn hm sec
  haveI := hP
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  have q0 : 0 ≤ quart n := by unfold quart; positivity
  set r : ℝ := 1 / ((m:ℝ) * Real.sqrt n) + 1 / n with hr
  have r0 : 0 < r := by positivity
  have mB := ru_bound_meas mφ mU (dα * (1 / Real.sqrt n)) a K r n
  refine short_le (by positivity) (enough_det hP mB (fun θ => ?_) ?_)
  · have h1 := ru_avg_dev (P θ) mφ hb hφ (show 0 < α / 2 by positivity) hn
    have h2 := ru_second (P θ) mU hU hα hc.le K1 K2 (eU θ) hn hm (sec θ)
    have e : ENNReal.ofReal α = ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    rw [e]
    refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
    by_contra hbad
    rw [Set.mem_union, not_or] at hbad
    obtain ⟨g1, g2⟩ := hbad
    have g1' : ¬ dα * (1 / Real.sqrt n) ≤ |(∑ i, φ (w i)) / n - ∫ y, φ y ∂(P θ)| := g1
    have g2' : ¬ max (2 * ((∑ i, U (w i)) / n)) (K * r) < D θ := g2
    push Not at g1' g2'
    have g3 := (abs_lt.1 g1').2
    have g4 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt g2') ha
    have hw' : v θ < max 0 ((∑ i, φ (w i)) / n - dα * (1 / Real.sqrt n)
      - a * Real.sqrt (max (2 * ((∑ i, U (w i)) / n)) (K * r))) := hw
    rcases lt_max_iff.1 hw' with h | h
    · exact absurd h (not_lt.2 (v0 θ))
    · linarith [valid θ]
  · have h1 := ru_avg_dev (P d) mφ hb hφ (show 0 < β / 2 by positivity) hn
    have h2 := ru_second_design (P d) mU hU hβ hc ((eU d).trans Dd) hn hm (by simpa [Dd] using sec d)
    set Q := Measure.pi fun _ : Fin n => P d
    let bad1 : Set (Fin n → S) := {w | b * Real.sqrt (1 / (β / 2)) * (1 / Real.sqrt n) ≤ |(∑ i, φ (w i)) / n - ∫ y, φ y ∂(P d)|}
    let bad2 : Set (Fin n → S) := {w | Real.sqrt (2 * c / β) * (1 / ((m:ℝ) * Real.sqrt n)) ≤ |(∑ i, U (w i)) / n|}
    have m1 : Measurable fun w : Fin n → S => (∑ i, φ (w i)) / n :=
      (Finset.measurable_fun_sum _ fun i _ => mφ.comp (measurable_pi_apply i)).div_const _
    have m2 : Measurable fun w : Fin n → S => (∑ i, U (w i)) / n :=
      (Finset.measurable_fun_sum _ fun i _ => mU.comp (measurable_pi_apply i)).div_const _
    have mb1 : MeasurableSet bad1 := measurableSet_le measurable_const (measurable_abs.comp (m1.sub_const _))
    have mb2 : MeasurableSet bad2 := measurableSet_le measurable_const (measurable_abs.comp m2)
    have hbad : Q (bad1 ∪ bad2) ≤ ENNReal.ofReal β := by
      have e : ENNReal.ofReal β = ENNReal.ofReal (β / 2) + ENNReal.ofReal (β / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      rw [e]; exact (measure_union_le _ _).trans (add_le_add h1 h2)
    have h3 : ENNReal.ofReal (1 - β) ≤ Q (bad1 ∪ bad2)ᶜ := by
      rw [prob_compl_eq_one_sub (mb1.union mb2), ENNReal.ofReal_sub _ hβ.le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left hbad _
    refine h3.trans (measure_mono fun w hw => ?_)
    have hw' : ¬ (w ∈ bad1 ∨ w ∈ bad2) := hw
    rw [not_or] at hw'
    have g1 : ¬ dβ * (1 / Real.sqrt n) ≤ |(∑ i, φ (w i)) / n - ∫ y, φ y ∂(P d)| := hw'.1
    have g2 : ¬ Real.sqrt (2 * c / β) * (1 / ((m:ℝ) * Real.sqrt n)) ≤ |(∑ i, U (w i)) / n| := hw'.2
    push Not at g1 g2
    have g3 := (abs_lt.1 g1).1
    have g4 := (abs_lt.1 g2).2
    change v d - (dα + dβ + a * Real.sqrt K') * (1 / Real.sqrt n + 1 / Real.sqrt m * quart n) ≤
      max 0 ((∑ i, φ (w i)) / n - dα * (1 / Real.sqrt n) - a * Real.sqrt (max (2 * ((∑ i, U (w i)) / n)) (K * r)))
    refine le_trans ?_ (le_max_right _ _)
    have q1 : 0 ≤ Real.sqrt (2 * c / β) := Real.sqrt_nonneg _
    have x1 : 1 / ((m:ℝ) * Real.sqrt n) ≤ r := by rw [hr]; linarith [show 0 ≤ 1 / (n:ℝ) by positivity]
    have g5 : max (2 * ((∑ i, U (w i)) / n)) (K * r) ≤ K' * r := by
      refine max_le ?_ (mul_le_mul_of_nonneg_right (by simp only [K']; linarith) r0.le)
      have := mul_le_mul_of_nonneg_left x1 q1
      have : 0 ≤ K * r := by positivity
      simp only [K']; nlinarith
    have g6 : Real.sqrt (max (2 * ((∑ i, U (w i)) / n)) (K * r)) ≤ Real.sqrt K' * (1 / Real.sqrt n + 1 / Real.sqrt m * quart n) := by
      refine (Real.sqrt_le_sqrt g5).trans ?_
      rw [Real.sqrt_mul K0]
      exact mul_le_mul_of_nonneg_left (ru_sqrt_rate hn hm) (Real.sqrt_nonneg _)
    have g7 := mul_le_mul_of_nonneg_left g6 ha
    have g8 : 0 ≤ 1 / Real.sqrt m * quart n := by positivity
    have g9 := mul_nonneg (add_pos dα0 dβ0).le g8
    nlinarith

theorem ru_one {α β b : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Type} [MeasurableSpace S] {Θ : Type} (P : Θ → Measure S) (v : Θ → ℝ) (d : Θ) (φ : S → ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) → Measurable φ → (∀ y, |φ y| ≤ b) →
      (∀ θ, 0 ≤ v θ) → (∀ θ, ∫ y, φ y ∂(P θ) ≤ v θ) → v d ≤ ∫ y, φ y ∂(P d) → ∀ n : ℕ, 1 ≤ n →
      short P v d α β n ≤ C * (1 / Real.sqrt n) := by
  obtain ⟨C, C0, h⟩ := ru_two (a := 0) (b := b) (c := 1) hα hβ le_rfl hb one_pos
  refine ⟨C * 2, by positivity, ?_⟩
  intro S _ Θ P v d φ hP mφ hφ v0 valid tight n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have key := h P v (fun _ => 0) d φ (fun _ => 0) 0 hP mφ measurable_const hφ (by simp) v0 (by simp)
    (fun θ => by simpa using valid θ) tight rfl n n hn hn (fun θ => by simp)
  refine key.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C0.le
  have q1 : quart n ≤ 1 := by
    unfold quart
    rw [div_le_one (Real.sqrt_pos.2 (Real.sqrt_pos.2 n0))]
    exact Real.one_le_sqrt.2 (Real.one_le_sqrt.2 n1)
  have := mul_le_mul_of_nonneg_left q1 (show 0 ≤ 1 / Real.sqrt n by positivity)
  linarith

theorem ru_root {α β a b c : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Type} [MeasurableSpace S] {Θ : Type} (P : Θ → Measure S) (v D : Θ → ℝ) (d : Θ) (φ U : S → ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) → Measurable φ → Measurable U → (∀ y, |φ y| ≤ b) → (∀ y, |U y| ≤ c) →
      (∀ θ, 0 ≤ v θ) → (∀ θ, 0 ≤ D θ) → (∀ θ, ∫ y, U y ∂(P θ) = D θ) → (∀ θ, ∫ y, φ y ∂(P θ) - a * Real.sqrt (D θ) ≤ v θ) →
      v d ≤ ∫ y, φ y ∂(P d) → D d = 0 → ∀ n : ℕ, 1 ≤ n → short P v d α β n ≤ C * quart n := by
  obtain ⟨C, C0, h⟩ := ru_two (a := a) (b := b) (c := c ^ 2) hα hβ ha hb (by positivity)
  refine ⟨C * 2, by positivity, ?_⟩
  intro S _ Θ P v D d φ U hP mφ mU hφ hU v0 D0 eU valid tight Dd n hn
  haveI := hP
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have s1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 n1
  have key := h P v D d φ U c hP mφ mU hφ hU v0 eU valid tight Dd n 1 hn le_rfl (fun θ => by
    have : ∫ y, U y ^ 2 ∂(P θ) ≤ ∫ _y, c ^ 2 ∂(P θ) :=
      integral_mono_of_nonneg (.of_forall fun y => sq_nonneg _) (integrable_const _) (.of_forall fun y => by
        change U y ^ 2 ≤ c ^ 2
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hU y) 2)
    have h2 : ∫ _y, c ^ 2 ∂(P θ) = c ^ 2 := by simp
    rw [h2] at this
    have := mul_nonneg (sq_nonneg c) (D0 θ)
    simp only [Nat.cast_one, one_pow, div_one]; nlinarith)
  refine key.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C0.le
  have q1 : 1 / Real.sqrt n ≤ quart n := by
    unfold quart
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (Real.sqrt_pos.2 n0)) (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩)
  simp only [Nat.cast_one, Real.sqrt_one, div_one, one_mul]; linarith

end Full
