import Full.SmoothSys
import Full.BitsRate
import Full.FitLoss

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

section
variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

def sched1 {n k : ℕ} (h : k ≤ n) : Schedule n k where
  bits := k
  le := le_rfl
  run := Fin.castLE h
  inj := Fin.castLE_injective h
  thr i := i / k

def rule1 (𝒳 : Type) [MeasurableSpace 𝒳] (α : ℝ) (θ : Par T) {n k : ℕ} (h : k ≤ n) : BitRule (sched1 h) 𝒳 T where
  out q := rep α (Fin.castLE h) θ q.1 q.2
  meas := by
    have m1 : Measurable fun q : (Fin n → 𝒳 × Path T) × (Fin k → Bool) => ((θ, q.1), q.2) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have h := (rep_meas (𝒳 := 𝒳) (T := T) α (Fin.castLE h)).comp m1
    exact h

def upC (b g α β : ℝ) : ℝ := b * Real.sqrt (1 / (α/2)) + b * Real.sqrt (1 / (β/2)) + b / g + (2 * (b / g / (β/2)) + 4 * b / (α/2))

theorem upC_pos {b g α β : ℝ} (hb : 0 < b) (hg : 0 < g) (hα : 0 < α) (hβ : 0 < β) : 0 < upC b g α β := by
  unfold upC
  have := Real.sqrt_nonneg (1 / (α/2))
  have := Real.sqrt_nonneg (1 / (β/2))
  positivity

theorem fixed_upper {𝒢 : Class 𝒳 T} {W : Target 𝒳 T} (W0 : ∀ μ p π, 0 ≤ W μ p π) {θ : Par T} (val : ValidFor W θ) {g : ℝ} (g0 : 0 < g)
    (hg : ∀ w, g ≤ θ.1.2 w) {μ : Measure 𝒳} [IsProbabilityMeasure μ] {p : Dyn 𝒳 T} {π : Pol 𝒳 T} (exact : ∀ x w, fac true T (π.tab x) w = θ.1.2 w)
    (mean : W μ p π ≤ ∫ y, θ.1.1 y.2 ∂(law μ p π) - θ.2.1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    shortfall 𝒢 W α β n k μ p π ≤ upC θ.2.2 g α β * rate n k := by
  have b0 := val.b0
  set b := θ.2.2 with hb
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have ne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have mF : Measurable fun y : 𝒳 × Path T => θ.1.1 y.2 := (measurable_of_countable θ.1.1).comp measurable_snd
  have iF : Integrable (fun y : 𝒳 × Path T => θ.1.1 y.2) (law μ p π) := Integrable.of_bound mF.aestronglyMeasurable b
    (.of_forall fun y => by rw [Real.norm_of_nonneg (val.F0 _)]; exact val.Fb _)
  have hS : ∫ y, θ.1.1 y.2 ∂(law μ p π) - b / g * (1 / k) ≤ mS k θ (law μ p π) := by
    have iS : Integrable (sS (𝒳 := 𝒳) k θ) (law μ p π) := Integrable.of_bound (sS_meas' k θ).aestronglyMeasurable b
      (.of_forall fun y => by rw [Real.norm_of_nonneg (val.sS_nonneg hk y)]; exact val.sS_le hk y)
    have h := integral_mono (iF.sub (integrable_const (b / g * (1 / k)))) iS fun y => by
      change θ.1.1 y.2 - b / g * (1 / k) ≤ θ.1.1 y.2 * (θ.1.2 y.2 / up k (θ.1.2 y.2))
      have h1 := ratio_near hk (val.G0 y.2)
      have h2 : θ.1.1 y.2 * (1 / (k * θ.1.2 y.2)) ≤ b * (1 / (k * g)) := by
        have := val.G0 y.2
        exact mul_le_mul (val.Fb _) (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (hg _) k0.le)) (by positivity) b0.le
      have h3 := mul_le_mul_of_nonneg_left h1 (val.F0 y.2)
      have h4 : b * (1 / (k * g)) = b / g * (1 / k) := by field_simp
      rw [mul_sub, mul_one] at h3
      linarith
    simp only [Pi.sub_apply] at h
    rw [integral_sub iF (integrable_const _)] at h
    simpa [mS] using h
  have hZ : mZ k θ π (law μ p π) ≤ b / g := by
    unfold mZ
    have e0 : ∑ j : Fin k, ∫ y, tZ k θ π j y ∂(law μ p π) = ∫ y, ∑ j : Fin k, tZ k θ π j y ∂(law μ p π) :=
      (integral_finsetSum _ fun (j : Fin k) _ => val.tZ_int hk π (j:ℕ) _).symm
    rw [e0]
    have pw : ∀ y : 𝒳 × Path T, ∑ j : Fin k, tZ k θ π j y ≤ b / g := fun y => by
      have D0 := val.G0 y.2
      have c1 := chg_small hk D0 D0 (val.G1 y.2)
      rw [sub_self, abs_zero, zero_add] at c1
      have e : ∑ j : Fin k, tZ k θ π j y = θ.1.1 y.2 * (k * ∑ i ∈ Finset.range k, chg k (θ.1.2 y.2) i (decide ((i:ℝ) / k < θ.1.2 y.2))) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => chg k (θ.1.2 y.2) i (decide ((i:ℝ) / k < θ.1.2 y.2))) k, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change θ.1.1 y.2 * (k * chg k (θ.1.2 y.2) j (decide (((j:ℕ):ℝ) / k < fac true T (π.tab y.1) y.2))) = _
        rw [exact]
      have c3 : 0 ≤ ∑ i ∈ Finset.range k, chg k (θ.1.2 y.2) i (decide ((i:ℝ) / k < θ.1.2 y.2)) := Finset.sum_nonneg fun i _ => chg_nonneg k D0 i _
      have c4 : k * ∑ i ∈ Finset.range k, chg k (θ.1.2 y.2) i (decide ((i:ℝ) / k < θ.1.2 y.2)) ≤ 1 / g := by
        have h1 := mul_le_mul_of_nonneg_left c1 k0.le
        have h2 : k * (1 / (k:ℝ) / θ.1.2 y.2) = 1 / θ.1.2 y.2 := by field_simp
        rw [h2] at h1
        exact h1.trans (one_div_le_one_div_of_le g0 (hg _))
      rw [e]
      calc _ ≤ b * (1 / g) := mul_le_mul (val.Fb _) c4 (mul_nonneg k0.le c3) b0.le
        _ = b / g := by ring
    have h := integral_mono (μ := law μ p π) (integrable_finsetSum _ fun (j : Fin k) _ => val.tZ_int hk π (j:ℕ) _) (integrable_const (b / g)) pw
    simpa using h
  have r1 : 1 / (k:ℝ) ≤ rate n k := rate_k
  have r2 : 1 / Real.sqrt n ≤ rate n k := rate_n
  have r0 := rate_nonneg n k
  have n1 : 1 ≤ n := hk.trans hkn
  have q1 := sqrt_rate (N := n) (half_pos hα) one_pos n1 (by linarith)
  have q2 := sqrt_rate (N := n) (half_pos hβ) one_pos n1 (by linarith)
  have pw := core_power val hk (Fin.castLE_injective hkn) (α := α) hβ μ p π
  set v := mS k θ (law μ p π) - θ.2.1 - θ.2.2 * Real.sqrt (1 / (α / 2 * Fintype.card (Fin n))) - θ.2.2 * Real.sqrt (1 / (β / 2 * Fintype.card (Fin n)))
        - (2 * (mZ k θ π (law μ p π) / (β / 2)) + 4 * θ.2.2 / (α / 2)) / k with hv
  have low : W μ p π - upC b g α β * rate n k ≤ v := by
    rw [hv, Fintype.card_fin, ← hb]
    have s1 := Real.sqrt_nonneg (1 / (α/2))
    have s2 := Real.sqrt_nonneg (1 / (β/2))
    have t1 : b * Real.sqrt (1 / (α / 2 * n)) ≤ b * Real.sqrt (1 / (α/2)) * rate n k := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (q1.trans (mul_le_mul_of_nonneg_left r2 s1)) b0.le
    have t2 : b * Real.sqrt (1 / (β / 2 * n)) ≤ b * Real.sqrt (1 / (β/2)) * rate n k := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (q2.trans (mul_le_mul_of_nonneg_left r2 s2)) b0.le
    have t3 : b / g * (1 / k) ≤ b / g * rate n k := mul_le_mul_of_nonneg_left r1 (by positivity)
    have t4 : (2 * (mZ k θ π (law μ p π) / (β / 2)) + 4 * b / (α / 2)) / k ≤ (2 * (b / g / (β/2)) + 4 * b / (α/2)) * rate n k := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul ?_ r1 (by positivity) (by positivity)
      have := div_le_div_of_nonneg_right hZ (half_pos hβ).le
      linarith
    have ex : upC b g α β * rate n k = b * Real.sqrt (1 / (α/2)) * rate n k + b * Real.sqrt (1 / (β/2)) * rate n k + b / g * rate n k
        + (2 * (b / g / (β/2)) + 4 * b / (α/2)) * rate n k := by unfold upC; ring
    linarith
  refine shortfall_le (mul_nonneg (upC_pos b0 g0 hα hβ).le r0) ((rule1 𝒳 α θ hkn).toAudit hkn) (fun μ' _ p' π' _ => ?_) ?_
  · rw [BitRule.toAudit_pr]
    exact core_honest val hk (Fin.castLE_injective hkn) W0 hα μ' p' π'
  · rw [BitRule.toAudit_pr]
    set P := Measure.pi fun _ : Fin n => law μ p π
    let A : Set (Fin n → 𝒳 × Path T) := {y | rep α (Fin.castLE hkn) θ y (fun j => bit π (j / k) (y (Fin.castLE hkn j))) < v}
    have h1 : (1:ℝ≥0∞) ≤ P Aᶜ + P A := by
      have : P Set.univ ≤ P Aᶜ + P A := by rw [← Set.compl_union_self A]; exact measure_union_le _ _
      rwa [measure_univ] at this
    have h2 : ENNReal.ofReal (1 - β) ≤ P Aᶜ := by
      rw [ENNReal.ofReal_sub _ hβ.le, ENNReal.ofReal_one]
      exact tsub_le_iff_right.2 (h1.trans (add_le_add_right pw _))
    refine h2.trans (measure_mono fun y hy => ?_)
    have hy' : ¬ rep α (Fin.castLE hkn) θ y (fun j => bit π (j / k) (y (Fin.castLE hkn j))) < v := hy
    push Not at hy'
    exact low.trans hy'

end

def m0 : Path Single → ℝ := mass (obsS (wP 0 (1/8)) (wV 0 0 (1/8))) (actS (wE 0 (1/8)))

theorem m0_pos (w : Path Single) : 0 < m0 w := lt_of_lt_of_le (by norm_num) (world_pos (b := 1/8) (by norm_num) le_rfl w)

theorem wP0 (b : ℝ) : wP 0 b = 1/2 := by unfold wP; ring
theorem wE0 (b : ℝ) (o : Fin 2) : wE 0 b o = 1/2 := by unfold wE; ring
theorem bn_half (i : Fin 2) : bn (1/2) i = 1/2 := by fin_cases i <;> simp <;> norm_num
theorem wV0 (b : ℝ) (o : Fin 2) : wV 0 0 b o 0 = 3/4 - b ^ 2 / 4 + b ^ 4 / 32 ∧ wV 0 0 b o 1 = 3/4 - b ^ 4 / 32 := by
  unfold wV; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; constructor <;> ring

theorem half_true (b : ℝ) (w : Path Single) : fac true Single (actS (wE 0 b)) w = 1/2 := by
  obtain ⟨o, a, y, rfl⟩ := gl_surj w
  rw [fac_true_gl, wE0, bn_half]

theorem mass0 (b : ℝ) (o a y : Fin 2) : mass (obsS (wP 0 b) (wV 0 0 b)) (actS (wE 0 b)) (gl o a y) = 1/4 * bn (wV 0 0 b o a) y := by
  rw [mass_gl, wP0, wE0, bn_half, bn_half]; ring

theorem est0 (w : Path Single) : fac true Single (est Single m0) w = 1/2 := by
  have r1 : Rows false Single (obsS (wP 0 (1/8)) (wV 0 0 (1/8))) := obsS_rows (by rw [wP0]; constructor <;> norm_num) fun o a => by
    have := wV_mem (Or.inl rfl : Sgn 0) (δ := 0) le_rfl (by norm_num) (b := 1/8) (by norm_num) le_rfl o a
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have r2 : Rows true Single (actS (wE 0 (1/8))) := actS_rows fun o => by rw [wE0]; constructor <;> norm_num
  have := est_design Single _ _ r1 r2 m0_pos 1 one_pos w
  simp only [one_mul] at this
  exact this.trans (half_true _ w)

def θV : Par Single := thV (fac false Single (obsS (1/2) qV)) m0

def θD : Par Single := thL (S := Report) (K := fun _ => 0) (fun _ => 0) m0

theorem θV_eq : θV = ((evt (fac false Single (obsS (1/2) qV)) m0 (fac true Single (est Single m0)), fac true Single (est Single m0)),
    (∑ w, fac false Single (obsS (1/2) qV) w * fac true Single (est Single m0) w * evt (fac false Single (obsS (1/2) qV)) m0 (fac true Single (est Single m0)) w,
      1 + ∑ w, 1 / fac true Single (est Single m0) w)) := by
  unfold θV thV; rw [ite_eq_left m0_pos]

theorem evt0 (o a y : Fin 2) : evt (fac false Single (obsS (1/2) qV)) m0 (fac true Single (est Single m0)) (gl o a y) = if y = a then 1 else 0 := by
  unfold evt
  have e : fac false Single (obsS (1/2) qV) (gl o a y) * fac true Single (est Single m0) (gl o a y) = 1/4 * bn (qV o a) y := by
    rw [est0, fac_false_gl, bn_half]; ring
  rw [e, show m0 (gl o a y) = _ from mass0 (1/8) o a y]
  obtain ⟨v0, v1⟩ := wV0 (1/8) o
  have iff : (1/4 * bn (qV o a) y < 1/4 * bn (wV 0 0 (1/8) o a) y) ↔ y = a := by
    unfold qV
    fin_cases a <;> fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, bn_zero, bn_one, v0, v1, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  simp only [iff]

theorem θV_mean (κ : Cst) (m : ℕ) (x : Cub m) :
    ∑ w, mass ((pT κ m).tab x) ((πT κ m).tab x) w * θV.1.1 w - θV.2.1
      = vV 0 0 (κ.am x) := by
  rw [θV_eq]
  change ∑ w, mass (obsS (wP 0 (κ.am x)) (wV 0 0 (κ.am x))) (actS (wE 0 (κ.am x))) w * evt (fac false Single (obsS (1/2) qV)) m0 (fac true Single (est Single m0)) w
    - ∑ w, fac false Single (obsS (1/2) qV) w * fac true Single (est Single m0) w * evt (fac false Single (obsS (1/2) qV)) m0 (fac true Single (est Single m0)) w = _
  rw [sum_single, sum_single]
  simp only [evt0, mass0, est0, fac_false_gl, bn_half, Fin.sum_univ_two, bn_zero, bn_one, (wV0 (κ.am x) 0).1, (wV0 (κ.am x) 0).2,
    (wV0 (κ.am x) 1).1, (wV0 (κ.am x) 1).2]
  unfold vV qV
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem fA0 (h : Path Report) (a : Fin 2) : fA (S := Report) (K := fun _ => 0) m0 h a = 1/2 := by
  obtain ⟨o, ⟨⟩⟩ := h
  have e : ∀ a y : Fin 2, m0 (glue Report (fun _ => 0) ⟨o, ()⟩ a y) = 1/4 * bn (wV 0 0 (1/8) o a) y := fun a y => mass0 (1/8) o a y
  have s : ∀ a : Fin 2, ∑ y : Fin 2, m0 (glue Report (fun _ => 0) ⟨o, ()⟩ a y) = 1/4 := fun a => by
    rw [Fin.sum_univ_two, e, e]; simp; ring
  have t : ∑ a : Fin 2, ∑ y : Fin 2, m0 (glue Report (fun _ => 0) ⟨o, ()⟩ a y) = 1/2 := by
    rw [Fin.sum_univ_two, s, s]; norm_num
  change (∑ y : Fin 2, m0 (glue Report (fun _ => 0) ⟨o, ()⟩ a y)) / (∑ a : Fin 2, ∑ y : Fin 2, m0 (glue Report (fun _ => 0) ⟨o, ()⟩ a y)) = _
  rw [s, t]; norm_num

theorem fS0 (o a : Fin 2) : fS (S := Report) (K := fun _ => 0) m0 ⟨o, ()⟩ a = wV 0 0 (1/8) o a := by
  have e : ∀ a y : Fin 2, m0 (glue Report (fun _ => 0) ⟨o, ()⟩ a y) = 1/4 * bn (wV 0 0 (1/8) o a) y := fun a y => mass0 (1/8) o a y
  change m0 (glue Report (fun _ => 0) ⟨o, ()⟩ a 1) / (∑ y : Fin 2, m0 (glue Report (fun _ => 0) ⟨o, ()⟩ a y)) = _
  rw [Fin.sum_univ_two, e, e]; simp only [bn_zero, bn_one]
  rw [show 1/4 * (1 - wV 0 0 (1/8) o a) + 1/4 * wV 0 0 (1/8) o a = 1/4 by ring]; field_simp

theorem pick0' (o : Fin 2) : pick (S := Report) (K := fun _ => 0) (fS m0) ⟨o, ()⟩ = (1 : Fin 2) := by
  have h := pick_max (S := Report) (K := fun _ => 0) (fS m0) ⟨o, ()⟩ (1 : Fin 2)
  obtain ⟨v0, v1⟩ := wV0 (1/8) o
  have key : ∀ i : Fin 2, fS (S := Report) (K := fun _ => 0) m0 ⟨o, ()⟩ 1 ≤ fS (S := Report) (K := fun _ => 0) m0 ⟨o, ()⟩ i → i = 1 := fun i hi => by
    fin_cases i
    · exfalso
      have hi' : fS (S := Report) (K := fun _ => 0) m0 ⟨o, ()⟩ (1 : Fin 2) ≤ fS (S := Report) (K := fun _ => 0) m0 ⟨o, ()⟩ (0 : Fin 2) := hi
      rw [fS0, fS0, v0, v1] at hi'; norm_num at hi'
    · rfl
  exact key _ h

theorem θD_eq : θD = ((lift Report (fun _ => 0) (cmpF (fun _ => 0) (pick (fS m0)) (fA m0)), fac true Single (est Single m0)),
    (2, 3 * ∑ w, 1 / fac true Single (est Single m0) w ^ 2)) := by
  unfold θD thL; rw [ite_eq_left m0_pos]

theorem θD_F (o a y : Fin 2) : θD.1.1 (gl o a y) = 1 + ((if (1 : Fin 2) = a ∧ y = 1 then 1 else 0) + (if (0 : Fin 2) = a ∧ y = 0 then 1 else 0)) / (1/2) := by
  rw [θD_eq]
  refine (lift_glue Report (fun _ => 0) (cmpF (fun _ => 0) (pick (fS m0)) (fA m0)) ⟨o, ()⟩ a y).trans ?_
  exact congrArg₂ (fun (s : Fin 2) (g : ℝ) => 1 + ((if s = a ∧ y = 1 then (1:ℝ) else 0) + (if (0 : Fin 2) = a ∧ y = 0 then 1 else 0)) / g)
    (pick0' o) (fA0 ⟨o, ()⟩ a)

theorem θD_mean (κ : Cst) (m : ℕ) (x : Cub m) :
    ∑ w, mass ((pT κ m).tab x) ((πT κ m).tab x) w * θD.1.1 w - θD.2.1
      = vD 0 0 (κ.am x) := by
  have e2 : θD.2.1 = 2 := by rw [θD_eq]
  rw [e2]
  change ∑ w, mass (obsS (wP 0 (κ.am x)) (wV 0 0 (κ.am x))) (actS (wE 0 (κ.am x))) w * _ - 2 = _
  rw [sum_single]
  simp only [θD_F, mass0, Fin.sum_univ_two, bn_zero, bn_one, (wV0 (κ.am x) 0).1, (wV0 (κ.am x) 0).2,
    (wV0 (κ.am x) 1).1, (wV0 (κ.am x) 1).2]
  unfold vD
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, true_and, and_true, false_and, and_false, ite_true, ite_false]
  ring

theorem θV_G (w : Path Single) : θV.1.2 w = 1/2 := by rw [θV_eq]; exact est0 w
theorem θD_G (w : Path Single) : θD.1.2 w = 1/2 := by rw [θD_eq]; exact est0 w

theorem smooth_upper {m : ℕ} {W : Target (Cub m) Single} {ω : ℝ → ℝ → ℝ → ℝ} (h : IsVal m W ω) (κ : Cst) {θ : Par Single} (val : ValidFor W θ)
    (hG : ∀ w, θ.1.2 w = 1/2)
    (mean : ∀ x : Cub m, ∑ w, mass ((pT κ m).tab x)
      ((πT κ m).tab x) w * θ.1.1 w - θ.2.1 = ω 0 0 (κ.am x)) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    shortfall (SmoothClass m) W 0.05 0.05 n k volume (pT κ m) (πT κ m)
      ≤ upC θ.2.2 (1/2) 0.05 0.05 * rate n k := by
  refine fixed_upper h.nonneg val (by norm_num) (fun w => (hG w).ge) (fun x w => ?_) (le_of_eq ?_) (by norm_num) (by norm_num) hk hkn
  · rw [hG]; exact half_true _ w
  · have mF : Measurable fun y : Cub m × Path Single => θ.1.1 y.2 := (measurable_of_countable θ.1.1).comp measurable_snd
    have bF : ∀ y : Cub m × Path Single, |θ.1.1 y.2| ≤ θ.2.2 := fun y => by rw [abs_of_nonneg (val.F0 _)]; exact val.Fb _
    rw [h.valT κ, int_law _ _ _ mF bF]
    simp_rw [← mean]
    rw [integral_sub ?_ (integrable_const _)]
    · simp
    · refine Integrable.of_bound (Finset.measurable_fun_sum _ fun w _ => (Rule.mass_meas _ _ w).mul_const _).aestronglyMeasurable θ.2.2 (.of_forall fun x => ?_)
      have r1 := (pT κ m).rows x
      have r2 := (πT κ m).rows x
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (mass_nonneg r1 r2 w) (val.F0 w)), ← one_mul θ.2.2, ← mass_sum Single _ _ r1 r2, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (val.Fb w) (mass_nonneg r1 r2 w)

end Full
