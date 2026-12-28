import Full.Fit
import Full.DecTree

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

def pre (b : Bool) : (S : Tree) → (K : Path S → ℕ) → Tab (Dec S K) → Path S → ℝ
  | .leaf, _, _, _ => 1
  | .node c k f, K, t, ⟨i, h⟩ => (if c = b then (show Tab (.node c k _) from t).1 i else 1) *
      pre b (f i) (fun h => K ⟨i, h⟩) ((show Tab (.node c k _) from t).2 i) h

theorem reach_pre : ∀ (S : Tree) (K : Path S → ℕ) (p π : Tab (Dec S K)) (h : Path S),
    reach S K p π h = pre false S K p h * pre true S K π h
  | .leaf, _, _, _, () => (one_mul 1).symm
  | .node c k f, K, p, π, ⟨i, h⟩ => by
    have ih := reach_pre (f i) (fun h => K ⟨i, h⟩) (p.2 i) (π.2 i) h
    refine (congrArg (_ * ·) ih).trans ?_
    cases c
    · change p.1 i * (_ * _) = (p.1 i * _) * (1 * _); ring
    · change π.1 i * (_ * _) = (1 * _) * (π.1 i * _); ring

theorem fac_false_glue : ∀ (S : Tree) (K : Path S → ℕ) (p : Tab (Dec S K)) (h : Path S) (a : Fin (K h + 2)) (o : Fin 2),
    fac false (Dec S K) p (glue S K h a o) = pre false S K p h * outp S K p h a o
  | .leaf, K, p, (), a, o => by
    change 1 * ((p.2 a).1 o * 1) = 1 * (p.2 a).1 o; ring
  | .node c k f, K, p, ⟨i, h⟩, a, o => by
    have ih := fac_false_glue (f i) (fun h => K ⟨i, h⟩) (p.2 i) h a o
    exact (congrArg (_ * ·) ih).trans (mul_assoc _ _ _).symm

theorem fac_true_glue : ∀ (S : Tree) (K : Path S → ℕ) (π : Tab (Dec S K)) (h : Path S) (a : Fin (K h + 2)) (o : Fin 2),
    fac true (Dec S K) π (glue S K h a o) = pre true S K π h * fin S K π h a
  | .leaf, K, p, (), a, o => by
    change (p.1 a) * (1 * 1) = 1 * p.1 a; ring
  | .node c k f, K, p, ⟨i, h⟩, a, o => by
    have ih := fac_true_glue (f i) (fun h => K ⟨i, h⟩) (p.2 i) h a o
    exact (congrArg (_ * ·) ih).trans (mul_assoc _ _ _).symm

theorem pre_unit (b : Bool) : ∀ (S : Tree) (K : Path S → ℕ) (t : Tab (Dec S K)), Rows b _ t → ∀ h, pre b S K t h ∈ Set.Icc (0:ℝ) 1
  | .leaf, _, _, _, () => ⟨zero_le_one, le_rfl⟩
  | .node c k f, K, t, ht, ⟨i, h⟩ => by
    have ih := pre_unit b (f i) (fun h => K ⟨i, h⟩) (t.2 i) (ht.2 i) h
    have h1 := ht.1
    by_cases hc : c = b
    · rw [ite_eq_left hc] at h1
      have h2 : t.1 i ≤ 1 := by rw [← h1.2]; exact Finset.single_le_sum (f := t.1) (fun j _ => h1.1 j) (Finset.mem_univ i)
      have e : pre b (.node c k f) K t ⟨i, h⟩ = t.1 i * pre b (f i) (fun h => K ⟨i, h⟩) (t.2 i) h := by
        change (if c = b then _ else _) * _ = _; rw [ite_eq_left hc]
      rw [e]; exact ⟨mul_nonneg (h1.1 i) ih.1, mul_le_one_real h2 ih.1 ih.2⟩
    · have e : pre b (.node c k f) K t ⟨i, h⟩ = pre b (f i) (fun h => K ⟨i, h⟩) (t.2 i) h := by
        change (if c = b then _ else _) * _ = _; rw [ite_eq_right hc, one_mul]
      rw [e]; exact ih

def lift : (S : Tree) → (K : Path S → ℕ) → ((h : Path S) → Fin (K h + 2) → Fin 2 → ℝ) → Path (Dec S K) → ℝ
  | .leaf, _, φ, ⟨a, ⟨o, _⟩⟩ => φ () a o
  | .node _ _ f, K, φ, ⟨i, w⟩ => lift (f i) (fun h => K ⟨i, h⟩) (fun h => φ ⟨i, h⟩) w

theorem lift_glue : ∀ (S : Tree) (K : Path S → ℕ) (φ) (h : Path S) (a : Fin (K h + 2)) (o : Fin 2),
    lift S K φ (glue S K h a o) = φ h a o
  | .leaf, _, _, (), _, _ => rfl
  | .node _ _ f, K, φ, ⟨i, h⟩, a, o => lift_glue (f i) (fun h => K ⟨i, h⟩) (fun h => φ ⟨i, h⟩) h a o

variable {S : Tree} {K : Path S → ℕ}

def fA (m : Path (Dec S K) → ℝ) (h : Path S) (a : Fin (K h + 2)) : ℝ :=
  (∑ o, m (glue S K h a o)) / ∑ a', ∑ o, m (glue S K h a' o)

def fS (m : Path (Dec S K) → ℝ) (h : Path S) (a : Fin (K h + 2)) : ℝ := m (glue S K h a 1) / ∑ o, m (glue S K h a o)

theorem fin_est : ∀ (S : Tree) (K : Path S → ℕ) (m : Path (Dec S K) → ℝ) (h : Path S) (a : Fin (K h + 2)),
    fin S K (est (Dec S K) m) h a = fA m h a
  | .leaf, K, m, (), a => by
    have e : ∀ a : Fin (K () + 1 + 1), ∑ w : Path (.node false 1 fun _ => .leaf), m ⟨a, w⟩ = ∑ o, m (glue .leaf K () a o) := fun a => by
      refine (sum_path _ _).trans (Finset.sum_congr rfl fun o _ => ?_)
      exact Fintype.sum_unique (ι := Unit) _
    change (∑ w : Path (.node false 1 fun _ => .leaf), m ⟨a, w⟩) / (∑ i', ∑ w : Path (.node false 1 fun _ => .leaf), m ⟨i', w⟩) = _
    simp_rw [e]; rfl
  | .node c k f, K, m, ⟨i, h⟩, a => fin_est (f i) (fun h => K ⟨i, h⟩) (fun w => m ⟨i, w⟩) h a

open Classical in

def pick (v : (h : Path S) → Fin (K h + 2) → ℝ) : Advice S K := fun h =>
  (Finset.univ.filter fun a => ∀ b, v h b ≤ v h a).min' (by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (v h) Finset.univ_nonempty
    exact ⟨a, by simpa using fun b => ha b (Finset.mem_univ b)⟩)

theorem pick_max (v : (h : Path S) → Fin (K h + 2) → ℝ) (h : Path S) (b : Fin (K h + 2)) : v h b ≤ v h (pick v h) := by
  classical
  have := Finset.min'_mem (Finset.univ.filter fun a => ∀ b, v h b ≤ v h a) (by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (v h) Finset.univ_nonempty
    exact ⟨a, by simpa using fun b => ha b (Finset.mem_univ b)⟩)
  exact (Finset.mem_filter.1 this).2 b

theorem pick_eq (v : (h : Path S) → Fin (K h + 2) → ℝ) (h : Path S) (a : Fin (K h + 2)) :
    pick v h = a ↔ (∀ b, v h b ≤ v h a) ∧ ∀ a' < a, ∃ b, v h a' < v h b := by
  classical
  constructor
  · rintro rfl
    refine ⟨pick_max v h, fun a' ha' => ?_⟩
    by_contra hc
    push Not at hc
    have : pick v h ≤ a' := Finset.min'_le _ _ (by simpa using hc)
    exact absurd ha' (not_lt.2 this)
  · rintro ⟨h1, h2⟩
    refine le_antisymm (Finset.min'_le _ _ (by simpa using h1)) ?_
    by_contra hc
    push Not at hc
    obtain ⟨b, hb⟩ := h2 _ hc
    exact absurd (pick_max v h b) (not_le.2 hb)

theorem pick_meas (h : Path S) : Measurable fun v : (h : Path S) → Fin (K h + 2) → ℝ => pick v h := by
  refine measurable_to_countable' fun a => ?_
  have e : (fun v : (h : Path S) → Fin (K h + 2) → ℝ => pick v h) ⁻¹' {a}
      = (⋂ b, {v | v h b ≤ v h a}) ∩ ⋂ a', ⋂ (_ : a' < a), ⋃ b, {v | v h a' < v h b} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
    exact pick_eq v h a
  have m : ∀ b, Measurable fun v : (h : Path S) → Fin (K h + 2) → ℝ => v h b := fun b =>
    (measurable_pi_apply b).comp (measurable_pi_apply h)
  rw [e]
  exact (MeasurableSet.iInter fun b => measurableSet_le (m b) (m a)).inter
    (.iInter fun a' => .iInter fun _ => .iUnion fun b => measurableSet_lt (m a') (m b))

def cmpF (d s : Advice S K) (g : (h : Path S) → Fin (K h + 2) → ℝ) (h : Path S) (a : Fin (K h + 2)) (o : Fin 2) : ℝ :=
  1 + ((if s h = a ∧ o = 1 then 1 else 0) + (if d h = a ∧ o = 0 then 1 else 0)) / g h a

open Classical in

def thL (d : Advice S K) (m : Path (Dec S K) → ℝ) : Par (Dec S K) :=
  if ∀ w, 0 < m w then
    ((lift S K (cmpF d (pick (fS m)) (fA m)), fac true _ (est (Dec S K) m)), (2, 3 * ∑ w, 1 / fac true _ (est (Dec S K) m) w ^ 2))
  else par0 _

theorem lift_meas {Y : Type*} [MeasurableSpace Y] {φ : Y → (h : Path S) → Fin (K h + 2) → Fin 2 → ℝ}
    (mφ : ∀ h a o, Measurable fun y => φ y h a o) (w : Path (Dec S K)) : Measurable fun y => lift S K (φ y) w := by
  obtain ⟨h, a, o, rfl⟩ := glue_surj S K w
  simp_rw [lift_glue]; exact mφ h a o

theorem thL_meas (d : Advice S K) : Measurable (thL d) := by
  have ms : MeasurableSet {m : Path (Dec S K) → ℝ | ∀ w, 0 < m w} := by
    rw [show {m : Path (Dec S K) → ℝ | ∀ w, 0 < m w} = ⋂ w, {m | 0 < m w} by ext m; simp]
    exact .iInter fun w => measurableSet_lt measurable_const (measurable_pi_apply w)
  have mG : ∀ w, Measurable fun m : Path (Dec S K) → ℝ => fac true _ (est (Dec S K) m) w := fun w => (fac_meas true _ w).comp (est_meas _)
  have m1 : ∀ h a, Measurable fun m : Path (Dec S K) → ℝ => ∑ o, m (glue S K h a o) := fun h a =>
    Finset.measurable_fun_sum _ fun o _ => measurable_pi_apply _
  have mA : ∀ h a, Measurable fun m : Path (Dec S K) → ℝ => fA m h a := fun h a =>
    (m1 h a).div (Finset.measurable_fun_sum _ fun a' _ => m1 h a')
  have mS : ∀ h a, Measurable fun m : Path (Dec S K) → ℝ => fS m h a := fun h a => (measurable_pi_apply _).div (m1 h a)
  have mP : ∀ h, Measurable fun m : Path (Dec S K) → ℝ => pick (fS m) h := fun h =>
    (pick_meas h).comp (Measurable.of_eval fun h => Measurable.of_eval fun a => mS h a)
  have mF : ∀ h a o, Measurable fun m : Path (Dec S K) → ℝ => cmpF d (pick (fS m)) (fA m) h a o := fun h a o => by
    unfold cmpF
    refine measurable_const.add (Measurable.div (Measurable.add ?_ measurable_const) (mA h a))
    refine Measurable.ite ?_ measurable_const measurable_const
    by_cases ho : o = 1
    · simp only [ho, and_true]; exact mP h (measurableSet_singleton a)
    · simp only [ho, and_false]; exact MeasurableSet.empty
  refine Measurable.ite ms ?_ measurable_const
  refine ((Measurable.of_eval (lift_meas mF)).prodMk (Measurable.of_eval mG)).prodMk (measurable_const.prodMk ?_)
  exact (Finset.measurable_fun_sum _ fun w _ => ((mG w).pow_const 2).const_div _).const_mul _

section
variable {γ : Tab (Dec S K)}

theorem cmp_sum {d s : Advice S K} {g : (h : Path S) → Fin (K h + 2) → ℝ} (g0 : ∀ h a, 0 < g h a) {y : (h : Path S) → Fin (K h + 2) → Fin 2 → ℝ}
    (ρ : (h : Path S) → Fin (K h + 2) → ℝ) (h : Path S) :
    ∑ a, ∑ o, ρ h a * (y h a o * (cmpF d s g h a o - 1)) = ρ h (s h) / g h (s h) * y h (s h) 1 + ρ h (d h) / g h (d h) * y h (d h) 0 := by
  have e : ∀ a, ∑ o, ρ h a * (y h a o * (cmpF d s g h a o - 1))
      = (if s h = a then ρ h a / g h a * y h a 1 else 0) + (if d h = a then ρ h a / g h a * y h a 0 else 0) := fun a => by
    have := (g0 h a).ne'
    rw [Fin.sum_univ_two]
    unfold cmpF
    simp only [Fin.isValue, zero_ne_one, one_ne_zero, and_false, and_true, ite_false]
    by_cases h1 : s h = a <;> by_cases h2 : d h = a <;> simp only [h1, h2, ite_true, ite_false] <;> field_simp <;> ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

theorem cmp_mean {p : Tab (Dec S K)} (hp : Rows false _ p) (hγ : Rows true _ γ) (g0 : ∀ h a, 0 < fin S K γ h a) (d s : Advice S K) :
    ∑ w, fac false _ p w * (lift S K (cmpF d s (fin S K γ)) w * fac true _ γ w)
      = 2 + ∑ h, pre false S K p h * pre true S K γ h * (succ S K p h (s h) - succ S K p h (d h)) := by
  have e1 : ∑ w, fac false _ p w * (lift S K (cmpF d s (fin S K γ)) w * fac true _ γ w)
      = ∑ w, mass p γ w + ∑ w, fac false _ p w * ((lift S K (cmpF d s (fin S K γ)) w - 1) * fac true _ γ w) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by unfold mass; ring
  have e2 : ∀ h, ∑ a, ∑ o, fac false _ p (glue S K h a o) * ((lift S K (cmpF d s (fin S K γ)) (glue S K h a o) - 1) * fac true _ γ (glue S K h a o))
      = pre false S K p h * pre true S K γ h * (1 + (succ S K p h (s h) - succ S K p h (d h))) := fun h => by
    have e3 : ∀ a o, fac false _ p (glue S K h a o) * ((lift S K (cmpF d s (fin S K γ)) (glue S K h a o) - 1) * fac true _ γ (glue S K h a o))
        = pre false S K p h * pre true S K γ h * (fin S K γ h a * (outp S K p h a o * (cmpF d s (fin S K γ) h a o - 1))) := fun a o => by
      rw [fac_false_glue, fac_true_glue, lift_glue]; ring
    simp_rw [e3, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [cmp_sum g0 (y := outp S K p) (fin S K γ) h, div_self (g0 _ _).ne', div_self (g0 _ _).ne', succ_eq, succ_eq]
    have := outp_sum hp h (d h)
    linarith
  rw [e1, mass_sum _ p γ hp hγ, sum_glue]
  simp_rw [e2]
  have e4 : ∑ h, pre false S K p h * pre true S K γ h = 1 := by
    simp_rw [← reach_pre]; exact reach_sum hp hγ
  simp_rw [mul_add, mul_one]
  rw [Finset.sum_add_distrib, e4]; ring

theorem loss_point {p π : Tab (Dec S K)} (hp : Rows false _ p) (hπ : Rows true _ π) (hγ : Rows true _ γ) (g0 : ∀ h a, 0 < fin S K γ h a)
    (d s : Advice S K) {M : Path (Dec S K) → ℝ} (hM : ∀ w, 0 ≤ M w ∧ M w ≤ fac true _ π w ∧ M w ≤ fac true _ γ w) :
    ∑ w, fac false _ p w * (lift S K (cmpF d s (fin S K γ)) w * M w) ≤ 2 + lossAt d p π := by
  have r1 : ∀ (ρ : Tab (Dec S K)), Rows true _ ρ → ∀ (r : Path S → ℝ), ∑ h, pre false S K p h * pre true S K ρ h * r h
      = ∑ w, fac false _ p w * (lift S K (fun h _ _ => r h) w * fac true _ ρ w) := fun ρ hρ r => by
    rw [sum_glue]
    refine Finset.sum_congr rfl fun h _ => ?_
    have e3 : ∀ a o, fac false _ p (glue S K h a o) * (lift S K (fun h _ _ => r h) (glue S K h a o) * fac true _ ρ (glue S K h a o))
        = pre false S K p h * pre true S K ρ h * r h * (fin S K ρ h a * outp S K p h a o) := fun a o => by
      rw [fac_false_glue, fac_true_glue, lift_glue]; ring
    simp_rw [e3, ← Finset.mul_sum, (outp_simplex S K p hp h _).2, mul_one, (fin_simplex S K ρ hρ h).2, mul_one]
  have e1 : lossAt d p π = ∑ h, pre false S K p h * pre true S K π h * regret d p h := by
    unfold lossAt; simp_rw [reach_pre]
  have c1 := cmp_mean hp hγ g0 d s
  have c2 : ∑ h, pre false S K p h * pre true S K γ h * (succ S K p h (s h) - succ S K p h (d h))
      ≤ ∑ h, pre false S K p h * pre true S K γ h * regret d p h := Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right (le_best h (s h)) _)
      (mul_nonneg (pre_unit false S K p hp h).1 (pre_unit true S K γ hγ h).1)
  rw [e1, r1 π hπ (regret d p)]
  rw [r1 γ hγ (regret d p)] at c2
  have c3 : ∑ w, fac false _ p w * (lift S K (cmpF d s (fin S K γ)) w * M w) - ∑ w, fac false _ p w * (lift S K (cmpF d s (fin S K γ)) w * fac true _ γ w)
      ≤ ∑ w, fac false _ p w * (lift S K (fun h _ _ => regret d p h) w * fac true _ π w)
        - ∑ w, fac false _ p w * (lift S K (fun h _ _ => regret d p h) w * fac true _ γ w) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (fac_nonneg false _ _ hp w)
    obtain ⟨m0, m1, m2⟩ := hM w
    obtain ⟨h, a, o, rfl⟩ := glue_surj S K w
    rw [lift_glue, lift_glue]
    have F1 : 1 ≤ cmpF d s (fin S K γ) h a o := by
      unfold cmpF
      have : 0 ≤ ((if s h = a ∧ o = 1 then (1:ℝ) else 0) + (if d h = a ∧ o = 0 then 1 else 0)) / fin S K γ h a :=
        div_nonneg (by split_ifs <;> norm_num) (g0 h a).le
      linarith
    have R0 := regret_nonneg d p h
    have R1 := regret_le_one d hp h
    set G := fac true _ γ (glue S K h a o)
    set D := fac true _ π (glue S K h a o)

    have s1 : cmpF d s (fin S K γ) h a o * (M (glue S K h a o) - G) ≤ 1 * (M (glue S K h a o) - G) :=
      mul_le_mul_of_nonpos_right F1 (by linarith)
    rw [one_mul] at s1
    refine s1.trans ?_
    rcases le_total D G with hDG | hDG
    · nlinarith
    · nlinarith
  linarith

end

theorem thL_valid {𝒳 : Type} [MeasurableSpace 𝒳] (d : Advice S K) (m : Path (Dec S K) → ℝ) : ValidFor (Loss fun _ : 𝒳 => d) (thL d m) := by
  have W0 : ∀ (μ : Measure 𝒳) p π, 0 ≤ Loss (fun _ => d) μ p π := fun μ p π => integral_nonneg fun x => lossAt_nonneg _ (p.rows x) (π.rows x)
  by_cases hm : ∀ w, 0 < m w
  swap
  · have : thL d m = par0 _ := by unfold thL; rw [ite_eq_right hm]
    rw [this]; exact valid0 W0
  set γ := est (Dec S K) m with hγ
  have rG : Rows true _ γ := est_rows _ m hm
  have eA : fA m = fin S K γ := by funext h a; exact (fin_est S K m h a).symm
  have e : thL d m = ((lift S K (cmpF d (pick (fS m)) (fin S K γ)), fac true _ γ), (2, 3 * ∑ w, 1 / fac true _ γ w ^ 2)) := by
    unfold thL; rw [ite_eq_left hm, eA]
  have G0 : ∀ w, 0 < fac true _ γ w := est_pos _ m hm
  have G1 : ∀ w, fac true _ γ w ≤ 1 := fac_le_one true _ _ rG
  have g0 : ∀ h a, 0 < fin S K γ h a := fun h a => by
    have h1 := G0 (glue S K h a 0)
    rw [fac_true_glue] at h1
    exact lt_of_le_of_ne ((fin_simplex S K γ rG h).1 a) fun h0 => by rw [← h0, mul_zero] at h1; exact lt_irrefl _ h1
  rw [e]
  refine ⟨?_, G0, G1, fun w => ?_, fun w => ?_, fun μ _ p π M mM hM => ?_⟩
  · change 0 < 3 * ∑ w, 1 / fac true _ γ w ^ 2
    have := Finset.sum_pos (fun w (_ : w ∈ Finset.univ) => (one_div_pos.2 (pow_pos (G0 w) 2))) Finset.univ_nonempty
    linarith
  · change 0 ≤ lift S K _ w
    obtain ⟨h, a, o, rfl⟩ := glue_surj S K w
    rw [lift_glue]; unfold cmpF
    have : 0 ≤ ((if pick (fS m) h = a ∧ o = 1 then (1:ℝ) else 0) + (if d h = a ∧ o = 0 then 1 else 0)) / fin S K γ h a :=
      div_nonneg (by split_ifs <;> norm_num) (g0 h a).le
    linarith
  · change lift S K _ w ≤ 3 * (∑ w, 1 / fac true _ γ w ^ 2) * fac true _ γ w
    have s1 : 1 / fac true _ γ w ^ 2 ≤ ∑ w, 1 / fac true _ γ w ^ 2 :=
      Finset.single_le_sum (f := fun w => 1 / fac true _ γ w ^ 2) (fun w _ => (one_div_pos.2 (pow_pos (G0 w) 2)).le) (Finset.mem_univ w)
    have s2 : 3 / fac true _ γ w ≤ 3 * (∑ w, 1 / fac true _ γ w ^ 2) * fac true _ γ w := by
      have h1 := mul_le_mul_of_nonneg_right s1 (G0 w).le
      have h2 : 1 / fac true _ γ w ^ 2 * fac true _ γ w = 1 / fac true _ γ w := by have := (G0 w).ne'; field_simp
      rw [h2] at h1
      calc 3 / fac true _ γ w = 3 * (1 / fac true _ γ w) := by ring
        _ ≤ 3 * ((∑ w, 1 / fac true _ γ w ^ 2) * fac true _ γ w) := by linarith
        _ = _ := by ring
    refine le_trans ?_ s2
    obtain ⟨h, a, o, rfl⟩ := glue_surj S K w
    rw [lift_glue]
    have q1 : fac true _ γ (glue S K h a o) ≤ fin S K γ h a := by
      rw [fac_true_glue]; exact mul_le_of_le_one_left (g0 h a).le (pre_unit true S K γ rG h).2
    have q2 : 3 / fin S K γ h a ≤ 3 / fac true _ γ (glue S K h a o) := div_le_div_of_nonneg_left (by norm_num) (G0 _) q1
    refine le_trans ?_ q2
    unfold cmpF
    have q3 : fin S K γ h a ≤ 1 := by
      rw [← (fin_simplex S K γ rG h).2]; exact Finset.single_le_sum (f := fin S K γ h) (fun j _ => (g0 h j).le) (Finset.mem_univ a)
    have q4 : (1:ℝ) ≤ 1 / fin S K γ h a := (le_div_iff₀ (g0 h a)).2 (by linarith)
    have q5 : ((if pick (fS m) h = a ∧ o = 1 then (1:ℝ) else 0) + (if d h = a ∧ o = 0 then 1 else 0)) / fin S K γ h a ≤ 2 / fin S K γ h a :=
      div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (g0 h a).le
    have q6 : 3 / fin S K γ h a = 1 / fin S K γ h a + 2 / fin S K γ h a := by ring
    linarith
  · change ∫ x, ∑ w, fac false _ (p.tab x) w * (lift S K _ w * M x w) ∂μ - 2 ≤ ∫ x, lossAt d (p.tab x) (π.tab x) ∂μ
    have mL : Measurable fun x => lossAt d (p.tab x) (π.tab x) := lossAt_meas (d := fun _ => d) (fun _ => measurable_const) p.meas π.meas
    have iL : Integrable (fun x => lossAt d (p.tab x) (π.tab x)) μ := Integrable.of_bound mL.aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_of_nonneg (lossAt_nonneg _ (p.rows x) (π.rows x))]; exact lossAt_le_one _ (p.rows x) (π.rows x))
    have F0 : ∀ w, 0 ≤ lift S K (cmpF d (pick (fS m)) (fin S K γ)) w := fun w => by
      obtain ⟨h, a, o, rfl⟩ := glue_surj S K w
      rw [lift_glue]; unfold cmpF
      have : 0 ≤ ((if pick (fS m) h = a ∧ o = 1 then (1:ℝ) else 0) + (if d h = a ∧ o = 0 then 1 else 0)) / fin S K γ h a :=
        div_nonneg (by split_ifs <;> norm_num) (g0 h a).le
      linarith
    have h1 : ∫ x, ∑ w, fac false _ (p.tab x) w * (lift S K (cmpF d (pick (fS m)) (fin S K γ)) w * M x w) ∂μ
        ≤ ∫ x, (2 + lossAt d (p.tab x) (π.tab x)) ∂μ :=
      integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun w _ =>
        mul_nonneg (fac_nonneg false _ _ (p.rows x) w) (mul_nonneg (F0 w) (hM x w).1)) ((integrable_const 2).add iL)
        (.of_forall fun x => loss_point (p.rows x) (π.rows x) rG g0 d _ (hM x))
    rw [integral_add (integrable_const 2) iL] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith

theorem thL_near (d : Advice S K) {p₀ π₀ : Tab (Dec S K)} (hp : Rows false _ p₀) (hπ : Rows true _ π₀)
    (pos : ∀ w, 0 < mass p₀ π₀ w) : ∃ C₀ δ₀ B g₀, Near (thL d) (mass p₀ π₀) (fac true _ π₀) (lossAt d p₀ π₀) C₀ δ₀ B g₀ := by
  set z := mass p₀ π₀ with hz
  have zg : ∀ h a o, z (glue S K h a o) = reach S K p₀ π₀ h * (fin S K π₀ h a * outp S K p₀ h a o) := fun h a o => mass_glue S K p₀ π₀ h a o
  have R0 := reach_nonneg S K p₀ π₀ hp hπ
  have Rp : ∀ h, 0 < reach S K p₀ π₀ h := fun h => lt_of_le_of_ne (R0 h) fun h0 => by
    have h1 := pos (glue S K h 0 0)
    rw [zg h 0 0, ← h0, zero_mul] at h1; exact lt_irrefl _ h1
  have Ap : ∀ h a, 0 < fin S K π₀ h a := fun h a => lt_of_le_of_ne ((fin_simplex S K π₀ hπ h).1 a) fun h0 => by
    have h1 := pos (glue S K h a 0)
    rw [zg h a 0, ← h0, zero_mul, mul_zero] at h1; exact lt_irrefl _ h1
  have rs : ∀ h a, ∑ o, z (glue S K h a o) = reach S K p₀ π₀ h * fin S K π₀ h a := fun h a => by
    simp_rw [zg, ← Finset.mul_sum, (outp_simplex S K p₀ hp h a).2, mul_one]
  have ts : ∀ h, ∑ a, ∑ o, z (glue S K h a o) = reach S K p₀ π₀ h := fun h => by
    simp_rw [rs, ← Finset.mul_sum, (fin_simplex S K π₀ hπ h).2, mul_one]
  have zA : ∀ h a, fA z h a = fin S K π₀ h a := fun h a => by
    unfold fA; rw [rs, ts, mul_div_cancel_left₀ _ (Rp h).ne']
  have zS : ∀ h a, fS z h a = succ S K p₀ h a := fun h a => by
    have h1 := (Rp h).ne'
    have h2 := (Ap h a).ne'
    unfold fS; rw [rs, zg, succ_eq]; field_simp
  have ez : ∀ w, fac true _ (est (Dec S K) z) w = fac true _ π₀ w := fun w => by
    have := est_design _ p₀ π₀ hp hπ pos 1 one_pos w
    simpa only [one_mul] using this
  have D0 : ∀ w, 0 < fac true _ π₀ w := fun w => by rw [← ez]; exact est_pos _ _ pos w

  have ap : ∀ y : Path (Dec S K), DifferentiableAt ℝ (fun m : Path (Dec S K) → ℝ => m y) z := fun y => by fun_prop
  have d1 : ∀ h a, DifferentiableAt ℝ (fun m : Path (Dec S K) → ℝ => ∑ o, m (glue S K h a o)) z := fun h a =>
    DifferentiableAt.fun_sum fun o _ => ap _
  have dA : ∀ h a, DifferentiableAt ℝ (fun m : Path (Dec S K) → ℝ => fA m h a) z := fun h a =>
    diff_div (d1 h a) (DifferentiableAt.fun_sum fun a' _ => d1 h a') (by rw [ts]; exact (Rp h).ne')
  have dS : ∀ h a, DifferentiableAt ℝ (fun m : Path (Dec S K) → ℝ => fS m h a) z := fun h a =>
    diff_div (ap _) (d1 h a) (by rw [rs]; exact (mul_pos (Rp h) (Ap h a)).ne')
  obtain ⟨C1, δ1, C10, d10, lip1⟩ := fam_lip (est_diff (Dec S K) z pos)
  obtain ⟨C2, δ2, C20, d20, lip2⟩ := fam_lip (g := fun (y : (h : Path S) × Fin (K h + 2)) m => fA m y.1 y.2) fun y => dA y.1 y.2
  obtain ⟨C3, δ3, C30, d30, lip3⟩ := fam_lip (g := fun (y : (h : Path S) × Fin (K h + 2)) m => fS m y.1 y.2) fun y => dS y.1 y.2
  obtain ⟨w₁, _, h₁⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
  obtain ⟨w₂, _, h₂⟩ := Finset.exists_min_image Finset.univ (fac true _ π₀) Finset.univ_nonempty
  set a := z w₁
  set g := fac true _ π₀ w₂
  have a0 : 0 < a := pos _
  have g0 : 0 < g := D0 _
  let C := C1 + C2 + C3
  have C0 : 0 ≤ C := by positivity
  let N : ℝ := (Fintype.card (Path (Dec S K)) : ℕ)
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨C + (4 * C / g + 2 * C), min (min δ1 (min δ2 δ3)) (min (a / 2) (g / (2 * (C + 1)))), 3 * (N * (4 / g ^ 2)), g / 2,
    by positivity, by positivity, by positivity, fun m hm => ?_⟩
  set e := ‖m - z‖ with he
  have e0 : 0 ≤ e := norm_nonneg _
  have k1 : e ≤ δ1 := hm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 : e ≤ δ2 := hm.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k3 : e ≤ δ3 := hm.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have k4 : e ≤ a / 2 := hm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k5 : e ≤ g / (2 * (C + 1)) := hm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have cl : ∀ w, |m w - z w| ≤ e := fun w => norm_le_pi_norm (m - z) w
  have pm : ∀ w, 0 < m w := fun w => by
    have h1 := (abs_le.1 (cl w)).1
    have h2 := h₁ w (Finset.mem_univ w)
    change a ≤ _ at h2
    linarith
  set γ := est (Dec S K) m with hγ
  have eq : thL d m = ((lift S K (cmpF d (pick (fS m)) (fA m)), fac true _ γ), (2, 3 * ∑ w, 1 / fac true _ γ w ^ 2)) := by
    unfold thL; rw [ite_eq_left pm]
  have gl : ∀ w, |fac true _ γ w - fac true _ π₀ w| ≤ C * e := fun w => by
    rw [← ez]; exact (lip1 m k1 w).trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) e0)
  have gA : ∀ h a, |fA m h a - fin S K π₀ h a| ≤ C * e := fun h a => by
    rw [← zA]; exact (lip2 m k2 ⟨h, a⟩).trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) e0)
  have gS : ∀ h a, |fS m h a - succ S K p₀ h a| ≤ C * e := fun h a => by
    rw [← zS]; exact (lip3 m k3 ⟨h, a⟩).trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) e0)
  have gh : C * e ≤ g / 2 := by
    have h1 : C * e ≤ (C + 1) * (g / (2 * (C + 1))) := mul_le_mul (by linarith) k5 e0 (by linarith)
    refine h1.trans (le_of_eq ?_); field_simp
  have Gg : ∀ w, g / 2 ≤ fac true _ γ w := fun w => by
    have h1 := (abs_le.1 (gl w)).1
    have h2 := h₂ w (Finset.mem_univ w)
    change g ≤ _ at h2
    linarith
  have Ag : ∀ h a, g ≤ fin S K π₀ h a := fun h a => by
    have h2 := h₂ (glue S K h a 0) (Finset.mem_univ _)
    rw [fac_true_glue] at h2
    exact h2.trans (mul_le_of_le_one_left (Ap h a).le (pre_unit true S K π₀ hπ h).2)
  have Am : ∀ h a, g / 2 ≤ fA m h a := fun h a => by linarith [(abs_le.1 (gA h a)).1, Ag h a]
  have Am0 : ∀ h a, 0 < fA m h a := fun h a => lt_of_lt_of_le (by positivity) (Am h a)
  rw [eq]
  refine ⟨?_, Gg, fun w => ?_, ?_⟩
  · change 3 * ∑ w, 1 / fac true _ γ w ^ 2 ≤ _
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ∑ w, 1 / fac true _ γ w ^ 2 ≤ ∑ _w : Path (Dec S K), 4 / g ^ 2 := Finset.sum_le_sum fun w _ => by
          rw [show 4 / g ^ 2 = 1 / (g / 2) ^ 2 by field_simp; norm_num]
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (Gg w) 2)
      _ = N * (4 / g ^ 2) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · refine (gl w).trans (mul_le_mul_of_nonneg_right ?_ e0)
    have : 0 ≤ 4 * C / g + 2 * C := by positivity
    linarith
  · change _ ≤ ∑ w, z w * lift S K (cmpF d (pick (fS m)) (fA m)) w - 2
    set s := pick (fS m) with hs
    have ratio : ∀ h a, 1 - 2 * C / g * e ≤ fin S K π₀ h a / fA m h a := fun h a => by
      rw [le_div_iff₀ (Am0 h a)]
      have h1 := (abs_le.1 (gA h a)).2
      have h2 : C * e ≤ 2 * C / g * e * fA m h a := by
        have h3 := mul_le_mul_of_nonneg_left (Am h a) (show 0 ≤ 2 * C / g * e by positivity)
        refine le_trans (le_of_eq ?_) h3; field_simp
      rw [sub_mul, one_mul]; linarith
    have mean : ∑ w, z w * lift S K (cmpF d s (fA m)) w - 2 = ∑ h, reach S K p₀ π₀ h *
        (fin S K π₀ h (s h) / fA m h (s h) * outp S K p₀ h (s h) 1 + fin S K π₀ h (d h) / fA m h (d h) * outp S K p₀ h (d h) 0 - 1) := by
      have e1 : ∑ w, z w * lift S K (cmpF d s (fA m)) w = ∑ w, z w + ∑ w, z w * (lift S K (cmpF d s (fA m)) w - 1) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ => by ring
      have e2 : ∀ h, ∑ a, ∑ o, z (glue S K h a o) * (lift S K (cmpF d s (fA m)) (glue S K h a o) - 1) = reach S K p₀ π₀ h *
          (fin S K π₀ h (s h) / fA m h (s h) * outp S K p₀ h (s h) 1 + fin S K π₀ h (d h) / fA m h (d h) * outp S K p₀ h (d h) 0) := fun h => by
        rw [← cmp_sum Am0 (y := outp S K p₀) (fin S K π₀) h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by rw [zg, lift_glue]; ring
      have e3 : ∑ w, z w = 1 := mass_sum _ p₀ π₀ hp hπ
      rw [e1, e3, sum_glue]
      simp_rw [e2, mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, reach_sum hp hπ]; ring
    rw [mean]
    have pt : ∀ h, regret d p₀ h - (4 * C / g + 2 * C) * e ≤
        fin S K π₀ h (s h) / fA m h (s h) * outp S K p₀ h (s h) 1 + fin S K π₀ h (d h) / fA m h (d h) * outp S K p₀ h (d h) 0 - 1 := fun h => by
      have y1 := outp_simplex S K p₀ hp h (s h)
      have y2 := outp_simplex S K p₀ hp h (d h)
      have u1 := succ_le_one hp h (s h)
      rw [succ_eq] at u1
      have u2 := outp_sum hp h (d h)
      have q0 : 0 ≤ 2 * C / g * e := by positivity
      have r1 := mul_le_mul_of_nonneg_right (ratio h (s h)) (y1.1 1)
      have r2 := mul_le_mul_of_nonneg_right (ratio h (d h)) (y2.1 0)
      have r3 : 2 * C / g * e * outp S K p₀ h (s h) 1 ≤ 2 * C / g * e := mul_le_of_le_one_right q0 u1
      have r4 : 2 * C / g * e * outp S K p₀ h (d h) 0 ≤ 2 * C / g * e := mul_le_of_le_one_right q0 (by linarith [y2.1 1])
      have r5 : Finset.univ.sup' Finset.univ_nonempty (succ S K p₀ h) ≤ succ S K p₀ h (s h) + 2 * C * e := by
        refine Finset.sup'_le _ _ fun b _ => ?_
        have h1 := pick_max (fS m) h b
        have h2 := (abs_le.1 (gS h b)).1
        have h3 := (abs_le.1 (gS h (s h))).2
        rw [← hs] at h1
        linarith
      have e4 : (4 * C / g + 2 * C) * e = 2 * C / g * e + 2 * C / g * e + 2 * C * e := by ring
      unfold regret
      rw [e4]
      rw [succ_eq _ _ _ _ (s h)] at r5
      rw [succ_eq _ _ _ _ (d h)]
      rw [sub_mul, one_mul] at r1 r2
      linarith
    refine le_trans ?_ (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (pt h) (R0 h))
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, reach_sum hp hπ, one_mul]
    change lossAt d p₀ π₀ - _ ≤ lossAt d p₀ π₀ - _
    have := mul_nonneg C0 e0
    nlinarith

end Full
