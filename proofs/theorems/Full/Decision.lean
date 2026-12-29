import Full.DecTree

/-! Limits on detecting decision loss from ordinary logs and controller inspections. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators unitInterval

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {S : Tree} {K : Path S → ℕ}

def decLoc {d : 𝒳 → Advice S K} (md : ∀ h, Measurable fun x => d x h) (p : Dyn 𝒳 (Dec S K)) (π : Pol 𝒳 (Dec S K))
    (r : ℝ) {f : 𝒳 → I → Advice S K} (mf : Measurable (Function.uncurry f)) : Local 𝒳 (I × I) (Dec S K) :=
  have mG : MeasurableSet {y : 𝒳 × (I × I) | (y.2.1 : ℝ) ≤ r} := measurableSet_le
    (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)) measurable_const
  have m1 : Measurable fun y : 𝒳 × (I × I) => f y.1 y.2.2 :=
    mf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have mp : Measurable fun y : 𝒳 × (I × I) => p.tab y.1 := p.meas.comp measurable_fst
  have mπ : Measurable fun y : 𝒳 × (I × I) => π.tab y.1 := π.meas.comp measurable_fst
  have m2 : Measurable fun y : 𝒳 × (I × I) => drawOut (d y.1) (f y.1 y.2.2) (p.tab y.1) :=
    Measurable.of_eval fun h => Measurable.of_eval fun a => Measurable.of_eval fun o => by
      have mg : Measurable fun y : 𝒳 × (I × I) => f y.1 y.2.2 h := (measurable_pi_apply h).comp m1
      have me : MeasurableSet {y : 𝒳 × (I × I) | f y.1 y.2.2 h = a} := mg (measurableSet_singleton a)
      have mk : MeasurableSet {y : 𝒳 × (I × I) | a = d y.1 h} :=
        measurableSet_eq_fun measurable_const ((md h).comp measurable_fst)
      exact Measurable.ite me ((outp_meas S K h a o).comp mp) (Measurable.ite mk measurable_const measurable_const)
  have m3 : Measurable fun y : 𝒳 × (I × I) => drawFin (S := S) (K := K) (f y.1 y.2.2) :=
    (measurable_of_countable (drawFin (S := S) (K := K))).comp m1
  { s := fun _ _ => 1
    p := fun x u => if (u.1 : ℝ) ≤ r then p.tab x else setOut S K (p.tab x) (drawOut (d x) (f x u.2) (p.tab x))
    π := fun x u => if (u.1 : ℝ) ≤ r then π.tab x else setFin S K (π.tab x) (drawFin (f x u.2))
    ms := measurable_const
    mp := Measurable.ite mG mp ((setOut_meas S K).comp (mp.prodMk m2))
    mπ := Measurable.ite mG mπ ((setFin_meas S K).comp (mπ.prodMk m3))
    s0 := fun _ _ => zero_le_one
    hp := fun x u => by
      split_ifs
      exacts [p.rows x, setOut_rows S K _ _ (p.rows x) fun h a => drawOut_simplex _ _ (p.rows x) h a]
    hπ := fun x u => by
      split_ifs
      exacts [π.rows x, setFin_rows S K _ _ (π.rows x) fun h => drawFin_simplex _ h] }

theorem decision_power [StandardBorelSpace 𝒳] {d : 𝒳 → Advice S K} (md : ∀ h, Measurable fun x => d x h)
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (na : ∀ x, μ {x} = 0) (p : Dyn 𝒳 (Dec S K)) (π : Pol 𝒳 (Dec S K))
    {α : ℝ} {n k : ℕ} (𝒜 : RunAudit 𝒳 (Dec S K) n k) (hon : HonestOn .all (Loss d) α 𝒜) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r ^ k) * 𝒜.pr μ p π {l | r * Loss d μ p π < l} ≤ ENNReal.ofReal α := by
  refine pr_Ioi_le 𝒜 _ _ ENNReal.ofReal_ne_top fun v hv => ?_
  obtain ⟨f, mf, hf⟩ := sampler (S := Advice S K) (b := fun x => draw (π.tab x))
    (fun g => (draw_meas g).comp π.meas) (fun x => draw_simplex (π.rows x))
  set L := decLoc md p π r mf with hL
  let G : Set (I × I) := {u | (u.1 : ℝ) ≤ r}
  have mG : MeasurableSet G := measurableSet_le (measurable_subtypeVal.comp measurable_fst) measurable_const
  have mfx : ∀ x, Measurable (f x) := fun x => mf.comp measurable_prodMk_left
  let g : 𝒳 → I × I → ℝ := fun x u => lossAt (d x) (L.p x u) (L.π x u)
  have mdx : ∀ h, Measurable fun y : 𝒳 × (I × I) => d y.1 h := fun h => (md h).comp measurable_fst
  have mg : Measurable fun y : 𝒳 × (I × I) => g y.1 y.2 := lossAt_meas mdx L.mp L.mπ
  have gle : ∀ x u, |g x u| ≤ (1:ℝ) := fun x u => by
    rw [abs_of_nonneg (lossAt_nonneg _ (L.hp x u) (L.hπ x u))]; exact lossAt_le_one _ (L.hp x u) (L.hπ x u)
  have avg : ∀ x w, ∫ u, L.ζ x u w = 1 * mass (p.tab x) (π.tab x) w := by
    intro x w
    have h1 := seed_integral hr0 hr1 (mfx x) (mass (p.tab x) (π.tab x) w) fun t =>
      mass (setOut S K (p.tab x) (drawOut (d x) t (p.tab x))) (setFin S K (π.tab x) (drawFin t)) w
    rw [hf x fun t => mass (setOut S K (p.tab x) (drawOut (d x) t (p.tab x))) (setFin S K (π.tab x) (drawFin t)) w,
      draw_avg (π.rows x)] at h1
    have e : r * mass (p.tab x) (π.tab x) w + (1 - r) * mass (p.tab x) (π.tab x) w = 1 * mass (p.tab x) (π.tab x) w := by ring
    rw [← h1.trans e]
    refine integral_congr_ae (.of_forall fun u => ?_)
    change 1 * mass (if (u.1 : ℝ) ≤ r then _ else _) (if (u.1 : ℝ) ≤ r then _ else _) w = _
    by_cases hu : (u.1 : ℝ) ≤ r
    · simp only [hu, ite_true, one_mul]
    · simp only [hu, ite_false, one_mul]
  have inner : ∀ x, ∫ u, g x u = r * lossAt (d x) (p.tab x) (π.tab x) := by
    intro x
    have h1 := seed_integral hr0 hr1 (mfx x) (lossAt (d x) (p.tab x) (π.tab x)) fun _ => (0:ℝ)
    rw [integral_zero, mul_zero, add_zero] at h1
    rw [← h1]
    refine integral_congr_ae (.of_forall fun u => ?_)
    change lossAt (d x) (if (u.1 : ℝ) ≤ r then _ else _) (if (u.1 : ℝ) ≤ r then _ else _) = _
    by_cases hu : (u.1 : ℝ) ≤ r
    · simp only [hu, ite_true]
    · simp only [hu, ite_false]; exact draw_loss _ _ (p.rows x) _
  have total : ∫ x, (∫ u, g x u) ∂μ < v := by
    simp_rw [inner]; rw [integral_const_mul]; exact hv
  have Z1 : ∀ f', L.Z μ f' = 1 := fun f' => by
    change ∫ _x, (1:ℝ) ∂μ = 1; simp
  have hμ : μ = μ.withDensity fun _ => ENNReal.ofReal 1 := by simp
  have st : ∀ f', L.start μ f' = μ := fun f' => by
    unfold Local.start; rw [Z1]
    change ENNReal.ofReal 1⁻¹ • μ.withDensity (fun _ => ENNReal.ofReal 1) = μ
    simp
  have hh : ∀ (f' : 𝒳 → I × I) (hf' : Measurable f'), 0 < L.Z μ f' → ∃ W,
      𝒜.pr (L.start μ f') (L.dyn f' hf') (L.pol f' hf') {l | W < l} ≤ ENNReal.ofReal α ∧
      W ≤ ∫ x, g x (f' x) ∂μ + |L.Z μ f' - 1| := by
    intro f' hf' _
    refine ⟨Loss d μ (L.dyn f' hf') (L.pol f' hf'), ?_, ?_⟩
    · rw [st]; exact hon _ _ _ trivial
    · rw [Z1, sub_self, abs_zero, add_zero]; exact le_rfl
  have keep : ∀ x, ∀ u ∈ G, L.s x u = 1 ∧ L.p x u = p.tab x ∧ L.π x u = π.tab x := fun x u hu => by
    have hu' : (u.1 : ℝ) ≤ r := hu
    exact ⟨rfl, ite_eq_left hu', ite_eq_left hu'⟩
  have key := transfer (n := n) (k := k) 𝒜 μ (volume : Measure (I × I)) (F := ∅) .empty (fun x _ => na x) L (h := fun _ => 1)
    measurable_const (integrable_const _) (fun _ _ => le_rfl) (μ := μ) (p := p) (π := π) (s₀ := fun _ => 1) measurable_const
    (fun _ => zero_le_one) hμ mG avg keep (fun x hx => absurd hx (Set.notMem_empty x)) mg gle
    (fun x hx => absurd hx (Set.notMem_empty x)) total (α := α) hh
  have e : (volume : Measure (I × I)) G ^ k = ENNReal.ofReal (r ^ k) := by
    rw [seed_prob hr0 hr1, ENNReal.ofReal_pow hr0]
  rwa [e] at key

theorem decisionPower : DecisionPower := by
  intro 𝒳 _ _ S K d md μ _ na p π α n k 𝒜 hon r r0 r1
  exact decision_power md μ na p π 𝒜 hon r0.le r1.le

theorem loss_nonneg (d : 𝒳 → Advice S K) (μ : Measure 𝒳) (p : Dyn 𝒳 (Dec S K)) (π : Pol 𝒳 (Dec S K)) : 0 ≤ Loss d μ p π :=
  integral_nonneg fun x => lossAt_nonneg _ (p.rows x) (π.rows x)

theorem decisionOrdinary : DecisionOrdinary := by
  intro 𝒳 _ _ S K d md μ _ p π
  refine ⟨loss_nonneg d μ p π, fun na α n 𝒜 hon => ?_⟩
  have h := decision_power md μ na p π 𝒜 hon le_rfl zero_le_one
  simpa using h

theorem decisionCount : DecisionCount := by
  intro 𝒳 _ _ S K d md μ _ na p π α β n k 𝒜 hon D₀ h0 h1 hα hαβ hpow
  set v := Loss d μ p π
  have d2 : 0 < v := h0.trans h1
  let r : ℝ := D₀ / v
  have r0 : 0 < r := div_pos h0 d2
  have key := decisionPower 𝒳 S K d md μ na p π α n k 𝒜 hon r r0 ((div_lt_one d2).2 h1)
  have e : r * v = D₀ := div_mul_cancel₀ _ d2.ne'
  change ENNReal.ofReal (r^k) * 𝒜.pr μ p π {l | r * v < l} ≤ _ at key
  rw [e] at key
  have h3 := (mul_le_mul_of_nonneg_left hpow (zero_le (a := ENNReal.ofReal (r^k)))).trans key
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hα.le] at h3
  have b0 : 0 < 1 - β := by linarith
  rw [div_le_iff₀ (Real.log_pos ((one_lt_div h0).2 h1)), ← Real.log_pow]
  refine Real.log_le_log (by positivity) ?_
  have e2 : v / D₀ = r⁻¹ := by simp only [r]; rw [inv_div]
  rw [e2, inv_pow, div_le_iff₀ hα, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

end Full
