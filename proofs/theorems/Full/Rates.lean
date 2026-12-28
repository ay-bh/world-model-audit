import Full.FitLoss
import Full.Decision
import Full.Order
import Full.AttainR
import Full.Gap2

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem tv_design {s : Start 𝒳} {q p : Dyn 𝒳 T} {π : Pol 𝒳 T} {μ : Measure 𝒳} [IsProbabilityMeasure μ] (hs : s.law μ = μ)
    {q₀ p₀ π₀ : Tab T} (hq : ∀ x, q.tab x = q₀) (hp : ∀ x, p.tab x = p₀) (hπ : ∀ x, π.tab x = π₀) :
    V s q μ p π = ftv (mass p₀ π₀) (mass q₀ π₀) := by
  unfold V
  rw [hs, tv_shared]
  simp_rw [hq, hp, hπ]; simp

theorem loss_design {S : Tree} {K : Path S → ℕ} (d : Advice S K) {p : Dyn 𝒳 (Dec S K)} {π : Pol 𝒳 (Dec S K)} {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {p₀ π₀ : Tab (Dec S K)} (hp : ∀ x, p.tab x = p₀) (hπ : ∀ x, π.tab x = π₀) :
    Loss (fun _ => d) μ p π = lossAt d p₀ π₀ := by
  unfold Loss; simp_rw [hp, hπ]; simp

theorem point_of (μ : Measure 𝒳) [IsProbabilityMeasure μ] : Nonempty 𝒳 := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : μ Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at this
  exact zero_ne_one this

theorem scheduledBits : ScheduledBits := by
  refine ⟨sched, fun 𝒳 _ T s hs q ⟨q₀, hq⟩ α hα => ?_, fun 𝒳 _ S K d α hα => ?_⟩
  · refine bits_rate (tv_target_nonneg s q) (thV_meas (fac false T q₀)) (fun m => thV_valid hs hq m) ?_ hα
    rintro μ _ p π ⟨h1, ⟨p₀, hp⟩, ⟨π₀, hπ⟩, pos⟩
    obtain ⟨x⟩ := point_of μ
    refine ⟨p₀, π₀, hp, hπ, ?_⟩
    rw [tv_design h1 hq hp hπ]
    exact thV_near (hp x ▸ p.rows x) (hπ x ▸ π.rows x) (hq x ▸ q.rows x) fun w => by
      have := pos x w; rwa [hp, hπ] at this
  · refine bits_rate (fun μ p π => loss_nonneg _ μ p π) (thL_meas d) (fun m => thL_valid d m) ?_ hα
    rintro μ _ p π ⟨⟨p₀, hp⟩, ⟨π₀, hπ⟩, pos⟩
    obtain ⟨x⟩ := point_of μ
    refine ⟨p₀, π₀, hp, hπ, ?_⟩
    rw [loss_design d hp hπ]
    exact thL_near d (hp x ▸ p.rows x) (hπ x ▸ π.rows x) fun w => by
      have := pos x w; rwa [hp, hπ] at this

namespace BitRule
variable {n k : ℕ} {σ : Schedule n k}

def toAudit (𝒜 : BitRule σ 𝒳 T) (h : k ≤ n) : RunAudit 𝒳 T n k where
  Seed := Unit
  mSeed := inferInstance
  ζ := Measure.dirac ()
  prob := inferInstance
  ask j hj _ := if hb : j < σ.bits then σ.run ⟨j, hb⟩ else ⟨j, hj.trans_le h⟩
  ask_meas _ _ := measurable_const
  out q := 𝒜.out (q.2.1, fun i => decide (σ.thr i < fac true T (q.2.2 ⟨i, i.2.trans_le σ.le⟩) (q.2.1 (σ.run i)).2))
  out_meas := by
    refine 𝒜.meas.comp ((measurable_fst.comp measurable_snd).prodMk (Measurable.of_eval fun i => ?_))
    have h1 : Measurable fun q : Unit × (Fin n → 𝒳 × Path T) × (Fin k → Tab T) => q.2.2 ⟨i, i.2.trans_le σ.le⟩ :=
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have h2 : Measurable fun q : Unit × (Fin n → 𝒳 × Path T) × (Fin k → Tab T) => (q.2.1 (σ.run i)).2 :=
      measurable_snd.comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
    have h3 : Measurable fun y : Tab T × Path T => fac true T y.1 y.2 := meas_uncurry fun w => fac_meas true T w
    have h4 : Measurable fun q : Unit × (Fin n → 𝒳 × Path T) × (Fin k → Tab T) =>
        fac true T (q.2.2 ⟨i, i.2.trans_le σ.le⟩) (q.2.1 (σ.run i)).2 := h3.comp (h1.prodMk h2)
    refine measurable_to_bool ?_
    have e : (fun q : Unit × (Fin n → 𝒳 × Path T) × (Fin k → Tab T) =>
        decide (σ.thr i < fac true T (q.2.2 ⟨i, i.2.trans_le σ.le⟩) (q.2.1 (σ.run i)).2)) ⁻¹' {true}
        = {q | σ.thr i < fac true T (q.2.2 ⟨i, i.2.trans_le σ.le⟩) (q.2.1 (σ.run i)).2} := by ext q; simp
    rw [e]; exact measurableSet_lt measurable_const h4

theorem fixed_replies {R A : Type} [MeasurableSpace R] [MeasurableSpace A] (𝒜 : Audit R A n k) (r : (j : ℕ) → j < k → Fin n)
    (hr : ∀ j h y, 𝒜.ask j h y = r j h) (s : 𝒜.Seed) (w : Fin n → R) (a : Fin n → A) :
    ∀ (j : ℕ) (h : j ≤ k) (i : Fin j), 𝒜.replies s w a j h i = a (r i (i.2.trans_le h))
  | 0, _, i => i.elim0
  | j+1, h, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Audit.replies, Fin.snoc_last, hr, Fin.val_last]
    · simp only [Audit.replies, Fin.snoc_castSucc]
      exact fixed_replies 𝒜 r hr s w a j _ i

theorem toAudit_pr (𝒜 : BitRule σ 𝒳 T) (h : k ≤ n) (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (E : Set ℝ) :
    (𝒜.toAudit h).pr μ p π E = 𝒜.pr μ p π E := by
  let 𝒞 := 𝒜.toAudit h
  have e : ∀ y : 𝒞.Seed × (Fin n → 𝒳 × Path T), 𝒞.run y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i))
      = 𝒜.out (y.2, fun i => bit π (σ.thr i) (y.2 (σ.run i))) := by
    intro y
    refine congrArg 𝒜.out (Prod.ext rfl (funext fun i => ?_))
    have h1 := fixed_replies 𝒞 (fun j hj => if hb : j < σ.bits then σ.run ⟨j, hb⟩ else ⟨j, hj.trans_le h⟩) (fun _ _ _ => rfl)
      y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i)) k le_rfl ⟨i, i.2.trans_le σ.le⟩
    change decide (σ.thr i < fac true T (𝒞.replies y.1 y.2 _ k le_rfl ⟨i, i.2.trans_le σ.le⟩) (y.2 (σ.run i)).2) = _
    rw [h1]
    simp only [i.2, dite_eq_left]; rfl
  change (𝒞.ζ.prod (Measure.pi fun _ : Fin n => law μ p π)) {y | 𝒞.run y.1 y.2 (fun i => (fun y : 𝒳 × Path T => π.tab y.1) (y.2 i)) ∈ E} = _
  simp_rw [e]
  have e2 : {y : 𝒞.Seed × (Fin n → 𝒳 × Path T) | 𝒜.out (y.2, fun i => bit π (σ.thr i) (y.2 (σ.run i))) ∈ E}
      = Set.univ ×ˢ {w | 𝒜.out (w, fun i => bit π (σ.thr i) (w (σ.run i))) ∈ E} := by
    ext y; simp
  rw [e2, Measure.prod_prod, measure_univ, one_mul]; rfl

end BitRule

theorem bits_shortfall {σ : (n k : ℕ) → Schedule n k} {W : Target 𝒳 T} {α β : ℝ} {𝒬 : Class 𝒳 T} (h : UniformBits σ W α 𝒬)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {p : Dyn 𝒳 T} {π : Pol 𝒳 T} (hQ : 𝒬 μ p π) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n → shortfall .all W α β n k μ p π ≤ C * rate n k := by
  obtain ⟨𝒜, h1, h2⟩ := h
  obtain ⟨C, C0, hC⟩ := h2 μ p π hQ β hβ
  refine ⟨C, C0, fun n k hk hkn => ?_⟩
  refine shortfall_le (mul_nonneg C0.le (rate_nonneg n k)) ((𝒜 n k).toAudit hkn) (fun μ' _ p' π' _ => ?_) ?_
  · rw [BitRule.toAudit_pr]; exact h1 n k μ' p' π'
  · rw [BitRule.toAudit_pr]; exact hC n k hk hkn

def mix : (T : Tree) → ℝ → ℝ → Tab T → Tab T → Tab T
  | .leaf, _, _, _, _ => ()
  | .node c k f, a, b, p, q => (show Tab (.node c k f) from
      ((if c then 0 else fun i => if a + b = 0 then p.1 i else (a * p.1 i + b * q.1 i) / (a + b)),
        fun i => if c then mix (f i) a b (p.2 i) (q.2 i) else mix (f i) (a * p.1 i) (b * q.1 i) (p.2 i) (q.2 i)))

theorem mix_rows : ∀ (T : Tree) (a b : ℝ) (p q : Tab T), 0 ≤ a → 0 ≤ b → Rows false T p → Rows false T q → Rows false T (mix T a b p q)
  | .leaf, _, _, _, _, _, _, _, _ => trivial
  | .node true k f, a, b, p, q, ha, hb, hp, hq => ⟨rfl, fun i => mix_rows (f i) a b (p.2 i) (q.2 i) ha hb (hp.2 i) (hq.2 i)⟩
  | .node false k f, a, b, p, q, ha, hb, hp, hq => by
    have h1 : p.1 ∈ Simplex _ := hp.1
    have h2 : q.1 ∈ Simplex _ := hq.1
    refine ⟨?_, fun i => mix_rows (f i) _ _ (p.2 i) (q.2 i) (mul_nonneg ha (h1.1 i)) (mul_nonneg hb (h2.1 i)) (hp.2 i) (hq.2 i)⟩
    change (fun i => if a + b = 0 then p.1 i else (a * p.1 i + b * q.1 i) / (a + b)) ∈ Simplex _
    by_cases h0 : a + b = 0
    · simp only [h0, ite_true]; exact h1
    · simp only [h0, ite_false]
      refine ⟨fun i => div_nonneg (add_nonneg (mul_nonneg ha (h1.1 i)) (mul_nonneg hb (h2.1 i))) (add_nonneg ha hb), ?_⟩
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1.2, h2.2, mul_one, mul_one, div_self h0]

theorem mix_fac : ∀ (T : Tree) (a b : ℝ) (p q : Tab T), 0 ≤ a → 0 ≤ b → Rows false T p → Rows false T q → ∀ w,
    (a + b) * fac false T (mix T a b p q) w = a * fac false T p w + b * fac false T q w
  | .leaf, a, b, _, _, _, _, _, _, _ => by change (a + b) * 1 = a * 1 + b * 1; ring
  | .node true k f, a, b, p, q, ha, hb, hp, hq, ⟨i, w⟩ => by
    have ih := mix_fac (f i) a b (p.2 i) (q.2 i) ha hb (hp.2 i) (hq.2 i) w
    change (a + b) * (1 * fac false (f i) (mix (f i) a b (p.2 i) (q.2 i)) w) = a * (1 * _) + b * (1 * _)
    rw [one_mul, one_mul, one_mul]; exact ih
  | .node false k f, a, b, p, q, ha, hb, hp, hq, ⟨i, w⟩ => by
    have h1 : p.1 ∈ Simplex _ := hp.1
    have h2 : q.1 ∈ Simplex _ := hq.1
    have ih := mix_fac (f i) (a * p.1 i) (b * q.1 i) (p.2 i) (q.2 i) (mul_nonneg ha (h1.1 i)) (mul_nonneg hb (h2.1 i)) (hp.2 i) (hq.2 i) w
    change (a + b) * ((if a + b = 0 then p.1 i else (a * p.1 i + b * q.1 i) / (a + b)) *
      fac false (f i) (mix (f i) (a * p.1 i) (b * q.1 i) (p.2 i) (q.2 i)) w) = a * (p.1 i * _) + b * (q.1 i * _)
    by_cases h0 : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha0, hb0]; ring
    · rw [ite_eq_right h0, ← mul_assoc, mul_div_cancel₀ _ h0, ih]; ring

theorem unif_atomless : ∀ x, unif {x} = 0 := fun _ => measure_singleton _

theorem step_small {M : ℝ} (hM : 0 ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 / (4 * (M + 1)) * (1 / Real.sqrt n) ∧ 1 / (4 * (M + 1)) * (1 / Real.sqrt n) ≤ 1 ∧
      n * (1 / (4 * (M + 1)) * (1 / Real.sqrt n) * M) ^ 2 ≤ 1/10 := by
  have n0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have s1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 n0
  have s0 : 0 < Real.sqrt n := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · refine mul_le_one_real ?_ (by positivity) ?_
    · rw [div_le_one (by positivity)]; linarith
    · rw [div_le_one s0]; exact s1
  · have e : (n:ℝ) * (1 / (4 * (M + 1)) * (1 / Real.sqrt n) * M) ^ 2 = (M / (4 * (M + 1))) ^ 2 := by
      have h : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
      have : (1 / (4 * (M + 1)) * (1 / Real.sqrt n) * M) ^ 2 = (M / (4 * (M + 1))) ^ 2 / Real.sqrt n ^ 2 := by field_simp
      rw [this, h]; field_simp
    rw [e]
    have h1 : M / (4 * (M + 1)) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 0 ≤ M / (4 * (M + 1)) := by positivity
    nlinarith

theorem combine {c₁ c₂ x : ℝ} {n k : ℕ} (h1 : c₁ * (1 / Real.sqrt n) ≤ x) (h2 : c₂ * (1 / k) ≤ x) : min c₁ c₂ / 2 * rate n k ≤ x := by
  have a : min c₁ c₂ * (1 / Real.sqrt n) ≤ x := (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h1
  have b : min c₁ c₂ * (1 / (k:ℝ)) ≤ x := (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h2
  unfold rate; linarith

theorem tv_sample {s : Start 𝒳} {q p : Dyn 𝒳 T} {π : Pol 𝒳 T} {μ : Measure 𝒳} [IsProbabilityMeasure μ] (hs : s.law μ = μ)
    (hq : Homog q) (hp : Homog p) (hπ : Homog π) (pos : Pos p π) {α β : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (V0 : 0 < V s q μ p π) : ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 1 ≤ n → k ≤ n → c * (1 / Real.sqrt n) ≤ shortfall .all (V s q) α β n k μ p π := by
  obtain ⟨q₀, hq⟩ := hq
  obtain ⟨p₀, hp⟩ := hp
  obtain ⟨π₀, hπ⟩ := hπ
  obtain ⟨x⟩ := point_of μ
  have rp : Rows false T p₀ := hp x ▸ p.rows x
  have rq : Rows false T q₀ := hq x ▸ q.rows x
  have rπ : Rows true T π₀ := hπ x ▸ π.rows x
  have zp : ∀ w, 0 < mass p₀ π₀ w := fun w => by have := pos x w; rwa [hp, hπ] at this
  let M : ℝ := ∑ w, |mass q₀ π₀ w - mass p₀ π₀ w| / mass p₀ π₀ w
  have t0 : ∀ w, 0 ≤ |mass q₀ π₀ w - mass p₀ π₀ w| / mass p₀ π₀ w := fun w => div_nonneg (abs_nonneg _) (zp w).le
  have M0 : 0 ≤ M := Finset.sum_nonneg fun w _ => t0 w
  have Mw : ∀ w, |mass q₀ π₀ w - mass p₀ π₀ w| ≤ M * mass p₀ π₀ w := fun w => by
    rw [← div_le_iff₀ (zp w)]; exact Finset.single_le_sum (f := fun w => |mass q₀ π₀ w - mass p₀ π₀ w| / mass p₀ π₀ w) (fun w _ => t0 w) (Finset.mem_univ w)
  refine ⟨1 / (4 * (M + 1)) * V s q μ p π, by positivity, fun n k hn hkn => ?_⟩
  obtain ⟨η0, η1, small⟩ := step_small M0 hn
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / (4 * (M + 1)) * (1 / Real.sqrt n) := ⟨_, rfl⟩
  rw [← hη] at η0 η1 small
  let p' : Dyn 𝒳 T := constRule false 𝒳 (mix T (1 - η) η p₀ q₀) (mix_rows T _ _ _ _ (by linarith) η0.le rp rq)
  have hp' : ∀ x, p'.tab x = mix T (1 - η) η p₀ q₀ := fun _ => rfl
  have me : ∀ w, mass (mix T (1 - η) η p₀ q₀) π₀ w = (1 - η) * mass p₀ π₀ w + η * mass q₀ π₀ w := fun w => by
    have h := mix_fac T (1 - η) η p₀ q₀ (by linarith) η0.le rp rq w
    rw [sub_add_cancel, one_mul] at h
    unfold mass; rw [h]; ring
  have Vp : V s q μ p' π = (1 - η) * V s q μ p π := by
    rw [tv_design hs hq hp' hπ, tv_design hs hq hp hπ]
    unfold ftv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [me, mul_max_of_nonneg _ _ (by linarith), mul_zero]
    congr 1; ring
  refine le_shortfall (fun μ p π => tv_nonneg _ _) hβ hkn fun e _ 𝒜 hon h => ?_
  have key : V s q μ p π - V s q μ p' π ≤ e := sample_lower (p' := p') (ρ := η * M) hon pos trivial (fun x w => by
    rw [hp', hp, hπ, me]
    have : (1 - η) * mass p₀ π₀ w + η * mass q₀ π₀ w - mass p₀ π₀ w = η * (mass q₀ π₀ w - mass p₀ π₀ w) := by ring
    rw [this, abs_mul, abs_of_pos η0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Mw w) η0.le) small hα hα' hβ' h
  rw [Vp] at key
  refine le_trans (le_of_eq ?_) key
  rw [hη]; ring

theorem loss_sample {S : Tree} {K : Path S → ℕ} (d : Advice S K) {p : Dyn 𝒳 (Dec S K)} {π : Pol 𝒳 (Dec S K)} {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] (hp : Homog p) (hπ : Homog π) (pos : Pos p π) {α β : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) (hβ : 0 ≤ β)
    (hβ' : β ≤ 1/4) (V0 : 0 < Loss (fun _ => d) μ p π) : ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 1 ≤ n → k ≤ n →
      c * (1 / Real.sqrt n) ≤ shortfall .all (Loss fun _ => d) α β n k μ p π := by
  obtain ⟨p₀, hp⟩ := hp
  obtain ⟨π₀, hπ⟩ := hπ
  obtain ⟨x⟩ := point_of μ
  have rp : Rows false _ p₀ := hp x ▸ p.rows x
  have rπ : Rows true _ π₀ := hπ x ▸ π.rows x
  have zp : ∀ w, 0 < mass p₀ π₀ w := fun w => by have := pos x w; rwa [hp, hπ] at this
  let M : ℝ := ∑ w, 1 / mass p₀ π₀ w
  have M0 : 0 ≤ M := Finset.sum_nonneg fun w _ => (one_div_pos.2 (zp w)).le
  have Mw : ∀ w, 1 ≤ M * mass p₀ π₀ w := fun w => by
    rw [← div_le_iff₀ (zp w)]; exact Finset.single_le_sum (f := fun w => 1 / mass p₀ π₀ w) (fun w _ => (one_div_pos.2 (zp w)).le) (Finset.mem_univ w)
  refine ⟨1 / (4 * (M + 1)) * Loss (fun _ => d) μ p π, by positivity, fun n k hn hkn => ?_⟩
  obtain ⟨η0, η1, small⟩ := step_small M0 hn
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / (4 * (M + 1)) * (1 / Real.sqrt n) := ⟨_, rfl⟩
  rw [← hη] at η0 η1 small
  let r : (h : Path S) → Fin (K h + 2) → Fin 2 → ℝ := fun h a o => (1 - η) * outp S K p₀ h a o + η * (1/2)
  have hr : ∀ h a, r h a ∈ Simplex _ := fun h a => by
    have h1 := outp_simplex S K p₀ rp h a
    refine ⟨fun o => add_nonneg (mul_nonneg (by linarith) (h1.1 o)) (by positivity), ?_⟩
    change ∑ o, ((1 - η) * outp S K p₀ h a o + η * (1/2)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1.2, Fin.sum_univ_two]; ring
  let p' : Dyn 𝒳 (Dec S K) := constRule false 𝒳 (setOut S K p₀ r) (setOut_rows S K p₀ r rp hr)
  have hp' : ∀ x, p'.tab x = setOut S K p₀ r := fun _ => rfl
  have sc : ∀ h a, succ S K (setOut S K p₀ r) h a = (1 - η) * succ S K p₀ h a + η * (1/2) := fun h a => by
    rw [succ_eq, outp_set, succ_eq]
  have reg : ∀ h, regret d (setOut S K p₀ r) h = (1 - η) * regret d p₀ h := fun h => by
    have e1 : Finset.univ.sup' Finset.univ_nonempty (succ S K (setOut S K p₀ r) h)
        = (1 - η) * Finset.univ.sup' Finset.univ_nonempty (succ S K p₀ h) + η * (1/2) := by
      refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
      · rw [sc]; exact add_le_add_left (mul_le_mul_of_nonneg_left (le_best h a) (by linarith)) _
      · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (succ S K p₀ h)
        rw [ha, ← sc]; exact le_best h a
    unfold regret; rw [e1, sc]; ring
  have Vp : Loss (fun _ => d) μ p' π = (1 - η) * Loss (fun _ => d) μ p π := by
    rw [loss_design d hp' hπ, loss_design d hp hπ]
    unfold lossAt
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [reach_setOut, reg]; ring
  refine le_shortfall (fun μ p π => loss_nonneg _ μ p π) hβ hkn fun e _ 𝒜 hon h => ?_
  have key : Loss (fun _ => d) μ p π - Loss (fun _ => d) μ p' π ≤ e := sample_lower (p' := p') (ρ := η * M) hon pos trivial (fun x w => by
    rw [hp', hp, hπ]
    obtain ⟨h, a, o, rfl⟩ := glue_surj S K w
    have m1 : mass (setOut S K p₀ r) π₀ (glue S K h a o) - mass p₀ π₀ (glue S K h a o)
        = η * (reach S K p₀ π₀ h * fin S K π₀ h a * (1/2 - outp S K p₀ h a o)) := by
      rw [mass_glue, mass_glue, reach_setOut, outp_set]
      change _ * (_ * ((1 - η) * outp S K p₀ h a o + η * (1/2))) - _ = _
      ring
    have R1 : reach S K p₀ π₀ h ≤ 1 := by
      rw [← reach_sum rp rπ]; exact Finset.single_le_sum (f := reach S K p₀ π₀) (fun h _ => reach_nonneg S K p₀ π₀ rp rπ h) (Finset.mem_univ h)
    have A0 := (fin_simplex S K π₀ rπ h).1 a
    have A1 : fin S K π₀ h a ≤ 1 := by
      rw [← (fin_simplex S K π₀ rπ h).2]; exact Finset.single_le_sum (f := fin S K π₀ h) (fun a _ => (fin_simplex S K π₀ rπ h).1 a) (Finset.mem_univ a)
    have O0 := (outp_simplex S K p₀ rp h a).1 o
    have O1 : outp S K p₀ h a o ≤ 1 := by
      rw [← (outp_simplex S K p₀ rp h a).2]; exact Finset.single_le_sum (f := outp S K p₀ h a) (fun o _ => (outp_simplex S K p₀ rp h a).1 o) (Finset.mem_univ o)
    rw [m1, abs_mul, abs_of_pos η0, mul_assoc η M]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (Mw _)) η0.le
    have q0 := mul_nonneg (reach_nonneg S K p₀ π₀ rp rπ h) A0
    rw [abs_mul, abs_of_nonneg q0]
    exact mul_le_one_real (mul_le_one_real R1 A0 A1) (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)) small hα hα' hβ' h
  rw [Vp] at key
  refine le_trans (le_of_eq ?_) key
  rw [hη]; ring

theorem decisionRates : DecisionRates := by
  intro S K d p π hp hπ pos α β hα hα' hβ hβ' L0
  obtain ⟨c, c0, hc⟩ := loss_sample (μ := unif) d hp hπ pos hα hα' hβ.le hβ' L0
  obtain ⟨σ, _, h2⟩ := scheduledBits
  obtain ⟨C, C0, hC⟩ := bits_shortfall (h2 unitInterval S K d α hα) (μ := unif) (p := p) (π := π) ⟨hp, hπ, pos⟩ hβ
  refine ⟨min c (Loss (fun _ => d) unif p π / 2) / 2, C, by positivity, C0, fun n k hk hkn => ⟨combine (hc n k (hk.trans hkn) hkn) ?_, hC n k hk hkn⟩⟩
  refine le_shortfall (fun μ p π => loss_nonneg _ μ p π) hβ.le hkn fun e _ 𝒜 hon h => ?_
  have := inspect_lower (W := Loss fun _ : unitInterval => d) (μ := unif) (p := p) (π := π) (𝒜 := 𝒜) hk (B := 0) (fun r r0 r1 => by
    have := decision_power (d := fun _ => d) (fun _ => measurable_const) unif unif_atomless p π 𝒜 hon r0.le r1.le
    simpa only [zero_add, sub_zero] using this) hα hα' hβ' h
  simpa only [sub_zero] using this

end Full
