import Full.Rep
import Full.Soft
import Full.Envelope

/-! Bound the power of trajectory audits with a limited number of inspections. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators unitInterval

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

theorem ftv_meas {Ω : Type*} [Fintype Ω] {Y : Type*} [MeasurableSpace Y] {f g : Y → Ω → ℝ}
    (hf : ∀ w, Measurable fun x => f x w) (hg : ∀ w, Measurable fun x => g x w) :
    Measurable fun x => ftv (f x) (g x) :=
  Finset.measurable_fun_sum _ fun w _ => ((hf w).sub (hg w)).max measurable_const

structure Alt (𝒳 : Type) [MeasurableSpace 𝒳] (T : Tree) where
  b : 𝒳 → Strat T → ℝ
  s : 𝒳 → Strat T → ℝ
  p : 𝒳 → Strat T → Tab T
  mb : ∀ t, Measurable fun x => b x t
  ms : ∀ t, Measurable fun x => s x t
  mp : ∀ t, Measurable fun x => p x t
  hb : ∀ x, b x ∈ Simplex (Strat T)
  s0 : ∀ x t, 0 ≤ s x t
  hp : ∀ x t, Rows false T (p x t)

namespace Alt
variable (D : Alt 𝒳 T)

open Classical in

def loc {F : Set 𝒳} (hF : MeasurableSet F) {s₀ : 𝒳 → ℝ} (ms₀ : Measurable s₀) (s₀0 : ∀ x, 0 ≤ s₀ x)
    (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (r : ℝ) {f : 𝒳 → I → Strat T} (mf : Measurable (Function.uncurry f)) :
    Local 𝒳 (I × I) T :=
  have mG : MeasurableSet {y : 𝒳 × (I × I) | y.1 ∈ F ∨ (y.2.1 : ℝ) ≤ r} :=
    (measurable_fst hF).union (measurableSet_le
      (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)) measurable_const)
  have m1 : Measurable fun y : 𝒳 × (I × I) => (y.1, f y.1 y.2.2) :=
    measurable_fst.prodMk (mf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  { s := fun x u => if x ∈ F ∨ (u.1 : ℝ) ≤ r then s₀ x else D.s x (f x u.2)
    p := fun x u => if x ∈ F ∨ (u.1 : ℝ) ≤ r then p.tab x else D.p x (f x u.2)
    π := fun x u => if x ∈ F ∨ (u.1 : ℝ) ≤ r then π.tab x else pure T (f x u.2)
    ms := Measurable.ite mG (ms₀.comp measurable_fst) ((meas_uncurry D.ms).comp m1)
    mp := Measurable.ite mG (p.meas.comp measurable_fst) ((meas_uncurry D.mp).comp m1)
    mπ := Measurable.ite mG (π.meas.comp measurable_fst)
      ((measurable_of_countable (pure T)).comp (measurable_snd.comp m1))
    s0 := fun x u => by split_ifs; exacts [s₀0 x, D.s0 _ _]
    hp := fun x u => by split_ifs; exacts [p.rows x, D.hp _ _]
    hπ := fun x u => by split_ifs; exacts [π.rows x, pure_rows _ _] }

def cost (q : Dyn 𝒳 T) (r₀ : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  ∑ t, D.b x t * ftv (fun w => D.s x t * mass (D.p x t) (pure T t) w)
    fun w => r₀ x * mass (q.tab x) (pure T t) w

open Classical in
theorem power [StandardBorelSpace 𝒳] {n k : ℕ} (𝒜 : RunAudit 𝒳 T n k) (κ : Measure 𝒳) [SigmaFinite κ]
    {F : Set 𝒳} (hF : MeasurableSet F) (na : ∀ x, x ∉ F → κ {x} = 0) {h : 𝒳 → ℝ} (mh : Measurable h)
    (hh : Integrable h κ) (sh : ∀ x t, D.s x t ≤ h x) {s₀ : 𝒳 → ℝ} (s₀h : ∀ x, s₀ x ≤ h x)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (hμ : μ = κ.withDensity fun x => ENNReal.ofReal (s₀ x))
    (ms₀ : Measurable s₀) (s₀0 : ∀ x, 0 ≤ s₀ x) {r₀ : 𝒳 → ℝ} (mr₀ : Measurable r₀) (r₀0 : ∀ x, 0 ≤ r₀ x)
    (p q : Dyn 𝒳 T) (π : Pol 𝒳 T)
    (avg : ∀ x, x ∉ F → ∀ w, ∑ t, D.b x t * (D.s x t * mass (D.p x t) (pure T t) w)
      = s₀ x * mass (p.tab x) (π.tab x) w)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {v α : ℝ}
    (hv : r * ∫ x, ftv (fun w => s₀ x * mass (p.tab x) (π.tab x) w)
          (fun w => r₀ x * mass (q.tab x) (π.tab x) w) ∂κ +
        (1 - r) * ∫ x, (if x ∈ F then ftv (fun w => s₀ x * mass (p.tab x) (π.tab x) w)
          (fun w => r₀ x * mass (q.tab x) (π.tab x) w) else D.cost q r₀ x) ∂κ < v)
    (honest : ∀ (f : 𝒳 → I → Strat T) (mf : Measurable (Function.uncurry f)) (g : 𝒳 → I × I)
      (hg : Measurable g), 0 < (D.loc hF ms₀ s₀0 p π r mf).Z κ g → ∃ W,
      𝒜.pr ((D.loc hF ms₀ s₀0 p π r mf).start κ g) ((D.loc hF ms₀ s₀0 p π r mf).dyn g hg)
        ((D.loc hF ms₀ s₀0 p π r mf).pol g hg) {l | W < l} ≤ ENNReal.ofReal α ∧
      W ≤ ∫ x, ftv ((D.loc hF ms₀ s₀0 p π r mf).ζ x (g x))
        (fun w => r₀ x * mass (q.tab x) ((D.loc hF ms₀ s₀0 p π r mf).π x (g x)) w) ∂κ
          + |(D.loc hF ms₀ s₀0 p π r mf).Z κ g - 1|) :
    ENNReal.ofReal (r ^ k) * 𝒜.pr μ p π {l | v < l} ≤ ENNReal.ofReal α := by
  obtain ⟨f, mf, hf⟩ := sampler D.mb D.hb
  set L := D.loc hF ms₀ s₀0 p π r mf with hL
  let G : Set (I × I) := {u | (u.1 : ℝ) ≤ r}
  have mG : MeasurableSet G :=
    measurableSet_le (measurable_subtypeVal.comp measurable_fst) measurable_const
  have mfx : ∀ x, Measurable (f x) := fun x => mf.comp measurable_prodMk_left
  have fz : ∀ x u, (x ∈ F ∨ u ∈ G) → L.s x u = s₀ x ∧ L.p x u = p.tab x ∧ L.π x u = π.tab x := by
    intro x u h
    have h' : x ∈ F ∨ (u.1 : ℝ) ≤ r := h
    exact ⟨ite_eq_left h', ite_eq_left h', ite_eq_left h'⟩
  have al : ∀ x u, ¬ (x ∈ F ∨ u ∈ G) → L.s x u = D.s x (f x u.2) ∧ L.p x u = D.p x (f x u.2) ∧
      L.π x u = pure T (f x u.2) := by
    intro x u h
    have h' : ¬ (x ∈ F ∨ (u.1 : ℝ) ≤ r) := h
    exact ⟨ite_eq_right h', ite_eq_right h', ite_eq_right h'⟩
  let g : 𝒳 → I × I → ℝ := fun x u => ftv (L.ζ x u) fun w => r₀ x * mass (q.tab x) (L.π x u) w
  let c0 : 𝒳 → ℝ := fun x => ftv (fun w => s₀ x * mass (p.tab x) (π.tab x) w)
          (fun w => r₀ x * mass (q.tab x) (π.tab x) w)
  have g1 : ∀ x u, (x ∈ F ∨ u ∈ G) → g x u = c0 x := by
    intro x u h
    obtain ⟨a, b, c⟩ := fz x u h
    change ftv (fun w => L.s x u * mass (L.p x u) (L.π x u) w)
      (fun w => r₀ x * mass (q.tab x) (L.π x u) w) = c0 x
    rw [a, b, c]
  have sL : ∀ x u, L.s x u ≤ h x := by
    intro x u
    by_cases hx : x ∈ F ∨ u ∈ G
    · rw [(fz x u hx).1]; exact s₀h x
    · rw [(al x u hx).1]; exact sh x _
  have gle : ∀ x u, |g x u| ≤ h x := by
    intro x u
    rw [abs_of_nonneg (ftv_nonneg _ _)]
    refine (ftv_le_sum (fun w => mul_nonneg (L.s0 x u) (mass_nonneg (L.hp x u) (L.hπ x u) w))
      (fun w => mul_nonneg (r₀0 x) (mass_nonneg (q.rows x) (L.hπ x u) w))).trans ?_
    change ∑ w, L.s x u * mass (L.p x u) (L.π x u) w ≤ h x
    rw [← Finset.mul_sum, mass_sum _ _ _ (L.hp x u) (L.hπ x u), mul_one]; exact sL x u
  have c0le : ∀ x, |c0 x| ≤ h x := by
    intro x
    rw [← g1 x (0, 0) (Or.inr (by change ((0:I):ℝ) ≤ r; simpa using hr0))]; exact gle x _
  have mg : Measurable fun y : 𝒳 × (I × I) => g y.1 y.2 :=
    ftv_meas (fun w => L.ζ_meas w) fun w => (mr₀.comp measurable_fst).mul
      ((mass_meas w).comp ((q.meas.comp measurable_fst).prodMk L.mπ))
  have mc0 : Measurable c0 := ftv_meas (fun w => ms₀.mul (p.mass_meas π w))
    fun w => mr₀.mul (q.mass_meas π w)
  have mD : Measurable (D.cost q r₀) := by
    refine Finset.measurable_fun_sum _ fun t _ => (D.mb t).mul (ftv_meas (fun w => ?_) fun w => ?_)
    · exact (D.ms t).mul ((mass_meas w).comp ((D.mp t).prodMk measurable_const))
    · exact mr₀.mul ((mass_meas w).comp (q.meas.prodMk measurable_const))
  have Dle : ∀ x, |D.cost q r₀ x| ≤ h x := by
    intro x
    have n0 : ∀ t, 0 ≤ ftv (fun w => D.s x t * mass (D.p x t) (pure T t) w)
        fun w => r₀ x * mass (q.tab x) (pure T t) w := fun t => ftv_nonneg _ _
    have n1 : 0 ≤ D.cost q r₀ x := Finset.sum_nonneg fun t _ => mul_nonneg ((D.hb x).1 t) (n0 t)
    rw [abs_of_nonneg n1]
    have b1 : ∀ t, ftv (fun w => D.s x t * mass (D.p x t) (pure T t) w)
        (fun w => r₀ x * mass (q.tab x) (pure T t) w) ≤ h x := by
      intro t
      refine (ftv_le_sum (fun w => mul_nonneg (D.s0 x t) (mass_nonneg (D.hp x t) (pure_rows T t) w))
        (fun w => mul_nonneg (r₀0 x) (mass_nonneg (q.rows x) (pure_rows T t) w))).trans ?_
      rw [← Finset.mul_sum, mass_sum _ _ _ (D.hp x t) (pure_rows T t), mul_one]; exact sh x t
    calc _ ≤ ∑ t, D.b x t * h x := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (b1 t) ((D.hb x).1 t)
      _ = h x := by rw [← Finset.sum_mul, (D.hb x).2, one_mul]
  have inner : ∀ x, ∫ u, g x u = r * c0 x + (1 - r) * (if x ∈ F then c0 x else D.cost q r₀ x) := by
    intro x
    by_cases hx : x ∈ F
    · simp only [hx, ite_true]
      rw [integral_congr_ae (.of_forall fun u => g1 x u (Or.inl hx))]
      simp only [integral_const, probReal_univ, one_smul]; ring
    · simp only [hx, ite_false]
      have := seed_integral hr0 hr1 (mfx x) (c0 x) fun t =>
        ftv (fun w => D.s x t * mass (D.p x t) (pure T t) w) fun w => r₀ x * mass (q.tab x) (pure T t) w
      rw [hf x fun t => ftv (fun w => D.s x t * mass (D.p x t) (pure T t) w)
        fun w => r₀ x * mass (q.tab x) (pure T t) w] at this
      rw [← show _ = r * c0 x + (1 - r) * D.cost q r₀ x from this]
      refine integral_congr_ae (.of_forall fun u => ?_)
      by_cases hu : (u.1 : ℝ) ≤ r
      · change _ = if _ then _ else _
        rw [ite_eq_left hu]; exact g1 x u (Or.inr hu)
      · change _ = if _ then _ else _
        rw [ite_eq_right hu]
        obtain ⟨a, b, c⟩ := al x u (by rintro (h | h); exacts [hx h, hu h])
        change ftv (fun w => L.s x u * mass (L.p x u) (L.π x u) w)
          (fun w => r₀ x * mass (q.tab x) (L.π x u) w) = _
        rw [a, b, c]
  have ic0 : Integrable c0 κ := hh.mono' mc0.aestronglyMeasurable (.of_forall c0le)
  have mDF : Measurable fun x => if x ∈ F then c0 x else D.cost q r₀ x := mc0.ite hF mD
  have iD : Integrable (fun x => if x ∈ F then c0 x else D.cost q r₀ x) κ :=
    hh.mono' mDF.aestronglyMeasurable (.of_forall fun x => by
      by_cases hx : x ∈ F
      · simp only [hx, ite_true]; exact c0le x
      · simp only [hx, ite_false]; exact Dle x)
  have total : ∫ x, (∫ u, g x u) ∂κ < v := by
    simp_rw [inner]
    rw [integral_add (ic0.const_mul r) (iD.const_mul (1-r)), integral_const_mul, integral_const_mul]
    exact hv
  have avgL : ∀ x w, ∫ u, L.ζ x u w = s₀ x * mass (p.tab x) (π.tab x) w := by
    intro x w
    by_cases hx : x ∈ F
    · have : ∀ u, L.ζ x u w = s₀ x * mass (p.tab x) (π.tab x) w := fun u => by
        obtain ⟨a, b, c⟩ := fz x u (Or.inl hx)
        change L.s x u * mass (L.p x u) (L.π x u) w = _
        rw [a, b, c]
      simp [this]
    · have := seed_integral hr0 hr1 (mfx x) (s₀ x * mass (p.tab x) (π.tab x) w)
        fun t => D.s x t * mass (D.p x t) (pure T t) w
      rw [hf x fun t => D.s x t * mass (D.p x t) (pure T t) w, avg x hx w] at this
      have e : r * (s₀ x * mass (p.tab x) (π.tab x) w) + (1 - r) * (s₀ x * mass (p.tab x) (π.tab x) w)
          = s₀ x * mass (p.tab x) (π.tab x) w := by ring
      rw [← this.trans e]
      refine integral_congr_ae (.of_forall fun u => ?_)
      by_cases hu : (u.1 : ℝ) ≤ r
      · change _ = if _ then _ else _
        rw [ite_eq_left hu]
        obtain ⟨a, b, c⟩ := fz x u (Or.inr hu)
        change L.s x u * mass (L.p x u) (L.π x u) w = _
        rw [a, b, c]
      · change _ = if _ then _ else _
        rw [ite_eq_right hu]
        obtain ⟨a, b, c⟩ := al x u (by rintro (h | h); exacts [hx h, hu h])
        change L.s x u * mass (L.p x u) (L.π x u) w = _
        rw [a, b, c]
  have key := transfer (n := n) (k := k) 𝒜 κ (volume : Measure (I × I)) hF na L mh hh sL (p := p) (π := π)
    ms₀ s₀0 hμ mG avgL (fun x u hu => fz x u (Or.inr hu)) (fun x hx u => fz x u (Or.inl hx)) mg gle
    (fun x hx u u' => (g1 x u (Or.inl hx)).trans (g1 x u' (Or.inl hx)).symm) total
    fun f' hf' hZ => honest f mf f' hf' hZ
  have e : (volume : Measure (I × I)) G ^ k = ENNReal.ofReal (r ^ k) := by
    rw [seed_prob hr0 hr1, ENNReal.ofReal_pow hr0]
  rwa [e] at key

end Alt

def recAlt (p : Dyn 𝒳 T) (π : Pol 𝒳 T) {Θ : 𝒳 → Path T → Strat T → ℝ} (mΘ : Measurable Θ)
    (hΘ : ∀ x, Θ x ∈ Alloc T) : Alt 𝒳 T where
  b x t := bal (mass (p.tab x) (π.tab x)) (Θ x) t
  s _ _ := 1
  p x t := dis T t fun w => mass (p.tab x) (π.tab x) w * Θ x w t
  mb t := Finset.measurable_fun_sum _ fun w _ => (p.mass_meas π w).mul
    ((measurable_pi_apply t).comp ((measurable_pi_apply w).comp mΘ))
  ms _ := measurable_const
  mp t := (dis_meas T t).comp (Measurable.of_eval fun w => (p.mass_meas π w).mul
    ((measurable_pi_apply t).comp ((measurable_pi_apply w).comp mΘ)))
  hb x := by
    refine ⟨fun t => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mass_nonneg (p.rows x) (π.rows x) w) ((hΘ x w).1 t), ?_⟩
    unfold bal
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hΘ x _).2.1, mul_one]
    exact mass_sum _ _ _ (p.rows x) (π.rows x)
  s0 _ _ := zero_le_one
  hp x t := dis_rows T t _ fun w => mul_nonneg (mass_nonneg (p.rows x) (π.rows x) w) ((hΘ x w).1 t)

theorem recAlt_mass (p : Dyn 𝒳 T) (π : Pol 𝒳 T) {Θ : 𝒳 → Path T → Strat T → ℝ} (mΘ : Measurable Θ)
    (hΘ : ∀ x, Θ x ∈ Alloc T) (x : 𝒳) (t : Strat T) (w : Path T) :
    (recAlt p π mΘ hΘ).b x t * mass ((recAlt p π mΘ hΘ).p x t) (pure T t) w
      = mass (p.tab x) (π.tab x) w * Θ x w t :=
  dis_mass T t (fun w => mass (p.tab x) (π.tab x) w * Θ x w t)
    (fun w => mul_nonneg (mass_nonneg (p.rows x) (π.rows x) w) ((hΘ x w).1 t))
    (fun w h => by simp only [(hΘ x w).2.2 t h, mul_zero]) w

theorem budget_recorded [StandardBorelSpace 𝒳] (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (na : ∀ x, μ {x} = 0) (p : Dyn 𝒳 T) (π : Pol 𝒳 T) {α : ℝ} {n k : ℕ} (𝒜 : RunAudit 𝒳 T n k)
    (hon : HonestAt .recorded q μ α 𝒜) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r ^ k) *
      𝒜.pr μ p π {l | C q μ p π + r * (V .recorded q μ p π - C q μ p π) < l} ≤ ENNReal.ofReal α := by
  refine pr_Ioi_le 𝒜 _ _ ENNReal.ofReal_ne_top fun v hv => ?_
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ C q μ p π + r * (V .recorded q μ p π - C q μ p π) + ε < v :=
    ⟨(v - (C q μ p π + r * (V .recorded q μ p π - C q μ p π))) / 2, by linarith, by linarith⟩
  obtain ⟨Θ, mΘ, hΘ⟩ := exists_alloc q p π ε0
  let D := recAlt p π mΘ fun x => (hΘ x).1
  have eV : V .recorded q μ p π = ∫ x, ftv (fun w => (1:ℝ) * mass (p.tab x) (π.tab x) w)
      (fun w => (1:ℝ) * mass (q.tab x) (π.tab x) w) ∂μ := by
    simp only [one_mul]; exact tv_shared μ p q π π
  have Dc : ∀ x, D.cost q (fun _ => 1) x
      = allocCost (mass (p.tab x) (π.tab x)) (fac false T (q.tab x)) (Θ x) := by
    intro x
    refine Finset.sum_congr rfl fun t _ => ?_
    have b0 := (D.hb x).1 t
    unfold ftv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_max_zero b0, mul_sub]
    have := recAlt_mass p π mΘ (fun x => (hΘ x).1) x t w
    simp only [one_mul]
    change max (D.b x t * (D.s x t * mass (D.p x t) (pure T t) w) - _) 0 = _
    have s1 : D.s x t = 1 := rfl
    rw [s1, one_mul, this]; rfl
  have ienv : Integrable (fun x => envelope (q.tab x) (mass (p.tab x) (π.tab x))) μ :=
    Integrable.of_bound (envelope_meas q p π).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_of_nonneg (envelope_nonneg _ _)]
      exact (envelope_le_ftv _ (p.rows x) (π.rows x)).trans (ftv_le_one _ (q.rows x) (p.rows x) (π.rows x)))
  have eC : ∫ x, D.cost q (fun _ => 1) x ∂μ ≤ C q μ p π + ε := by
    have : ∫ x, D.cost q (fun _ => 1) x ∂μ ≤
        ∫ x, (envelope (q.tab x) (mass (p.tab x) (π.tab x)) + ε) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun x => ?_) (ienv.add (integrable_const ε))
        (.of_forall fun x => ?_)
      · change 0 ≤ D.cost q (fun _ => 1) x; rw [Dc]; exact allocCost_nonneg _ _ _
      · change D.cost q (fun _ => 1) x ≤ _; rw [Dc]; exact (hΘ x).2.le
    rw [integral_add ienv (integrable_const ε)] at this
    simp only [integral_const, probReal_univ, one_smul] at this
    exact this
  refine D.power 𝒜 μ (F := ∅) .empty (fun x _ => na x) (h := fun _ => 1)
    measurable_const (integrable_const _) (fun _ _ => le_rfl) (s₀ := fun _ => 1) (fun _ => le_rfl)
    (by simp) measurable_const (fun _ => zero_le_one) (r₀ := fun _ => 1) measurable_const
    (fun _ => zero_le_one) p q π (fun x _ w => ?_) hr0 hr1 (v := v) ?_ ?_
  · have : ∀ t, D.b x t * (D.s x t * mass (D.p x t) (pure T t) w)
        = mass (p.tab x) (π.tab x) w * Θ x w t := fun t => by
      have s1 : D.s x t = 1 := rfl
      rw [s1, one_mul]; exact recAlt_mass p π mΘ (fun x => (hΘ x).1) x t w
    simp_rw [this]
    rw [← Finset.mul_sum, ((hΘ x).1 w).2.1, mul_one, one_mul]
  · rw [← eV]
    simp only [Set.mem_empty_iff_false, ite_false]
    have : (1 - r) * ∫ x, D.cost q (fun _ => 1) x ∂μ ≤ (1 - r) * (C q μ p π + ε) :=
      mul_le_mul_of_nonneg_left eC (by linarith)
    have : (1 - r) * ε ≤ ε := by nlinarith
    nlinarith
  · intro f mf g hg _
    set L := D.loc .empty (measurable_const : Measurable fun _ : 𝒳 => (1:ℝ)) (fun _ => zero_le_one) p π r mf
    have s1 : ∀ x u, L.s x u = 1 := by
      intro x u
      by_cases hc : x ∈ (∅ : Set 𝒳) ∨ (u.1 : ℝ) ≤ r
      · exact ite_eq_left hc
      · exact ite_eq_right hc
    have Z1 : L.Z μ g = 1 := by simp [Local.Z, s1]
    have st : L.start μ g = μ := by
      unfold Local.start; rw [Z1]; simp [s1]
    refine ⟨V .recorded q μ (L.dyn g hg) (L.pol g hg), ?_, ?_⟩
    · rw [st]; exact hon _ _
    · rw [Z1, sub_self, abs_zero, add_zero]
      change tv (law μ _ _) (law μ _ _) ≤ _
      rw [tv_shared]
      refine le_of_eq (integral_congr_ae (.of_forall fun x => ?_))
      change ftv (mass (L.p x (g x)) (L.π x (g x))) (mass (q.tab x) (L.π x (g x)))
        = ftv (fun w => L.s x (g x) * mass (L.p x (g x)) (L.π x (g x)) w)
          (fun w => 1 * mass (q.tab x) (L.π x (g x)) w)
      simp only [s1, one_mul]

theorem joint_base [MeasurableSingletonClass 𝒳] (μ ν : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (na : ∀ x, ν {x} = 0) :
    ∃ (κ : Measure 𝒳) (F : Set 𝒳) (s₀ r₀ : 𝒳 → ℝ), IsFiniteMeasure κ ∧ MeasurableSet F ∧
      (∀ x, x ∉ F → κ {x} = 0) ∧ Measurable s₀ ∧ Measurable r₀ ∧ (∀ x, 0 ≤ s₀ x) ∧ (∀ x, 0 ≤ r₀ x) ∧
      (∀ x ∈ F, r₀ x = 0) ∧ μ = (κ.withDensity fun x => ENNReal.ofReal (s₀ x)) ∧
      ν = (κ.withDensity fun x => ENNReal.ofReal (r₀ x)) := by
  classical
  obtain ⟨S, mS, h1, h2⟩ := Measure.mutuallySingular_singularPart μ ν
  let F := Sᶜ
  have mF : MeasurableSet F := mS.compl
  let s₀ : 𝒳 → ℝ := fun x => if x ∈ F then 1 else (μ.rnDeriv ν x).toReal
  let r₀ : 𝒳 → ℝ := fun x => if x ∈ F then 0 else 1
  have ms : Measurable s₀ := measurable_const.ite mF (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have mr : Measurable r₀ := measurable_const.ite mF measurable_const
  refine ⟨μ.restrict F + ν.restrict Fᶜ, F, s₀, r₀, inferInstance, mF, fun x hx => ?_, ms, mr,
    fun x => ?_, fun x => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [_root_.add_apply, Measure.restrict_apply (measurableSet_singleton x)]
    have : ({x} ∩ F : Set 𝒳) = ∅ := by ext y; simp; rintro rfl; exact hx
    rw [this, measure_empty, zero_add]
    exact measure_mono_null (Set.Subset.refl _) (Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self (na x))
  · by_cases hx : x ∈ F
    · simp [s₀, hx]
    · simp [s₀, hx]
  · by_cases hx : x ∈ F
    · simp [r₀, hx]
    · simp [r₀, hx]
  · simp [r₀, hx]
  · rw [withDensity_add_measure]
    have a1 : (μ.restrict F).withDensity (fun x => ENNReal.ofReal (s₀ x)) = μ.restrict F := by
      refine (withDensity_congr_ae ?_).trans withDensity_one
      filter_upwards [ae_restrict_mem mF] with x hx
      simp [s₀, hx]
    have a2 : (ν.restrict Fᶜ).withDensity (fun x => ENNReal.ofReal (s₀ x)) = μ.restrict Fᶜ := by
      have b1 : (ν.restrict Fᶜ).withDensity (fun x => ENNReal.ofReal (s₀ x))
          = (ν.restrict Fᶜ).withDensity (μ.rnDeriv ν) := by
        refine withDensity_congr_ae ?_
        filter_upwards [ae_restrict_mem mF.compl, ae_restrict_of_ae (Measure.rnDeriv_lt_top μ ν)]
          with x hx hl
        have : x ∉ F := hx
        simp [s₀, this, ENNReal.ofReal_toReal hl.ne]
      have b2 := congrArg (fun m : Measure 𝒳 => m.restrict Fᶜ) (Measure.haveLebesgueDecomposition_add μ ν)
      simp only [Measure.restrict_add] at b2
      have b3 : (μ.singularPart ν).restrict Fᶜ = 0 := by
        rw [Measure.restrict_eq_zero]; simp only [F, compl_compl]; exact h1
      rw [b3, zero_add, restrict_withDensity mF.compl] at b2
      rw [b1, ← b2]
    rw [a1, a2, Measure.restrict_add_restrict_compl mF]
  · rw [withDensity_add_measure]
    have a1 : (μ.restrict F).withDensity (fun x => ENNReal.ofReal (r₀ x)) = 0 := by
      refine (withDensity_congr_ae (g := 0) ?_).trans (by simp)
      filter_upwards [ae_restrict_mem mF] with x hx
      simp [r₀, hx]
    have a2 : (ν.restrict Fᶜ).withDensity (fun x => ENNReal.ofReal (r₀ x)) = ν.restrict Fᶜ := by
      refine (withDensity_congr_ae ?_).trans withDensity_one
      filter_upwards [ae_restrict_mem mF.compl] with x hx
      have : x ∉ F := hx
      simp [r₀, this]
    rw [a1, a2, zero_add]
    refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
    change ν {x | ¬ x ∈ Fᶜ} = 0
    have : {x | ¬ x ∈ Fᶜ} = Sᶜ := by ext x; simp [F]
    rw [this]; exact h2

def genAlt {s₀ : 𝒳 → ℝ} (ms₀ : Measurable s₀) (s₀0 : ∀ x, 0 ≤ s₀ x) (p : Dyn 𝒳 T) (π ρ : Pol 𝒳 T) :
    Alt 𝒳 T where
  b x t := wt T (ρ.tab x) t
  s x t := ∑ w, s₀ x * mass (p.tab x) (π.tab x) w * ind T t w / fac true T (ρ.tab x) w
  p x t := dis T t fun w => s₀ x * mass (p.tab x) (π.tab x) w * ind T t w / fac true T (ρ.tab x) w
  mb t := (wt_meas T t).comp ρ.meas
  ms t := Finset.measurable_fun_sum _ fun w _ => ((ms₀.mul (p.mass_meas π w)).mul_const _).div
    ((fac_meas _ T w).comp ρ.meas)
  mp t := (dis_meas T t).comp (Measurable.of_eval fun w =>
    ((ms₀.mul (p.mass_meas π w)).mul_const _).div ((fac_meas _ T w).comp ρ.meas))
  hb x := ⟨wt_nonneg T _ (ρ.rows x), wt_sum T _ (ρ.rows x)⟩
  s0 x t := Finset.sum_nonneg fun w _ => div_nonneg (mul_nonneg (mul_nonneg (s₀0 x)
    (mass_nonneg (p.rows x) (π.rows x) w)) (ind_nonneg t w)) (fac_nonneg _ _ _ (ρ.rows x) w)
  hp x t := dis_rows T t _ fun w => div_nonneg (mul_nonneg (mul_nonneg (s₀0 x)
    (mass_nonneg (p.rows x) (π.rows x) w)) (ind_nonneg t w)) (fac_nonneg _ _ _ (ρ.rows x) w)

theorem genAlt_mass {s₀ : 𝒳 → ℝ} (ms₀ : Measurable s₀) (s₀0 : ∀ x, 0 ≤ s₀ x) (p : Dyn 𝒳 T)
    (π ρ : Pol 𝒳 T) (x : 𝒳) (t : Strat T) (w : Path T) :
    (genAlt ms₀ s₀0 p π ρ).s x t * mass ((genAlt ms₀ s₀0 p π ρ).p x t) (pure T t) w
      = s₀ x * mass (p.tab x) (π.tab x) w * ind T t w / fac true T (ρ.tab x) w :=
  dis_mass T t (fun w => s₀ x * mass (p.tab x) (π.tab x) w * ind T t w / fac true T (ρ.tab x) w)
    (fun w => div_nonneg (mul_nonneg (mul_nonneg (s₀0 x) (mass_nonneg (p.rows x) (π.rows x) w))
      (ind_nonneg t w)) (fac_nonneg _ _ _ (ρ.rows x) w))
    (fun w h => by change _ * ind T t w / _ = 0; rw [show ind T t w = 0 from h, mul_zero, zero_div]) w

theorem genAlt_cost {s₀ : 𝒳 → ℝ} (ms₀ : Measurable s₀) (s₀0 : ∀ x, 0 ≤ s₀ x) (p q : Dyn 𝒳 T)
    (π ρ : Pol 𝒳 T) (r₀ : 𝒳 → ℝ) (x : 𝒳) (hρ : ∀ w, 0 < fac true T (ρ.tab x) w) :
    (genAlt ms₀ s₀0 p π ρ).cost q r₀ x = ftv (fun w => s₀ x * mass (p.tab x) (π.tab x) w)
      fun w => r₀ x * mass (q.tab x) (ρ.tab x) w := by
  unfold Alt.cost ftv
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 := wt_fac T (ρ.tab x) (ρ.rows x) w
  have e : ∀ t, (genAlt ms₀ s₀0 p π ρ).b x t *
      max ((genAlt ms₀ s₀0 p π ρ).s x t * mass ((genAlt ms₀ s₀0 p π ρ).p x t) (pure T t) w
        - r₀ x * mass (q.tab x) (pure T t) w) 0
      = (wt T (ρ.tab x) t * ind T t w) * max (s₀ x * mass (p.tab x) (π.tab x) w / fac true T (ρ.tab x) w
        - r₀ x * fac false T (q.tab x) w) 0 := by
    intro t
    have h2 : max (s₀ x * mass (p.tab x) (π.tab x) w * ind T t w / fac true T (ρ.tab x) w
        - r₀ x * mass (q.tab x) (pure T t) w) 0
        = ind T t w * max (s₀ x * mass (p.tab x) (π.tab x) w / fac true T (ρ.tab x) w
          - r₀ x * fac false T (q.tab x) w) 0 := by
      rw [mul_max_zero (ind_nonneg t w)]
      congr 1
      unfold mass; ring
    rw [genAlt_mass, h2]
    exact (mul_assoc _ _ _).symm
  simp_rw [e]
  rw [← Finset.sum_mul, h1, mul_max_zero (hρ w).le]
  congr 1
  have := (hρ w).ne'
  unfold mass; field_simp

theorem ftv_scale {Ω : Type*} [Fintype Ω] {z y : Ω → ℝ} (hz : ∀ i, 0 ≤ z i) (c : ℝ) :
    ftv (fun i => c * z i) y ≤ ftv z y + |c - 1| * ∑ i, z i := by
  unfold ftv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (c - 1) * z i ≤ |c - 1| * z i := mul_le_mul_of_nonneg_right (le_abs_self _) (hz i)
  have h2 : 0 ≤ |c - 1| * z i := mul_nonneg (abs_nonneg _) (hz i)
  refine max_le ?_ (add_nonneg (le_max_right _ _) h2)
  have := le_max_left (z i - y i) 0
  nlinarith

theorem Local.generated_cost {U : Type} [MeasurableSpace U] (L : Local 𝒳 U T) (κ : Measure 𝒳) [SigmaFinite κ]
    (ν : Measure 𝒳) {r₀ : 𝒳 → ℝ} (mr₀ : Measurable r₀) (r₀0 : ∀ x, 0 ≤ r₀ x)
    (hν : ν = κ.withDensity fun x => ENNReal.ofReal (r₀ x)) (ir : Integrable r₀ κ)
    (er : ∫ x, r₀ x ∂κ = 1) (q : Dyn 𝒳 T) {g : 𝒳 → U} (hg : Measurable g)
    (iL : Integrable (fun x => L.s x (g x)) κ) (hZ : 0 < L.Z κ g) :
    V (.generated ν) q (L.start κ g) (L.dyn g hg) (L.pol g hg) ≤
      ∫ x, ftv (L.ζ x (g x)) (fun w => r₀ x * mass (q.tab x) (L.π x (g x)) w) ∂κ + |L.Z κ g - 1| := by
  have mL : Measurable fun x => L.s x (g x) := L.ms.comp (measurable_id.prodMk hg)
  have st : L.start κ g = κ.withDensity fun x => ENNReal.ofReal ((L.Z κ g)⁻¹ * L.s x (g x)) := by
    unfold Local.start
    rw [← withDensity_smul _ mL.ennreal_ofReal]
    congr 1; funext x
    exact (ENNReal.ofReal_mul (inv_nonneg.2 hZ.le)).symm
  have eZ : ∫ x, (L.Z κ g)⁻¹ * L.s x (g x) ∂κ = 1 := by
    rw [integral_const_mul]; exact inv_mul_cancel₀ hZ.ne'
  have main := tv_local κ (s := fun x => (L.Z κ g)⁻¹ * L.s x (g x)) (mL.const_mul _) mr₀
    (fun x => mul_nonneg (inv_nonneg.2 hZ.le) (L.s0 _ _)) r₀0 (iL.const_mul _) ir (eZ.trans er.symm)
    (L.dyn g hg) q (L.pol g hg) (L.pol g hg)
  rw [← hν, ← st] at main
  change tv (law (L.start κ g) _ _) (law ν q _) ≤ _
  rw [main]
  have m1 : ∀ w, Measurable fun x => L.ζ x (g x) w := fun w =>
    (L.ζ_meas w).comp (measurable_id.prodMk hg)
  have m2 : ∀ w, Measurable fun x => r₀ x * mass (q.tab x) (L.π x (g x)) w := fun w =>
    mr₀.mul (q.mass_meas (L.pol g hg) w)
  have ζsum : ∀ x, ∑ w, L.ζ x (g x) w = L.s x (g x) := fun x => by
    change ∑ w, L.s x (g x) * mass (L.p x (g x)) (L.π x (g x)) w = _
    rw [← Finset.mul_sum, mass_sum _ _ _ (L.hp _ _) (L.hπ _ _), mul_one]
  have ζ0 : ∀ x w, 0 ≤ L.ζ x (g x) w := fun x w =>
    mul_nonneg (L.s0 _ _) (mass_nonneg (L.hp _ _) (L.hπ _ _) w)
  have i1 : Integrable (fun x => ftv (L.ζ x (g x)) fun w => r₀ x * mass (q.tab x) (L.π x (g x)) w) κ :=
    iL.mono' (ftv_meas m1 m2).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (ftv_nonneg _ _)]
      exact (ftv_le_sum (ζ0 x) fun w => mul_nonneg (r₀0 x)
        (mass_nonneg (q.rows x) (L.hπ _ _) w)).trans (le_of_eq (ζsum x)))
  have num : ∀ z : ℝ, 0 < z → |z⁻¹ - 1| * z = |z - 1| := fun z hz => by
    have h1 : |z⁻¹ - 1| * z = |(z⁻¹ - 1) * z| := by rw [abs_mul, abs_of_pos hz]
    rw [h1, sub_mul, inv_mul_cancel₀ hz.ne', one_mul, abs_sub_comm]
  have i2 : Integrable (fun x => |(L.Z κ g)⁻¹ - 1| * L.s x (g x)) κ := iL.const_mul _
  have e2 : ∫ x, |(L.Z κ g)⁻¹ - 1| * L.s x (g x) ∂κ = |L.Z κ g - 1| :=
    (integral_const_mul _ _).trans (num _ hZ)
  rw [← e2, ← integral_add i1 i2]
  refine integral_mono_of_nonneg (.of_forall fun x => ftv_nonneg _ _) (i1.add i2) (.of_forall fun x => ?_)
  have h3 := ftv_scale (y := fun w => r₀ x * mass (q.tab x) (L.π x (g x)) w) (ζ0 x) (L.Z κ g)⁻¹
  rw [ζsum] at h3
  refine le_trans (le_of_eq ?_) h3
  change ftv (fun w => (L.Z κ g)⁻¹ * L.s x (g x) * mass (L.p x (g x)) (L.π x (g x)) w) _ =
    ftv (fun w => (L.Z κ g)⁻¹ * (L.s x (g x) * mass (L.p x (g x)) (L.π x (g x)) w)) _
  simp only [mul_assoc]; rfl

theorem budget_generated [StandardBorelSpace 𝒳] (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (na : ∀ x, ν {x} = 0) (q : Dyn 𝒳 T) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (p : Dyn 𝒳 T) (π : Pol 𝒳 T) {α : ℝ} {n k : ℕ} (𝒜 : RunAudit 𝒳 T n k)
    (hon : Honest (.generated ν) q α 𝒜) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r ^ k) * 𝒜.pr μ p π {l | R (.generated ν) q μ p π +
      r * (V (.generated ν) q μ p π - R (.generated ν) q μ p π) < l} ≤ ENNReal.ofReal α := by
  classical
  refine pr_Ioi_le 𝒜 _ _ ENNReal.ofReal_ne_top fun v hv => ?_
  set B := R (.generated ν) q μ p π with hB
  set V0 := V (.generated ν) q μ p π with hV0
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ B + r * (V0 - B) + 2 * ε < v :=
    ⟨(v - (B + r * (V0 - B))) / 4, by linarith, by linarith⟩
  have : Nonempty (Pol 𝒳 T) := ⟨π⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Pol 𝒳 T, tv (law μ p π) (law ν q ρ) < B + ε :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right B ε0)
  obtain ⟨ρ', c, c0, hc, close⟩ := exists_soft ρ ε0
  obtain ⟨κ, F, s₀, r₀, fκ, mF, naκ, ms₀, mr₀, s₀0, r₀0, r₀F, hμ, hν⟩ := joint_base μ ν na
  have int1 : ∀ {f : 𝒳 → ℝ} (_ : Measurable f) (_ : ∀ x, 0 ≤ f x) (m : Measure 𝒳) (_ : IsProbabilityMeasure m)
      (_ : m = κ.withDensity fun x => ENNReal.ofReal (f x)), Integrable f κ ∧ ∫ x, f x ∂κ = 1 := by
    intro f mf f0 m pm hm
    have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂κ = 1 := by
      have : m Set.univ = 1 := measure_univ
      rwa [hm, withDensity_apply _ .univ, Measure.restrict_univ] at this
    refine ⟨⟨mf.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (.of_forall f0), h1]; exact ENNReal.one_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall f0) mf.aestronglyMeasurable, h1]; rfl
  obtain ⟨is, es⟩ := int1 ms₀ s₀0 μ inferInstance hμ
  obtain ⟨ir, er⟩ := int1 mr₀ r₀0 ν inferInstance hν
  have form : ∀ ρ : Pol 𝒳 T, tv (law μ p π) (law ν q ρ) = ∫ x, ftv (fun w => s₀ x * mass (p.tab x) (π.tab x) w)
      (fun w => r₀ x * mass (q.tab x) (ρ.tab x) w) ∂κ := by
    intro ρ
    have := tv_local κ ms₀ mr₀ s₀0 r₀0 is ir (es.trans er.symm) p q π ρ
    rw [← hμ, ← hν] at this; exact this
  have iftv : ∀ ρ : Pol 𝒳 T, Integrable (fun x => ftv (fun w => s₀ x * mass (p.tab x) (π.tab x) w)
      (fun w => r₀ x * mass (q.tab x) (ρ.tab x) w)) κ := by
    intro ρ
    refine is.mono' (ftv_meas (fun w => ms₀.mul (p.mass_meas π w))
      fun w => mr₀.mul (q.mass_meas ρ w)).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (ftv_nonneg _ _)]
    refine (ftv_le_sum (fun w => mul_nonneg (s₀0 x) (mass_nonneg (p.rows x) (π.rows x) w))
      (fun w => mul_nonneg (r₀0 x) (mass_nonneg (q.rows x) (ρ.rows x) w))).trans ?_
    rw [← Finset.mul_sum, mass_sum _ _ _ (p.rows x) (π.rows x), mul_one]
  let D := genAlt ms₀ s₀0 p π ρ'
  have fp : ∀ x w, 0 < fac true T (ρ'.tab x) w := fun x w => c0.trans_le (hc x w)
  have sD : ∀ x t, D.s x t ≤ s₀ x / c := by
    intro x t
    calc D.s x t ≤ ∑ w, s₀ x * mass (p.tab x) (π.tab x) w / c := by
          refine Finset.sum_le_sum fun w _ => ?_
          have n0 := mul_nonneg (s₀0 x) (mass_nonneg (p.rows x) (π.rows x) w)
          exact div_le_div₀ n0 (mul_le_of_le_one_right n0 (ind_le_one t w)) c0 (hc x w)
      _ = s₀ x / c := by
          rw [← Finset.sum_div, ← Finset.mul_sum, mass_sum _ _ _ (p.rows x) (π.rows x), mul_one]
  have h0 : ∀ x, 0 ≤ s₀ x / c := fun x => div_nonneg (s₀0 x) c0.le
  refine D.power 𝒜 κ mF naκ (h := fun x => s₀ x + s₀ x / c) (ms₀.add (ms₀.div_const c))
    (is.add (is.div_const c)) (fun x t => (sD x t).trans (le_add_of_nonneg_left (s₀0 x)))
    (fun x => le_add_of_nonneg_right (h0 x)) hμ ms₀ s₀0 mr₀ r₀0 p q π (fun x _ w => ?_) hr0 hr1 ?_ ?_
  · have : ∀ t, D.b x t * (D.s x t * mass (D.p x t) (pure T t) w)
        = (wt T (ρ'.tab x) t * ind T t w) *
          (s₀ x * mass (p.tab x) (π.tab x) w / fac true T (ρ'.tab x) w) := fun t => by
      rw [genAlt_mass]; change wt T (ρ'.tab x) t * _ = _; ring
    simp_rw [this]
    rw [← Finset.sum_mul, wt_fac T _ (ρ'.rows x)]
    have := (fp x w).ne'
    field_simp
  · rw [← form π]
    have bound : ∫ x, (if x ∈ F then ftv (fun w => s₀ x * mass (p.tab x) (π.tab x) w)
          (fun w => r₀ x * mass (q.tab x) (π.tab x) w) else D.cost q r₀ x) ∂κ ≤ B + 2 * ε := by
      have : ∫ x, (if x ∈ F then ftv (fun w => s₀ x * mass (p.tab x) (π.tab x) w)
          (fun w => r₀ x * mass (q.tab x) (π.tab x) w) else D.cost q r₀ x) ∂κ ≤
          ∫ x, (ftv (fun w => s₀ x * mass (p.tab x) (π.tab x) w)
            (fun w => r₀ x * mass (q.tab x) (ρ.tab x) w) + ε * r₀ x) ∂κ := by
        refine integral_mono_of_nonneg (.of_forall fun x => ?_) ((iftv ρ).add (ir.const_mul ε))
          (.of_forall fun x => ?_)
        · change (0:ℝ) ≤ if x ∈ F then _ else _
          by_cases hx : x ∈ F
          · rw [ite_eq_left hx]; exact ftv_nonneg _ _
          · rw [ite_eq_right hx, genAlt_cost ms₀ s₀0 p q π ρ' r₀ x (fp x)]; exact ftv_nonneg _ _
        · beta_reduce
          by_cases hx : x ∈ F
          · rw [ite_eq_left hx, r₀F x hx]; simp
          · rw [ite_eq_right hx, genAlt_cost ms₀ s₀0 p q π ρ' r₀ x (fp x)]
            have e1 : ε * r₀ x = ∑ w, ε * (r₀ x * mass (q.tab x) (ρ.tab x) w) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, mass_sum _ _ _ (q.rows x) (ρ.rows x), mul_one]
            rw [e1]
            unfold ftv
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun w _ => ?_
            have n1 : 0 ≤ r₀ x * fac false T (q.tab x) w := mul_nonneg (r₀0 x) (fac_nonneg _ _ _ (q.rows x) w)
            have n2 : 0 ≤ ε * (r₀ x * mass (q.tab x) (ρ.tab x) w) :=
              mul_nonneg ε0.le (mul_nonneg (r₀0 x) (mass_nonneg (q.rows x) (ρ.rows x) w))
            refine max_le ?_ (add_nonneg (le_max_right _ _) n2)
            have k1 := mul_le_mul_of_nonneg_left (close x w) n1
            have k2 := le_max_left (s₀ x * mass (p.tab x) (π.tab x) w - r₀ x * mass (q.tab x) (ρ.tab x) w) 0
            unfold mass at *
            nlinarith
      rw [integral_add (iftv ρ) (ir.const_mul ε), integral_const_mul, er, ← form ρ] at this
      linarith
    have e0 : tv (law μ p π) (law ν q π) = V0 := rfl
    rw [e0]
    have : (1 - r) * _ ≤ (1 - r) * (B + 2 * ε) := mul_le_mul_of_nonneg_left bound (by linarith)
    have : (1 - r) * ε ≤ ε := by nlinarith
    nlinarith
  · intro f mf g hg hZ
    set L := D.loc mF ms₀ s₀0 p π r mf
    have sL : ∀ x, L.s x (g x) ≤ s₀ x + s₀ x / c := by
      intro x
      by_cases hx : x ∈ F ∨ ((g x).1 : ℝ) ≤ r
      · refine (le_of_eq (ite_eq_left hx)).trans (le_add_of_nonneg_right (h0 x))
      · refine (le_of_eq (ite_eq_right hx)).trans ((sD x _).trans (le_add_of_nonneg_left (s₀0 x)))
    have mL : Measurable fun x => L.s x (g x) := L.ms.comp (measurable_id.prodMk hg)
    have iL : Integrable (fun x => L.s x (g x)) κ :=
      (is.add (is.div_const c)).mono' mL.aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (L.s0 _ _)]; exact sL x)
    have pr1 := L.start_prob κ g iL hZ
    exact ⟨V (.generated ν) q (L.start κ g) (L.dyn g hg) (L.pol g hg), hon _ _ _,
      L.generated_cost κ ν mr₀ r₀0 hν ir er q hg iL hZ⟩

theorem budgetPower : BudgetPower := by
  intro 𝒳 _ _ T s q μ _ ha p π α n k 𝒜 hon r r0 r1
  cases s with
  | generated ν =>
    obtain ⟨h1, h2⟩ := ha
    exact budget_generated ν h2 q μ p π 𝒜 hon r0.le r1.le
  | recorded => exact budget_recorded q μ ha p π 𝒜 (fun p π => hon μ p π) r0.le r1.le

theorem ordinaryLimit : OrdinaryLimit := by
  intro 𝒳 _ _ T s q μ _ ha p π α n 𝒜 hon
  cases s with
  | generated ν =>
    obtain ⟨h1, h2⟩ := ha
    have := budget_generated ν h2 q μ p π 𝒜 hon le_rfl zero_le_one
    simpa [B₀] using this
  | recorded =>
    have := budget_recorded q μ ha p π 𝒜 (fun p π => hon μ p π) le_rfl zero_le_one
    simpa [B₀] using this

end Full
