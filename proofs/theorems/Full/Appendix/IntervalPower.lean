import Full.Appendix.IntervalMeas

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators unitInterval

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {S : Tree} {l u : ℝ} {d : 𝒳 → Advice S fun _ => 0}

theorem fl_ok {μ : Measure 𝒳} {p : Dyn 𝒳 (Bin S)} {π : Pol 𝒳 (Bin S)} (hg : Guaranteed l u d μ p π) (x : 𝒳) :
    flOk l u (d x) (π.tab x) := fun h => by
  have := hg x h
  rwa [fl_lastAct] at this

theorem fl_guar {μ : Measure 𝒳} {p : Dyn 𝒳 (Bin S)} {π : Pol 𝒳 (Bin S)} (h : ∀ x, flOk l u (d x) (π.tab x)) :
    Guaranteed l u d μ p π := fun x k => by rw [fl_lastAct]; exact h x k

def flM (l u : ℝ) (d : Advice S fun _ => 0) (p π : Tab (Bin S)) : ℝ :=
  ∑ h, reach S (fun _ => 0) p π h * boundAt l u d p π h

theorem flM_meas (md : ∀ h, Measurable fun x => d x h) (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)) :
    Measurable fun x => flM l u (d x) (p.tab x) (π.tab x) := by
  unfold flM
  refine Finset.measurable_fun_sum _ fun h _ => ((reach_meas S _ h).comp (p.meas.prodMk π.meas)).mul ?_
  have e : (fun x => boundAt l u (d x) (p.tab x) (π.tab x) h) = fun x => flB l u (flA (d x) (π.tab x) h)
      (flV (d x) (p.tab x) h) (flV' (d x) (p.tab x) h) := funext fun x => fl_boundAt (π.rows x) h
  rw [e]; exact flB_meas md p.meas π.meas h

theorem fl_bound_nonneg (d : Advice S fun _ => 0) (p π : Tab (Bin S)) (h : Path S) : 0 ≤ boundAt l u d p π h :=
  le_max_right _ _

theorem flM_nonneg (d : Advice S fun _ => 0) {p π : Tab (Bin S)} (hp : Rows false _ p) (hπ : Rows true _ π) :
    0 ≤ flM l u d p π := Finset.sum_nonneg fun h _ => mul_nonneg (reach_nonneg S _ p π hp hπ h) (fl_bound_nonneg d p π h)

theorem flM_le (l0 : 0 < l) (u1 : u < 1) {d : Advice S fun _ => 0} {p π : Tab (Bin S)} (hp : Rows false _ p)
    (hπ : Rows true _ π) (ok : flOk l u d π) : flM l u d p π ≤ lossAt d p π :=
  Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by
    rw [fl_boundAt hπ, fl_regret]
    exact flB_le l0 u1 (ok h) (flV_mem hp h _) (flV_mem hp h _)) (reach_nonneg S _ p π hp hπ h)

theorem fl_loss_int (md : ∀ h, Measurable fun x => d x h) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)) : Integrable (fun x => lossAt (d x) (p.tab x) (π.tab x)) μ :=
  unit_int (lossAt_meas md p.meas π.meas)
    (fun x => ⟨lossAt_nonneg _ (p.rows x) (π.rows x), lossAt_le_one _ (p.rows x) (π.rows x)⟩) μ

theorem flM_int (md : ∀ h, Measurable fun x => d x h) (l0 : 0 < l) (u1 : u < 1) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)) (ok : ∀ x, flOk l u (d x) (π.tab x)) :
    Integrable (fun x => flM l u (d x) (p.tab x) (π.tab x)) μ :=
  unit_int (flM_meas md p π) (fun x => ⟨flM_nonneg _ (p.rows x) (π.rows x),
    (flM_le l0 u1 (p.rows x) (π.rows x) (ok x)).trans (lossAt_le_one _ (p.rows x) (π.rows x))⟩) μ

theorem fl_bound_le_loss (md : ∀ h, Measurable fun x => d x h) (l0 : 0 < l) (u1 : u < 1) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)) (ok : ∀ x, flOk l u (d x) (π.tab x)) :
    meanBound l u d μ p π ≤ Loss d μ p π :=
  integral_mono (flM_int md l0 u1 μ p π ok) (fl_loss_int md μ p π) fun x => flM_le l0 u1 (p.rows x) (π.rows x) (ok x)

theorem fl_bound_nonneg' (μ : Measure 𝒳) (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)) : 0 ≤ meanBound l u d μ p π :=
  integral_nonneg fun x => flM_nonneg _ (p.rows x) (π.rows x)

def flLoc (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (md : ∀ h, Measurable fun x => d x h) (p : Dyn 𝒳 (Bin S))
    (π : Pol 𝒳 (Bin S)) (ok : ∀ x, flOk l u (d x) (π.tab x)) (r : ℝ) {f : 𝒳 → I → Path S → Fin 2}
    (mf : Measurable (Function.uncurry f)) : Local 𝒳 (I × I) (Bin S) :=
  have mG : MeasurableSet {y : 𝒳 × (I × I) | (y.2.1 : ℝ) ≤ r} := measurableSet_le
    (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)) measurable_const
  have m1 : Measurable fun y : 𝒳 × (I × I) => f y.1 y.2.2 :=
    mf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have mp : Measurable fun y : 𝒳 × (I × I) => p.tab y.1 := p.meas.comp measurable_fst
  have mπ : Measurable fun y : 𝒳 × (I × I) => π.tab y.1 := π.meas.comp measurable_fst
  have mdx : ∀ h, Measurable fun y : 𝒳 × (I × I) => d y.1 h := fun h => (md h).comp measurable_fst
  { s := fun _ _ => 1
    p := fun x t => if (t.1 : ℝ) ≤ r then p.tab x else flp l u (d x) (p.tab x) (π.tab x) (f x t.2)
    π := fun x t => if (t.1 : ℝ) ≤ r then π.tab x else flπ l u (d x) (π.tab x) (f x t.2)
    ms := measurable_const
    mp := Measurable.ite mG mp (flp_meas mdx mp mπ m1)
    mπ := Measurable.ite mG mπ (flπ_meas mdx mπ m1)
    s0 := fun _ _ => zero_le_one
    hp := fun x t => by
      split_ifs
      exacts [p.rows x, setOut_rows S _ _ _ (p.rows x) fun h a => flOut_simplex l0 lu u1 (p.rows x) (ok x) _ h a]
    hπ := fun x t => by
      split_ifs
      exacts [π.rows x, setFin_rows S _ _ _ (π.rows x) fun h => flAct_simplex l0 lu u1 _ h] }

theorem fl_power [StandardBorelSpace 𝒳] (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (md : ∀ h, Measurable fun x => d x h)
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (na : ∀ x, μ {x} = 0) (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S))
    (hg : Guaranteed l u d μ p π) {α : ℝ} {n k : ℕ} (𝒜 : RunAudit 𝒳 (Bin S) n k)
    (hon : HonestOn (Guaranteed l u d) (Loss d) α 𝒜) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r ^ k) * 𝒜.pr μ p π {z | (1 - r) * meanBound l u d μ p π + r * Loss d μ p π < z}
      ≤ ENNReal.ofReal α := by
  have ok := fl_ok hg
  refine pr_Ioi_le 𝒜 _ _ ENNReal.ofReal_ne_top fun v hv => ?_
  obtain ⟨f, mf, hf⟩ := sampler (S := Path S → Fin 2) (b := fun x => flDraw l u (d x) (π.tab x))
    (fun g => flDraw_meas md π.meas g) (fun x => flDraw_simplex (π.rows x) (ok x))
  set L := flLoc l0 lu u1 md p π ok r mf with hL
  let G : Set (I × I) := {t | (t.1 : ℝ) ≤ r}
  have mG : MeasurableSet G := measurableSet_le (measurable_subtypeVal.comp measurable_fst) measurable_const
  have mfx : ∀ x, Measurable (f x) := fun x => mf.comp measurable_prodMk_left
  let g : 𝒳 → I × I → ℝ := fun x t => lossAt (d x) (L.p x t) (L.π x t)
  have mdx : ∀ h, Measurable fun y : 𝒳 × (I × I) => d y.1 h := fun h => (md h).comp measurable_fst
  have mg : Measurable fun y : 𝒳 × (I × I) => g y.1 y.2 := lossAt_meas mdx L.mp L.mπ
  have gle : ∀ x t, |g x t| ≤ (1:ℝ) := fun x t => by
    rw [abs_of_nonneg (lossAt_nonneg _ (L.hp x t) (L.hπ x t))]; exact lossAt_le_one _ (L.hp x t) (L.hπ x t)
  have avg : ∀ x w, ∫ t, L.ζ x t w = 1 * mass (p.tab x) (π.tab x) w := by
    intro x w
    have h1 := seed_integral hr0 hr1 (mfx x) (mass (p.tab x) (π.tab x) w) fun t =>
      mass (flp l u (d x) (p.tab x) (π.tab x) t) (flπ l u (d x) (π.tab x) t) w
    rw [hf x fun t => mass (flp l u (d x) (p.tab x) (π.tab x) t) (flπ l u (d x) (π.tab x) t) w,
      fl_avg l0 lu u1 (p.rows x) (π.rows x) (ok x)] at h1
    have e : r * mass (p.tab x) (π.tab x) w + (1 - r) * mass (p.tab x) (π.tab x) w = 1 * mass (p.tab x) (π.tab x) w := by ring
    rw [← h1.trans e]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change 1 * mass (if (t.1 : ℝ) ≤ r then _ else _) (if (t.1 : ℝ) ≤ r then _ else _) w = _
    by_cases hu : (t.1 : ℝ) ≤ r
    · simp only [hu, ite_true, one_mul]
    · simp only [hu, ite_false, one_mul]
  have inner : ∀ x, ∫ t, g x t = r * lossAt (d x) (p.tab x) (π.tab x) + (1 - r) * flM l u (d x) (p.tab x) (π.tab x) := by
    intro x
    have h1 := seed_integral hr0 hr1 (mfx x) (lossAt (d x) (p.tab x) (π.tab x)) fun t =>
      lossAt (d x) (flp l u (d x) (p.tab x) (π.tab x) t) (flπ l u (d x) (π.tab x) t)
    rw [hf x fun t => lossAt (d x) (flp l u (d x) (p.tab x) (π.tab x) t) (flπ l u (d x) (π.tab x) t),
      fl_loss l0 lu u1 (p.rows x) (π.rows x) (ok x)] at h1
    refine Eq.trans ?_ h1
    refine integral_congr_ae (.of_forall fun t => ?_)
    change lossAt (d x) (if (t.1 : ℝ) ≤ r then _ else _) (if (t.1 : ℝ) ≤ r then _ else _) = _
    by_cases hu : (t.1 : ℝ) ≤ r
    · simp only [hu, ite_true]
    · simp only [hu, ite_false]
  have total : ∫ x, (∫ t, g x t) ∂μ < v := by
    simp_rw [inner]
    rw [integral_add ((fl_loss_int md μ p π).const_mul r) ((flM_int md l0 u1 μ p π ok).const_mul (1 - r)),
      integral_const_mul, integral_const_mul, add_comm]
    exact hv
  have Z1 : ∀ f', L.Z μ f' = 1 := fun f' => by
    change ∫ _x, (1:ℝ) ∂μ = 1; simp
  have hμ : μ = μ.withDensity fun _ => ENNReal.ofReal 1 := by simp
  have st : ∀ f', L.start μ f' = μ := fun f' => by
    unfold Local.start; rw [Z1]
    change ENNReal.ofReal 1⁻¹ • μ.withDensity (fun _ => ENNReal.ofReal 1) = μ
    simp
  have okL : ∀ x t, flOk l u (d x) (L.π x t) := fun x t => by
    change flOk l u (d x) (if (t.1 : ℝ) ≤ r then π.tab x else flπ l u (d x) (π.tab x) (f x t.2))
    split_ifs
    exacts [ok x, flπ_ok lu _]
  have hh : ∀ (f' : 𝒳 → I × I) (hf' : Measurable f'), 0 < L.Z μ f' → ∃ W,
      𝒜.pr (L.start μ f') (L.dyn f' hf') (L.pol f' hf') {l | W < l} ≤ ENNReal.ofReal α ∧
      W ≤ ∫ x, g x (f' x) ∂μ + |L.Z μ f' - 1| := by
    intro f' hf' _
    refine ⟨Loss d μ (L.dyn f' hf') (L.pol f' hf'), ?_, ?_⟩
    · rw [st]; exact hon _ _ _ (fl_guar fun x => okL x (f' x))
    · rw [Z1, sub_self, abs_zero, add_zero]; exact le_rfl
  have keep : ∀ x, ∀ t ∈ G, L.s x t = 1 ∧ L.p x t = p.tab x ∧ L.π x t = π.tab x := fun x t hu => by
    have hu' : (t.1 : ℝ) ≤ r := hu
    exact ⟨rfl, ite_eq_left hu', ite_eq_left hu'⟩
  have key := transfer (n := n) (k := k) 𝒜 μ (volume : Measure (I × I)) (F := ∅) .empty (fun x _ => na x) L (h := fun _ => 1)
    measurable_const (integrable_const _) (fun _ _ => le_rfl) (μ := μ) (p := p) (π := π) (s₀ := fun _ => 1) measurable_const
    (fun _ => zero_le_one) hμ mG avg keep (fun x hx => absurd hx (Set.notMem_empty x)) mg gle
    (fun x hx => absurd hx (Set.notMem_empty x)) total (α := α) hh
  have e : (volume : Measure (I × I)) G ^ k = ENNReal.ofReal (r ^ k) := by
    rw [seed_prob hr0 hr1, ENNReal.ofReal_pow hr0]
  rwa [e] at key

end Full
