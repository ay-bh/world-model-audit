import Full.Appendix.RatesLowerGap
import Full.Appendix.RatesLowerMix

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem rl_dens_start {𝒳 Ω : Type} [MeasurableSpace 𝒳] [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (κ : Measure 𝒳) [SigmaFinite κ] {s : 𝒳 → ℝ} (ms : Measurable s) (s0 : ∀ x, 0 ≤ s x) {z : 𝒳 → Ω → ℝ}
    (mz : ∀ w, Measurable fun x => z x w) : (dens (κ.withDensity fun x => ENNReal.ofReal (s x)) fun x w => ENNReal.ofReal (z x w))
      = dens κ fun x w => ENNReal.ofReal (s x * z x w) := by
  have m1 : Measurable fun x => ENNReal.ofReal (s x) := ms.ennreal_ofReal
  have m2 : Measurable fun y : 𝒳 × Ω => ENNReal.ofReal (z y.1 y.2) := (meas_uncurry mz).ennreal_ofReal
  unfold dens
  rw [prod_withDensity_left m1]
  refine (withDensity_mul (κ.prod Measure.count) (m1.comp measurable_fst) m2).symm.trans ?_
  congr 1
  funext y
  exact (ENNReal.ofReal_mul (s0 _)).symm

def rl_fits (ε : ℝ) (s : Start unitInterval) : Prop := (ε = 0 ∧ s = .generated unif) ∨ (ε = 1 ∧ s = .recorded)

theorem rl_fits.eps {ε : ℝ} {s : Start unitInterval} (h : rl_fits ε s) : ε = 0 ∨ ε = 1 := h.imp And.left And.left

section world
variable {T : Tree} {ε : ℝ} {q₀ p₀ π₀ : Tab T}

theorem rl_c_prob {ε t : ℝ} (hε : ε = 0 ∨ ε = 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) {g : unitInterval → Bool} (mg : Measurable g)
    (hg : unif.map g = rl_coin) : IsProbabilityMeasure (unif.withDensity fun x => ENNReal.ofReal (rl_c ε t (g x))) := by
  constructor
  have mc : Measurable fun x => rl_c ε t (g x) := (measurable_of_countable (rl_c ε t)).comp mg
  rw [withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound mc.aestronglyMeasurable (|rl_c ε t true| + |rl_c ε t false|) (.of_forall fun x => by
      rw [Real.norm_eq_abs]
      cases g x
      · linarith [abs_nonneg (rl_c ε t true)]
      · linarith [abs_nonneg (rl_c ε t false)])) (.of_forall fun x => rl_c_nonneg hε t0 t1 _),
    rl_mean_one mg hg (rl_c ε t), rl_c_sum, ENNReal.ofReal_one]

def rl_rule {b : Bool} {F : Bool → Tab T} (hF : ∀ s, Rows b T (F s)) {g : unitInterval → Bool} (mg : Measurable g) :
    Rule b unitInterval T := ⟨fun x => F (g x), (measurable_of_countable F).comp mg, fun _ => hF _⟩

theorem rl_V_world {s : Start unitInterval} (hs : rl_fits ε s) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {q : Dyn unitInterval T}
    (eq : ∀ x, q.tab x = q₀) {P D : Bool → Tab T} (hP : ∀ s, Rows false T (P s)) (hD : ∀ s, Rows true T (D s))
    {g : unitInterval → Bool} (mg : Measurable g) (hg : unif.map g = rl_coin) :
    V s q (unif.withDensity fun x => ENNReal.ofReal (rl_c ε t (g x))) (rl_rule hP mg) (rl_rule hD mg)
      = (ftv (fun w => rl_c ε t true * mass (P true) (D true) w) (mass q₀ (D true)) +
        ftv (fun w => rl_c ε t false * mass (P false) (D false) w) (mass q₀ (D false))) / 2 := by
  have mc : Measurable fun x => rl_c ε t (g x) := (measurable_of_countable (rl_c ε t)).comp mg
  have c0 : ∀ x, 0 ≤ rl_c ε t (g x) := fun x => rl_c_nonneg hs.eps t0 t1 _
  have ic : Integrable (fun x => rl_c ε t (g x)) unif :=
    Integrable.of_bound mc.aestronglyMeasurable (|rl_c ε t true| + |rl_c ε t false|) (.of_forall fun x => by
      rw [Real.norm_eq_abs]
      cases g x
      · linarith [abs_nonneg (rl_c ε t true)]
      · linarith [abs_nonneg (rl_c ε t false)])
  have fin : ∫ x, ftv (fun w => rl_c ε t (g x) * mass ((rl_rule hP mg).tab x) ((rl_rule hD mg).tab x) w)
      (fun w => (1:ℝ) * mass (q.tab x) ((rl_rule hD mg).tab x) w) ∂unif
      = (ftv (fun w => rl_c ε t true * mass (P true) (D true) w) (mass q₀ (D true)) +
        ftv (fun w => rl_c ε t false * mass (P false) (D false) w) (mass q₀ (D false))) / 2 := by
    rw [← rl_mean_one mg hg fun s => ftv (fun w => rl_c ε t s * mass (P s) (D s) w) (mass q₀ (D s))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [one_mul, eq]; rfl
  rw [← fin]
  have u1 : (unif.withDensity fun _ => ENNReal.ofReal 1) = unif := by simp
  have eq1 : ∫ x, rl_c ε t (g x) ∂unif = ∫ _x, (1:ℝ) ∂unif := by
    rw [rl_mean_one mg hg (rl_c ε t), rl_c_sum]; simp
  have h := tv_local unif mc measurable_const c0 (fun _ => zero_le_one) ic (integrable_const 1) eq1 (rl_rule hP mg) q
    (rl_rule hD mg) (rl_rule hD mg)
  rw [u1] at h
  rw [← h]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · have c1 : (fun x => ENNReal.ofReal (rl_c 1 t (g x))) = fun _ => ENNReal.ofReal 1 := by
      funext x; simp [rl_c]
    change tv _ (law (unif.withDensity fun x => ENNReal.ofReal (rl_c 1 t (g x))) q _) = _
    rw [c1, u1]

def rl_world {ε t : ℝ} (hε : ε = 0 ∨ ε = 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) {P D : Bool → Tab T} (hP : ∀ s, Rows false T (P s))
    (hD : ∀ s, Rows true T (D s)) {g : unitInterval → Bool} (mg : Measurable g) (hg : unif.map g = rl_coin) : World unitInterval T :=
  (⟨unif.withDensity fun x => ENNReal.ofReal (rl_c ε t (g x)), rl_c_prob hε t0 t1 mg hg⟩, rl_rule hP mg, rl_rule hD mg)

theorem rl_world_dens {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ε t : ℝ} (hε : ε = 0 ∨ ε = 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (z : Bool → Ω → ℝ) {g : unitInterval → Bool} (mg : Measurable g) :
    (dens (unif.withDensity fun x => ENNReal.ofReal (rl_c ε t (g x))) fun x w => ENNReal.ofReal (z (g x) w))
      = dens unif fun x w => ENNReal.ofReal (rl_c ε t (g x) * z (g x) w) :=
  rl_dens_start unif ((measurable_of_countable (rl_c ε t)).comp mg) (fun x => rl_c_nonneg hε t0 t1 _)
    fun w => (measurable_of_countable fun s => z s w).comp mg

end world

theorem rl_setup {T : Tree} {s : Start unitInterval} (hs : s = .generated unif ∨ s = .recorded)
    {q p : Dyn unitInterval T} {π : Pol unitInterval T} (hq : Homog q) (hp : Homog p) (hπ : Homog π) (posq : Pos q π) (posp : Pos p π)
    (nt : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w) (gap : B₀ s q unif p π < V s q unif p π) :
    ∃ (ε : ℝ) (q₀ p₀ π₀ : Tab T), rl_fits ε s ∧ (∀ x, q.tab x = q₀) ∧ (∀ x, p.tab x = p₀) ∧ (∀ x, π.tab x = π₀) ∧
      Rows false T q₀ ∧ Rows false T p₀ ∧ Rows true T π₀ ∧ (∀ w, 0 < mass p₀ π₀ w) ∧ (∀ w, mass p₀ π₀ w ≠ mass q₀ π₀ w) ∧
      V s q unif p π = ftv (mass p₀ π₀) (mass q₀ π₀) ∧ Nonempty (rl_Tilt ε T q₀ p₀ π₀ (rl_ev (mass p₀ π₀) (mass q₀ π₀))) := by
  obtain ⟨q₀, eq⟩ := hq
  obtain ⟨p₀, ep⟩ := hp
  obtain ⟨π₀, eπ⟩ := hπ
  have rq : Rows false T q₀ := eq 0 ▸ q.rows 0
  have rp : Rows false T p₀ := ep 0 ▸ p.rows 0
  have rπ : Rows true T π₀ := eπ 0 ▸ π.rows 0
  have pq : ∀ w, 0 < mass q₀ π₀ w := fun w => by have := posq 0 w; rwa [eq, eπ] at this
  have pp : ∀ w, 0 < mass p₀ π₀ w := fun w => by have := posp 0 w; rwa [ep, eπ] at this
  have nt' : ∀ w, mass p₀ π₀ w ≠ mass q₀ π₀ w := fun w => by have := nt 0 w; rwa [ep, eπ, eq] at this
  have cr := rl_criterion eq ep eπ posq posp nt'
  rcases hs with rfl | rfl
  · exact ⟨0, q₀, p₀, π₀, Or.inl ⟨rfl, rfl⟩, eq, ep, eπ, rq, rp, rπ, pp, nt', tv_design (μ := unif) rfl eq ep eπ,
      rl_tilt_gen T q₀ p₀ π₀ _ rq rp rπ (rl_pos_fac rq rπ pq).1 (rl_pos_fac rq rπ pq).2 (cr.1.1 gap)⟩
  · exact ⟨1, q₀, p₀, π₀, Or.inr ⟨rfl, rfl⟩, eq, ep, eπ, rq, rp, rπ, pp, nt', tv_design (μ := unif) rfl eq ep eπ,
      rl_tilt_rec T q₀ p₀ π₀ _ rq rp rπ (rl_pos_fac rq rπ pq).1 (rl_pos_fac rp rπ pp).1 (rl_pos_fac rq rπ pq).2 (cr.2.1 gap)⟩

end Full
