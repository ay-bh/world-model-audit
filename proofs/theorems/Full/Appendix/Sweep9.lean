import Full.Appendix.Sweep8

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section pull
variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree} {K n : ℕ}

def sw_pull (𝒜 : Audit ((𝒳 × Path T) × Fin K) Unit n 0) {m : 𝒳 × Path T → Fin K} (mm : Measurable m) : RunAudit 𝒳 T n 0 where
  Seed := 𝒜.Seed
  mSeed := inferInstance
  ζ := 𝒜.ζ
  prob := inferInstance
  ask _ h _ := absurd h (Nat.not_lt_zero _)
  ask_meas _ h := absurd h (Nat.not_lt_zero _)
  out q := 𝒜.rep (q.1, fun i => (q.2.1 i, m (q.2.1 i)))
  out_meas := 𝒜.rep_meas.comp (measurable_fst.prodMk (Measurable.of_eval fun i => by
    have a : Measurable fun q : 𝒜.Seed × (Fin n → 𝒳 × Path T) × (Fin 0 → Tab T) => q.2.1 i :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    exact a.prodMk (mm.comp a)))

theorem sw_pull_pr (𝒜 : Audit ((𝒳 × Path T) × Fin K) Unit n 0) {m : 𝒳 × Path T → Fin K} (mm : Measurable m) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (E : Set ℝ) (hE : MeasurableSet E) :
    (sw_pull 𝒜 mm).pr μ p π E = 𝒜.pr ((law μ p π).map fun y => (y, m y)) (fun _ => ()) E := by
  have mg : Measurable fun y : 𝒳 × Path T => (y, m y) := measurable_id.prodMk mm
  have hP : IsProbabilityMeasure ((law μ p π).map fun y => (y, m y)) := inferInstance
  have h1 : MeasurePreserving (fun (w : Fin n → 𝒳 × Path T) i => (w i, m (w i))) (Measure.pi fun _ : Fin n => law μ p π)
      (Measure.pi fun _ : Fin n => (law μ p π).map fun y => (y, m y)) :=
    ⟨Measurable.of_eval fun i => mg.comp (measurable_pi_apply i), Measure.pi_map_pi fun _ => mg.aemeasurable⟩
  have h2 := (MeasurePreserving.id 𝒜.ζ).prod h1
  rw [𝒜.pr_rep]
  exact h2.measure_preimage (𝒜.rep_meas hE).nullMeasurableSet

end pull

def sw_tau (b : ℝ) : Measure Bool := ENNReal.ofReal b • Measure.dirac true + ENNReal.ofReal (1 - b) • Measure.dirac false

theorem sw_tau_prob {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) : IsProbabilityMeasure (sw_tau b) := by
  constructor
  simp only [sw_tau, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add b0 (by linarith)]; simp

theorem sw_tau_int {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) (f : Bool → ℝ) : ∫ u, f u ∂(sw_tau b) = b * f true + (1 - b) * f false := by
  have i : ∀ (c : ℝ) (a : Bool), Integrable f (ENNReal.ofReal c • Measure.dirac a) := fun c a =>
    (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top
  unfold sw_tau
  rw [integral_add_measure (i _ _) (i _ _), integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal b0, ENNReal.toReal_ofReal (by linarith)]
  rfl

def sw_pick (E : Set unitInterval) [DecidablePred (· ∈ E)] (a b c : ℝ) (x : unitInterval) (u : Bool) : ℝ :=
  if x ∈ E then (if u then a else b) else c

section
variable {E : Set unitInterval} [DecidablePred (· ∈ E)] {a b c l h : ℝ}

theorem sw_pick_meas (hE : MeasurableSet E) : Measurable fun y : unitInterval × Bool => sw_pick E a b c y.1 y.2 :=
  Measurable.ite (measurable_fst hE) ((measurable_of_countable fun u : Bool => if u then a else b).comp measurable_snd) measurable_const

theorem sw_pick_mem (ha : a ∈ Set.Icc l h) (hb : b ∈ Set.Icc l h) (hc : c ∈ Set.Icc l h) (x : unitInterval) (u : Bool) :
    sw_pick E a b c x u ∈ Set.Icc l h := by
  unfold sw_pick; split_ifs <;> assumption

end

theorem sw_hidden {K n : ℕ} {e : unitInterval × (Path Single × Tab Single) → Fin K} (me : Measurable e) {E : Set unitInterval}
    (hE : MeasurableSet E) {θm θ θp : ℝ} (hm : θm ∈ Set.Icc (1/4:ℝ) (3/4)) (h0 : θ ∈ Set.Icc (1/4:ℝ) (3/4))
    (hp : θp ∈ Set.Icc (1/4:ℝ) (3/4)) {b r η u v : ℝ} (hb : b = r + η) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (hu : u ∈ Set.Icc (2/5:ℝ) (3/5)) (hv : v ∈ Set.Icc (2/5:ℝ) (3/5)) (hbu : b * u = r / 2) (hbv : (1 - b) * v = (1 - r) / 2)
    (hθ : r * θp + (1 - r) * θm = θ)
    (same : ∀ x ∈ E, ∀ w, e (x, w, sw_πT θm) = e (x, w, sw_πT θ) ∧ e (x, w, sw_πT θp) = e (x, w, sw_πT θ))
    {q p : Dyn unitInterval Single} {π : Pol unitInterval Single} (eq : ∀ x, q.tab x = sw_qT) (ep : ∀ x, p.tab x = sw_pT (1/2))
    (eπ : ∀ x, π.tab x = sw_πT θ) {s : Start unitInterval} (hs : s.law unif = unif) {c : ℝ} (hc : c < unif.real E * (η * (θp - θm) / 4))
    {α : ℝ} (𝒜 : Audit ((unitInterval × Path Single) × Fin K) Unit n 0)
    (hon : ∀ ω : World unitInterval Single, 𝒜.pr ((law ω.1.1 ω.2.1 ω.2.2).map fun y => (y, e (y.1, y.2, ω.2.2.tab y.1))) (fun _ => ())
      {l | V s q ω.1.1 ω.2.1 ω.2.2 < l} ≤ ENNReal.ofReal α) :
    𝒜.pr ((law unif p π).map fun y => (y, e (y.1, y.2, π.tab y.1))) (fun _ => ()) {l | V s q unif p π - c < l} ≤ ENNReal.ofReal α := by
  classical
  have half : (1/2:ℝ) ∈ Set.Icc (2/5:ℝ) (3/5) := by constructor <;> norm_num
  let th := sw_pick E θp θm θ
  let up := sw_pick E u v (1/2)
  have mth : Measurable fun y : unitInterval × Bool => th y.1 y.2 := sw_pick_meas hE
  have mup : Measurable fun y : unitInterval × Bool => up y.1 y.2 := sw_pick_meas hE
  have hth : ∀ x t, th x t ∈ Set.Icc (1/4:ℝ) (3/4) := sw_pick_mem hp hm h0
  have hup : ∀ x t, up x t ∈ Set.Icc (2/5:ℝ) (3/5) := sw_pick_mem hu hv half
  let m : unitInterval × Path Single → Fin K := fun y => e (y.1, y.2, sw_πT θ)
  have mm : Measurable m := me.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  let L : Local unitInterval Bool Single :=
    { s := fun _ _ => 1
      p := fun x t => sw_pT (up x t)
      π := fun x t => sw_πT (th x t)
      ms := measurable_const
      mp := obsS_meas mup fun _ _ => measurable_const
      mπ := actS_meas fun o => by
        fin_cases o
        · exact measurable_const
        · exact measurable_const.sub mth
      s0 := fun _ _ => zero_le_one
      hp := fun x t => sw_pT_rows (hup x t)
      hπ := fun x t => sw_πT_rows (hth x t) }
  have hτ := sw_tau_prob b0 b1
  let g : unitInterval → Bool → ℝ := fun x t => 5/8 - th x t / 4
  have mg : Measurable fun y : unitInterval × Bool => g y.1 y.2 := measurable_const.sub (mth.div_const 4)
  have eV : V s q unif p π = 5/8 - θ / 4 := by rw [tv_design hs eq ep eπ, sw_err half h0]
  have Z1 : ∀ f, L.Z unif f = 1 := fun f => by
    change ∫ _x : unitInterval, (1:ℝ) ∂unif = 1; simp
  have st : ∀ f, L.start unif f = unif := fun f => by
    unfold Local.start; rw [Z1]
    change ENNReal.ofReal (1:ℝ)⁻¹ • unif.withDensity (fun _ => ENNReal.ofReal 1) = unif
    rw [inv_one, ENNReal.ofReal_one, one_smul]; exact withDensity_one
  have mix : ∫ x, ∫ t, g x t ∂(sw_tau b) ∂unif < V s q unif p π - c := by
    have pt : ∀ x, ∫ t, g x t ∂(sw_tau b) = (5/8 - θ / 4) - E.indicator (fun _ => η * (θp - θm) / 4) x := fun x => by
      rw [sw_tau_int b0 b1]
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
        simp only [g, th, sw_pick, hx, ite_true, Bool.false_eq_true, ite_false]
        rw [← hθ, hb]; ring
      · rw [Set.indicator_of_notMem hx]
        simp only [g, th, sw_pick, hx, ite_false]; ring
    simp_rw [pt]
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator hE), integral_indicator hE, setIntegral_const, eV]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    linarith
  have pol_eq : ∀ (f : unitInterval → Bool) (hf : Measurable f), (fun y : unitInterval × Path Single => (y, e (y.1, y.2, (L.pol f hf).tab y.1)))
      = fun y => (y, m y) := fun f hf => by
    funext y
    refine Prod.ext rfl ?_
    change e (y.1, y.2, sw_πT (sw_pick E θp θm θ y.1 (f y.1))) = e (y.1, y.2, sw_πT θ)
    unfold sw_pick
    split_ifs with h1 h2
    · exact (same _ h1 _).2
    · exact (same _ h1 _).1
    · rfl
  have key := transfer (sw_pull 𝒜 mm) unif (sw_tau b) (F := Eᶜ) hE.compl (fun x _ => unif_atomless x) L (h := fun _ => 1) measurable_const
    (integrable_const _) (fun _ _ => le_rfl) (μ := unif) (p := p) (π := π) (s₀ := fun _ => 1) measurable_const (fun _ => zero_le_one)
    (by simp only [ENNReal.ofReal_one]; exact withDensity_one.symm) (G := ∅) .empty (fun x w => by
      rw [sw_tau_int b0 b1, one_mul, ep, eπ]
      change b * (1 * mass (sw_pT (up x true)) (sw_πT (th x true)) w) + (1 - b) * (1 * mass (sw_pT (up x false)) (sw_πT (th x false)) w) = _
      rw [one_mul, one_mul]
      by_cases hx : x ∈ E
      · have := sw_avg hbu hbv hθ w
        simp only [up, th, sw_pick, hx, ite_true, Bool.false_eq_true, ite_false]; exact this
      · simp only [up, th, sw_pick, hx, ite_false]; ring)
    (fun x t ht => absurd ht (Set.notMem_empty t))
    (fun x hx t => by
      refine ⟨rfl, ?_, ?_⟩
      · change sw_pT (sw_pick E u v (1/2) x t) = _; rw [ep, sw_pick, ite_eq_right hx]
      · change sw_πT (sw_pick E θp θm θ x t) = _; rw [eπ, sw_pick, ite_eq_right hx])
    (g := g) mg (fun x t => by
      have := hth x t
      change |5/8 - th x t / 4| ≤ 1
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
    (fun x hx t t' => by simp only [g, th, sw_pick, ite_eq_right hx]) mix (α := α) fun f hf _ => by
      refine ⟨V s q unif (L.dyn f hf) (L.pol f hf), ?_, ?_⟩
      · rw [st, sw_pull_pr 𝒜 mm _ _ _ {l | V s q unif (L.dyn f hf) (L.pol f hf) < l} measurableSet_Ioi, ← pol_eq f hf]
        exact hon (⟨unif, inferInstance⟩, L.dyn f hf, L.pol f hf)
      · have e1 : V s q unif (L.dyn f hf) (L.pol f hf) = ∫ x, g x (f x) ∂unif := by
          unfold V
          rw [hs, tv_shared]
          refine integral_congr_ae (.of_forall fun x => ?_)
          change ftv (mass (sw_pT (up x (f x))) (sw_πT (th x (f x)))) (mass (q.tab x) (sw_πT (th x (f x)))) = _
          rw [eq, sw_err (hup _ _) (hth _ _)]
        rw [e1]; exact le_add_of_nonneg_right (abs_nonneg _)
  rw [pow_zero, one_mul, sw_pull_pr 𝒜 mm _ _ _ {l | V s q unif p π - c < l} measurableSet_Ioi] at key
  have same0 : (fun y : unitInterval × Path Single => (y, e (y.1, y.2, π.tab y.1))) = fun y => (y, m y) := by
    funext y; rw [eπ]
  rw [same0]; exact key

end Full
