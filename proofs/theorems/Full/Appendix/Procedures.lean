import Full.Appendix.Defs
import Full.MainRates
import Full.Conc
import Full.Pairs

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

section proc
variable {S : Type} [MeasurableSpace S] {n : ℕ}

def seedProc {U : Type} [MeasurableSpace U] (ζ : Measure U) [IsProbabilityMeasure ζ] {L : U × (Fin n → S) → ℝ}
    (hL : Measurable L) : Audit S Unit n 0 where
  Seed := U
  mSeed := inferInstance
  ζ := ζ
  prob := inferInstance
  ask _ h _ := absurd h (Nat.not_lt_zero _)
  ask_meas _ h := absurd h (Nat.not_lt_zero _)
  out q := L (q.1, q.2.1)
  out_meas := hL.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

theorem seedProc_pr {U : Type} [MeasurableSpace U] (ζ : Measure U) [IsProbabilityMeasure ζ] {L : U × (Fin n → S) → ℝ}
    (hL : Measurable L) (P : Measure S) (E : Set ℝ) :
    (seedProc ζ hL).pr P (fun _ => ()) E = (ζ.prod (Measure.pi fun _ : Fin n => P)) {y | L y ∈ E} := rfl

def detProc {L : (Fin n → S) → ℝ} (hL : Measurable L) : Audit S Unit n 0 :=
  seedProc (Measure.dirac ()) (L := fun y : Unit × (Fin n → S) => L y.2) (hL.comp measurable_snd)

theorem detProc_pr {L : (Fin n → S) → ℝ} (hL : Measurable L) (P : Measure S) [IsProbabilityMeasure P] (E : Set ℝ) :
    (detProc hL).pr P (fun _ => ()) E = (Measure.pi fun _ : Fin n => P) {w | L w ∈ E} := by
  have e : {y : Unit × (Fin n → S) | L y.2 ∈ E} = Set.univ ×ˢ {w | L w ∈ E} := by
    ext y; simp
  change ((Measure.dirac ()).prod (Measure.pi fun _ : Fin n => P)) {y : Unit × (Fin n → S) | L y.2 ∈ E} = _
  rw [e, Measure.prod_prod, measure_univ, one_mul]

def Audit.rep (𝒜 : Audit S Unit n 0) (y : 𝒜.Seed × (Fin n → S)) : ℝ := 𝒜.run y.1 y.2 fun _ => ()

theorem Audit.rep_meas (𝒜 : Audit S Unit n 0) : Measurable 𝒜.rep :=
  𝒜.run_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

theorem Audit.pr_rep (𝒜 : Audit S Unit n 0) (P : Measure S) (E : Set ℝ) :
    𝒜.pr P (fun _ => ()) E = (𝒜.ζ.prod (Measure.pi fun _ : Fin n => P)) {y | 𝒜.rep y ∈ E} := rfl

variable {Θ : Type} {P : Θ → Measure S} {v : Θ → ℝ} {d : Θ} {α β : ℝ}

theorem enough_det (hP : ∀ θ, IsProbabilityMeasure (P θ)) {L : (Fin n → S) → ℝ} (hL : Measurable L) {e : ℝ}
    (h1 : ∀ θ, (Measure.pi fun _ : Fin n => P θ) {w | v θ < L w} ≤ ENNReal.ofReal α)
    (h2 : ENNReal.ofReal (1 - β) ≤ (Measure.pi fun _ : Fin n => P d) {w | v d - e ≤ L w}) :
    n ∈ Enough P v d α β e := by
  refine ⟨detProc hL, fun θ => ?_, ?_⟩
  · haveI := hP θ; rw [detProc_pr]; exact h1 θ
  · haveI := hP d; rw [detProc_pr]; exact h2

theorem enough_zero (hP : ∀ θ, IsProbabilityMeasure (P θ)) (v0 : ∀ θ, 0 ≤ v θ) (hβ : 0 ≤ β) (n : ℕ) {e : ℝ}
    (he : v d ≤ e) : n ∈ Enough P v d α β e := by
  refine enough_det hP (L := fun _ => 0) measurable_const (fun θ => ?_) ?_
  · have : {w : Fin n → S | v θ < 0} = ∅ := Set.eq_empty_of_forall_notMem fun w hw => absurd hw (not_lt.2 (v0 θ))
    rw [this, measure_empty]; exact zero_le
  · haveI := hP d
    have : {w : Fin n → S | v d - e ≤ 0} = Set.univ := Set.eq_univ_of_forall fun w => by
      change v d - e ≤ 0; linarith
    rw [this, measure_univ, ENNReal.ofReal_le_one]; linarith

theorem short_le {e : ℝ} (e0 : 0 ≤ e) (h : n ∈ Enough P v d α β e) : short P v d α β n ≤ e :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨e0, h⟩

theorem le_short (hP : ∀ θ, IsProbabilityMeasure (P θ)) (v0 : ∀ θ, 0 ≤ v θ) (hβ : 0 ≤ β) {c : ℝ}
    (h : ∀ e, 0 ≤ e → n ∈ Enough P v d α β e → c ≤ e) : c ≤ short P v d α β n :=
  le_csInf ⟨v d, v0 d, enough_zero hP v0 hβ n le_rfl⟩ fun e he => h e he.1 he.2

theorem enough_mono {e e' : ℝ} (h : e ≤ e') (hn : n ∈ Enough P v d α β e) : n ∈ Enough P v d α β e' := by
  obtain ⟨𝒜, h1, h2⟩ := hn
  refine ⟨𝒜, h1, h2.trans (measure_mono fun y hy => ?_)⟩
  have hy' : v d - e ≤ _ := hy
  exact (by linarith : v d - e' ≤ v d - e).trans hy'

theorem enough_more (hP : ∀ θ, IsProbabilityMeasure (P θ)) {e : ℝ} {n' : ℕ} (hn : n ∈ Enough P v d α β e)
    (h : n ≤ n') : n' ∈ Enough P v d α β e := by
  obtain ⟨𝒜, h1, h2⟩ := hn
  let r : 𝒜.Seed × (Fin n' → S) → 𝒜.Seed × (Fin n → S) := fun y => (y.1, fun i => y.2 (i.castLE h))
  have mr : Measurable r := measurable_fst.prodMk (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd)
  have mp : ∀ θ, MeasurePreserving r (𝒜.ζ.prod (Measure.pi fun _ : Fin n' => P θ))
      (𝒜.ζ.prod (Measure.pi fun _ : Fin n => P θ)) := fun θ => by
    haveI := hP θ
    have h3 : MeasurePreserving (fun (w : Fin n' → S) (i : Fin n) => w (i.castLE h)) (Measure.pi fun _ : Fin n' => P θ)
        (Measure.pi fun _ : Fin n => P θ) := by
      refine ⟨Measurable.of_eval fun i => measurable_pi_apply _, ?_⟩
      symm
      refine Measure.pi_eq (μ := fun _ : Fin n => P θ) fun s hs => ?_
      rw [Measure.map_apply (show Measurable fun (w : Fin n' → S) (i : Fin n) => w (i.castLE h) from
        Measurable.of_eval fun i => measurable_pi_apply _) (.univ_pi hs)]
      have e : (fun (w : Fin n' → S) (i : Fin n) => w (i.castLE h)) ⁻¹' (Set.univ.pi s)
          = Set.univ.pi fun j : Fin n' => if hj : j.1 < n then s ⟨j.1, hj⟩ else Set.univ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro hw j
          by_cases hj : j.1 < n
          · simpa [hj] using hw ⟨j.1, hj⟩
          · simp [hj]
        · intro hw i
          have := hw (i.castLE h)
          simpa using this
      rw [e, Measure.pi_pi]
      have : ∀ j : Fin n', P θ (if hj : j.1 < n then s ⟨j.1, hj⟩ else Set.univ)
          = if hj : j.1 < n then P θ (s ⟨j.1, hj⟩) else 1 := fun j => by
        by_cases hj : j.1 < n <;> simp [hj]
      simp_rw [this]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Fin.prod_univ_add]
      have a1 : ∀ i : Fin n, (if hj : (Fin.castAdd m i).1 < n then P θ (s ⟨(Fin.castAdd m i).1, hj⟩) else 1) = P θ (s i) := fun i => by
        simp
      have a2 : ∀ i : Fin m, (if hj : (Fin.natAdd n i).1 < n then P θ (s ⟨(Fin.natAdd n i).1, hj⟩) else 1) = 1 := fun i => by
        simp
      simp_rw [a1, a2]; simp
    exact (MeasurePreserving.id _).prod h3
  let ℬ : Audit S Unit n' 0 := seedProc 𝒜.ζ (L := fun y => 𝒜.rep (r y)) (𝒜.rep_meas.comp mr)
  change ∃ 𝒜 : Audit S Unit n' 0, _
  refine ⟨ℬ, fun θ => ?_, ?_⟩
  · rw [seedProc_pr]
    have := (mp θ).measure_preimage (𝒜.rep_meas (measurableSet_Ioi (a := v θ))).nullMeasurableSet
    refine le_trans (le_of_eq ?_) (h1 θ)
    rw [𝒜.pr_rep]; exact this
  · rw [seedProc_pr]
    have := (mp d).measure_preimage (𝒜.rep_meas (measurableSet_Ici (a := v d - e))).nullMeasurableSet
    refine h2.trans (le_of_eq ?_)
    rw [𝒜.pr_rep]; exact this.symm

theorem not_enough {A : Type} [MeasurableSpace A] (τ : Measure A) [IsProbabilityMeasure τ] (θ : A → Θ)
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) {δ e : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hsum : α + δ < 1 - β)
    (hv : ∀ a, v (θ a) < v d - e)
    (close : ∀ E : Set (Fin n → S), MeasurableSet E → (Measure.pi fun _ : Fin n => P d) E ≤
      ∫⁻ a, (Measure.pi fun _ : Fin n => P (θ a)) E ∂τ + ENNReal.ofReal δ)
    (hm : ∀ E : Set (Fin n → S), MeasurableSet E → Measurable fun a => (Measure.pi fun _ : Fin n => P (θ a)) E) :
    n ∉ Enough P v d α β e := by
  rintro ⟨𝒜, h1, h2⟩
  haveI := hP
  have mE : MeasurableSet {y : 𝒜.Seed × (Fin n → S) | v d - e ≤ 𝒜.rep y} := 𝒜.rep_meas measurableSet_Ici
  have hsec : ∀ s, MeasurableSet (Prod.mk s ⁻¹' {y : 𝒜.Seed × (Fin n → S) | v d - e ≤ 𝒜.rep y}) := fun s =>
    measurable_prodMk_left mE
  have up : 𝒜.pr (P d) (fun _ => ()) {l | v d - e ≤ l} ≤ ENNReal.ofReal α + ENNReal.ofReal δ := by
    rw [𝒜.pr_rep]
    change (𝒜.ζ.prod (Measure.pi fun _ : Fin n => P d)) {y | v d - e ≤ 𝒜.rep y} ≤ _
    rw [Measure.prod_apply mE]
    have swap : ∫⁻ s, ∫⁻ a, (Measure.pi fun _ : Fin n => P (θ a)) (Prod.mk s ⁻¹' {y | v d - e ≤ 𝒜.rep y}) ∂τ ∂𝒜.ζ
        ≤ ENNReal.ofReal α := by
      have mk : Measurable fun a => Measure.pi fun _ : Fin n => P (θ a) := by
        refine Measure.measurable_of_measurable_coe _ fun E hE => hm E hE
      let κ : Kernel A (Fin n → S) := ⟨_, mk⟩
      haveI : IsMarkovKernel κ := ⟨fun a => by change IsProbabilityMeasure (Measure.pi fun _ : Fin n => P (θ a)); infer_instance⟩
      have mj : Measurable fun q : 𝒜.Seed × A => κ q.2 (Prod.mk q.1 ⁻¹' {y | v d - e ≤ 𝒜.rep y}) := by
        have := Kernel.measurable_kernel_prodMk_left (κ := (Kernel.prodMkLeft 𝒜.Seed κ))
          (t := {q : (𝒜.Seed × A) × (Fin n → S) | v d - e ≤ 𝒜.rep (q.1.1, q.2)})
          (𝒜.rep_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd) measurableSet_Ici)
        exact this
      rw [lintegral_lintegral_swap mj.aemeasurable]
      have each : ∀ a, ∫⁻ s, (Measure.pi fun _ : Fin n => P (θ a)) (Prod.mk s ⁻¹' {y | v d - e ≤ 𝒜.rep y}) ∂𝒜.ζ
          ≤ ENNReal.ofReal α := fun a => by
        have e1 := Measure.prod_apply (μ := 𝒜.ζ) (ν := Measure.pi fun _ : Fin n => P (θ a)) mE
        rw [← e1]
        have sub : {y | v d - e ≤ 𝒜.rep y} ⊆ {y | 𝒜.rep y ∈ {l | v (θ a) < l}} := fun y hy => (hv a).trans_le hy
        exact (measure_mono sub).trans (h1 (θ a))
      calc _ ≤ ∫⁻ _a, ENNReal.ofReal α ∂τ := lintegral_mono each
        _ = _ := by simp
    calc _ ≤ ∫⁻ s, (∫⁻ a, (Measure.pi fun _ : Fin n => P (θ a)) (Prod.mk s ⁻¹' {y | v d - e ≤ 𝒜.rep y}) ∂τ
            + ENNReal.ofReal δ) ∂𝒜.ζ := lintegral_mono fun s => close _ (hsec s)
      _ ≤ _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          exact add_le_add_left swap _
  have := h2.trans up
  rw [← ENNReal.ofReal_add hα hδ, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  linarith

theorem chi_close {Y : Type*} [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] {Λ : Y → ℝ}
    (iΛ : Integrable Λ P) (iΛ2 : Integrable (fun w => Λ w ^ 2) P) (e1 : ∫ w, Λ w ∂P = 1) {χ : ℝ}
    (e2 : ∫ w, Λ w ^ 2 ∂P ≤ 1 + χ) {A : Set Y} (hA : MeasurableSet A) :
    P.real A ≤ (∫ w in A, Λ w ∂P) + Real.sqrt χ / 2 := by
  have ic : Integrable (fun w => (1:ℝ) - Λ w) P := (integrable_const 1).sub iΛ
  have i2 : Integrable (fun w => (1 - Λ w) ^ 2) P := by
    have e : (fun w => (1 - Λ w)^2) = fun w => Λ w ^ 2 - 2 * Λ w + 1 := by funext w; ring
    rw [e]; exact (iΛ2.sub (iΛ.const_mul 2)).add (integrable_const 1)
  have v2 : ∫ w, (1 - Λ w) ^ 2 ∂P ≤ χ := by
    have e : (fun w => (1 - Λ w)^2) = fun w => Λ w ^ 2 - 2 * Λ w + 1 := by funext w; ring
    have i7 : Integrable (fun w => 2 * Λ w) P := iΛ.const_mul _
    have i9 : Integrable (fun w => Λ w ^ 2 - 2 * Λ w) P := iΛ2.sub i7
    rw [e, integral_add i9 (integrable_const _), integral_sub iΛ2 i7, integral_const_mul, e1]
    simp only [integral_const, probReal_univ, one_smul]; linarith
  have χ0 : 0 ≤ χ := (integral_nonneg fun w => sq_nonneg _).trans v2

  have ab : ∫ w, |1 - Λ w| ∂P ≤ Real.sqrt χ := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ v2)
    have h := (convexOn_pow 2 : ConvexOn ℝ (Set.Ici (0:ℝ)) fun x => x ^ 2).map_integral_le (μ := P)
      (f := fun w => |1 - Λ w|) (by fun_prop) isClosed_Ici (.of_forall fun w => Set.mem_Ici.2 (abs_nonneg _)) ic.abs
      (by simpa [Function.comp_def, sq_abs] using i2)
    simpa [sq_abs] using h
  have zero : ∫ w, (1 - Λ w) ∂P = 0 := by
    rw [integral_sub (integrable_const 1) iΛ, e1]; simp
  have split := integral_add_compl hA ic
  have hle1 : ∫ w in A, (1 - Λ w) ∂P ≤ ∫ w in A, |1 - Λ w| ∂P :=
    integral_mono ic.integrableOn ic.abs.integrableOn fun w => le_abs_self _
  have hle2 : -∫ w in Aᶜ, (1 - Λ w) ∂P ≤ ∫ w in Aᶜ, |1 - Λ w| ∂P := by
    rw [← integral_neg]
    exact integral_mono ic.integrableOn.neg ic.abs.integrableOn fun w => neg_le_abs _
  have split2 := integral_add_compl hA ic.abs
  have e3 : P.real A = ∫ _w in A, (1:ℝ) ∂P := by simp
  have e4 : ∫ w in A, (1 - Λ w) ∂P = P.real A - ∫ w in A, Λ w ∂P := by
    rw [integral_sub (integrable_const 1).integrableOn iΛ.integrableOn, ← e3]
  linarith

theorem not_enough_one (θ : Θ) (hP : ∀ θ, IsProbabilityMeasure (P θ)) {ℓ : S → ℝ} (mℓ : Measurable ℓ) (ℓ0 : ∀ y, 0 ≤ ℓ y)
    (hd : P θ = (P d).withDensity fun y => ENNReal.ofReal (ℓ y)) (iℓ2 : Integrable (fun y => ℓ y ^ 2) (P d)) {χ δ e : ℝ}
    (h2 : ∫ y, ℓ y ^ 2 ∂(P d) ≤ 1 + χ) (hδ : 0 ≤ δ) (small : Real.exp (n * χ) - 1 ≤ 4 * δ ^ 2) (hα : 0 ≤ α)
    (hsum : α + δ < 1 - β) (hv : v θ < v d - e) : n ∉ Enough P v d α β e := by
  haveI := hP d
  haveI := hP θ
  have iℓ : Integrable ℓ (P d) := by
    refine Integrable.mono' ((iℓ2.add (integrable_const 1))) mℓ.aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (ℓ0 y)]; change ℓ y ≤ ℓ y ^ 2 + 1; nlinarith [sq_nonneg (ℓ y - 1/2), ℓ0 y]
  have h1 : ∫ y, ℓ y ∂(P d) = 1 := by
    have hp : ∫⁻ y, ENNReal.ofReal (ℓ y) ∂(P d) = 1 := by
      have : P θ Set.univ = 1 := measure_univ
      rwa [hd, withDensity_apply _ .univ, setLIntegral_univ] at this
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall ℓ0) mℓ.aestronglyMeasurable, hp, ENNReal.toReal_one]
  haveI : IsProbabilityMeasure ((P d).withDensity fun y => ENNReal.ofReal (ℓ y)) := hd ▸ hP θ
  refine not_enough (Measure.dirac ()) (fun _ => θ) hP hδ hα hsum (fun _ => hv) (fun E hE => ?_) fun E _ => measurable_const
  rw [lintegral_const, measure_univ, mul_one, hd, prod_dens (P d) mℓ iℓ ℓ0 hE, ← ENNReal.ofReal_add
    (setIntegral_nonneg hE fun w _ => Finset.prod_nonneg fun i _ => ℓ0 _) hδ, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have es : (fun w : Fin n → S => (∏ i, ℓ (w i)) ^ 2) = fun w => ∏ i, ℓ (w i) ^ 2 := by
    funext w; exact (Finset.prod_pow _ _ _).symm
  have e2 : ∫ w, (∏ i, ℓ (w i)) ^ 2 ∂(Measure.pi fun _ : Fin n => P d) ≤ 1 + 4 * δ ^ 2 := by
    rw [es, prod_mean (P d) (fun y => ℓ y ^ 2) n]
    calc _ ≤ (1 + χ) ^ n := pow_le_pow_left₀ (integral_nonneg fun y => sq_nonneg _) h2 n
      _ ≤ Real.exp χ ^ n := pow_le_pow_left₀ ((integral_nonneg fun y => sq_nonneg _).trans h2) (by linarith [Real.add_one_le_exp χ]) n
      _ = Real.exp (n * χ) := by rw [← Real.exp_natCast_mul]
      _ ≤ _ := by linarith
  have key := chi_close _ (prod_int (P d) iℓ n) (by rw [es]; exact prod_int (P d) (g := fun y => ℓ y ^ 2) iℓ2 n)
    (by rw [prod_mean, h1, one_pow]) e2 hE
  have sq : Real.sqrt (4 * δ ^ 2) / 2 = δ := by
    rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  rwa [sq] at key

end proc

end Full
