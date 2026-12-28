import Full.Appendix.RatesUpperBase
import Full.Appendix.RatesUpperSum

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem ru_run (T : Tree) (s : Start unitInterval) (hs : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (_ : Homog q) (_ : Homog p) (_ : Homog π) (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (_ : 0 < α) (_ : α ≤ 1/4) (hβ : 0 < β) (_ : β ≤ 1/4) :
    let v := fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2
    let d : World unitInterval T := (⟨unif, inferInstance⟩, p, π)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → short (fun θ => law θ.1.1 θ.2.1 θ.2.2) v d α β n ≤ C * 1 := by
  intro v d
  refine ⟨1, one_pos, fun n _ => ?_⟩
  rw [mul_one]
  refine short_le zero_le_one (enough_zero (fun θ => ?_) (fun θ => tv_nonneg _ _) hβ.le n ?_)
  · have := θ.1.2; infer_instance
  · have := ru_start_prob s (ru_s_prob hs) unif
    exact tv_le_one _ _

theorem ru_tie (T : Tree) (s : Start unitInterval) (hs : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (hq : Homog q) (hp : Homog p) (hπ : Homog π) (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (hα : 0 < α) (_ : α ≤ 1/4) (hβ : 0 < β) (_ : β ≤ 1/4) (eq : V s q unif p π = B₀ s q unif p π) :
    let v := fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2
    let d : World unitInterval T := (⟨unif, inferInstance⟩, p, π)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → short (fun θ => law θ.1.1 θ.2.1 θ.2.2) v d α β n ≤ C * (1 / Real.sqrt n) := by
  intro v d
  obtain ⟨φ, f1, f2, f3⟩ := best_score hs hq hp hπ eq
  obtain ⟨C, C0, h⟩ := ru_one (b := 1) hα hβ one_pos
  refine ⟨C, C0, h _ v d (fun y => φ y.2) (fun θ => ?_) ((measurable_of_countable φ).comp measurable_snd) (fun y => f1 _)
    (fun θ => tv_nonneg _ _) (fun θ => ?_) f3⟩
  · have := θ.1.2; infer_instance
  · have := θ.1.2; exact f2 _ _ _

theorem ru_prop (T : Tree) (s : Start unitInterval) (hs : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (hq : Homog q) (hp : Homog p) (hπ : Homog π) (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (hα : 0 < α) (_ : α ≤ 1/4) (hβ : 0 < β) (_ : β ≤ 1/4) :
    let v := fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2
    let d : World unitInterval T := (⟨unif, inferInstance⟩, p, π)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → short (fun θ => propLaw θ.1.1 θ.2.1 θ.2.2) v d α β n ≤ C * (1 / Real.sqrt n) := by
  intro v d
  obtain ⟨𝒟⟩ := ru_design hs hq hp hπ
  let γ := ru_ctrl T 𝒟.rπ
  obtain ⟨C, C0, h⟩ := ru_one (b := 2) hα hβ two_pos
  have mr : ∀ π' : Pol unitInterval T, Measurable fun y : unitInterval × Path T => (y, fac true T (π'.tab y.1) y.2) :=
    fun π' => measurable_id.prodMk (ru_dprod_meas π')
  have mφ : Measurable fun y : unitInterval × Path T => 𝒟.φ y.2 := (measurable_of_countable 𝒟.φ).comp measurable_snd
  let g : (unitInterval × Path T) × ℝ → ℝ := fun y => 𝒟.φ y.1.2 - max (1 - Dprod γ y.1 / |y.2|) 0
  have mg : Measurable g := (mφ.comp measurable_fst).sub ((measurable_const.sub (((ru_dprod_meas γ).comp measurable_fst).div
    (measurable_abs.comp measurable_snd))).max measurable_const)
  have e : ∀ (μ : Measure unitInterval) [IsProbabilityMeasure μ] (p' : Dyn unitInterval T) (π' : Pol unitInterval T),
      ∫ y, g y ∂propLaw μ p' π' = ∫ y, 𝒟.φ y.2 ∂law μ p' π' - ∫ y, ru_U π' γ y ∂law μ p' π' := by
    intro μ _ p' π'
    unfold propLaw
    rw [integral_map (mr π').aemeasurable mg.aestronglyMeasurable, ← integral_sub
      (Integrable.of_bound mφ.aestronglyMeasurable 1 (.of_forall fun y => by rw [Real.norm_eq_abs]; exact 𝒟.bd _))
      (unit_int (ru_U_meas π' γ) (ru_U_mem π' γ) _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change 𝒟.φ y.2 - max (1 - Dprod γ y / |Dprod π' y|) 0 = 𝒟.φ y.2 - max (1 - Dprod γ y / Dprod π' y) 0
    rw [abs_of_nonneg (ru_dprod_nonneg π' y)]
  refine ⟨C, C0, h _ v d g (fun θ => ?_) mg (fun y => ?_) (fun θ => tv_nonneg _ _) (fun θ => ?_) ?_⟩
  · have := θ.1.2
    unfold propLaw; infer_instance
  · have h1 := abs_le.1 (𝒟.bd y.1.2)
    have h2 : max (1 - Dprod γ y.1 / |y.2|) 0 ≤ 1 := max_le (by linarith [div_nonneg (ru_dprod_nonneg γ y.1) (abs_nonneg y.2)]) zero_le_one
    have h3 := le_max_right (1 - Dprod γ y.1 / |y.2|) 0
    exact abs_le.2 ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩
  · have := θ.1.2
    simp only [e]
    exact 𝒟.valid _ _ _
  · have z : ∫ y, ru_U π γ y ∂law unif p π = 0 := by
      have : ∀ᵐ y ∂law unif p π, ru_U π γ y = 0 := by

        have hz : (law unif p π) {y | Dprod π y = 0} = 0 := by
          have ms : MeasurableSet {y : unitInterval × Path T | Dprod π y = 0} := ru_dprod_meas π (measurableSet_singleton 0)
          unfold law
          rw [withDensity_apply _ ms, setLIntegral_eq_zero_iff ms (meas_uncurry fun w => (p.mass_meas π w)).ennreal_ofReal]
          refine .of_forall fun y hy => ?_
          have hy' : fac true T (π.tab y.1) y.2 = 0 := hy
          simp [mass, hy']
        have hz' : ∀ᵐ y ∂law unif p π, Dprod π y ≠ 0 := by rw [ae_iff]; simpa using hz
        filter_upwards [hz'] with y hy
        have : Dprod γ y = Dprod π y := by
          change fac true T 𝒟.π₀ y.2 = fac true T (π.tab y.1) y.2
          rw [𝒟.hπ]
        simp [ru_U, this, div_self hy]
      rw [integral_congr_ae this]; simp
    change V s q unif p π ≤ ∫ y, g y ∂propLaw unif p π
    rw [e, z, sub_zero]; exact 𝒟.tight

section agree
variable {T : Tree}

theorem ru_hit_congr (g : (k : ℕ) → (Fin (k+1) → ℝ) → Fin (k+1) → ℝ) (T : Tree) (t u u' : Tab T) (w : Path T) :
    along true (fun k a _ i => g k a i) T t u w = along true (fun k a _ i => g k a i) T t u' w := by
  induction T with
  | leaf => rfl
  | node c k f ih => obtain ⟨i, w⟩ := w; rw [ru_along_node, ru_along_node, ih i _ _ (u'.2 i)]

theorem ru_guess_congr (g : (k : ℕ) → (Fin (k+1) → ℝ) → Fin (k+1) → ℝ) (T : Tree) (t t' u : Tab T) (w : Path T) :
    along true (fun k _ b i => g k b i) T t u w = along true (fun k _ b i => g k b i) T t' u w := by
  induction T with
  | leaf => rfl
  | node c k f ih => obtain ⟨i, w⟩ := w; rw [ru_along_node, ru_along_node, ih i _ (t'.2 i)]

theorem ru_hit_mem {t : Tab T} (ht : Rows true T t) {H : ℕ} (H1 : 1 ≤ H) (hH : ∀ w, visits true T w ≤ H) (w : Path T) :
    along true rowHit T t t w / H ∈ Set.Icc (0:ℝ) 1 := by
  have H0 : (0:ℝ) < H := by exact_mod_cast H1
  refine ⟨div_nonneg (ru_along_nonneg (fun k a b i ha _ => ha.1 i) T t t ht ht w) H0.le, ?_⟩
  rw [div_le_one H0]
  have := ru_along_le (g := rowHit) zero_le_one (fun k a b i ha _ => ru_unit ha i) hH ht ht w
  linarith

theorem ru_coin (r : ℝ) (f : Bool → ℝ) : ∑ b, coin r b * f b = r * f true + (1 - r) * f false := by
  rw [Fintype.sum_bool]; simp [coin]

def ru_kap (T : Tree) (γ : Tab T) (w : Path T) : ℝ := along true (fun _ _ b i => ∑ j, b j ^ 2 - 2 * b i) T γ γ w

theorem ru_agree_mean {p π γ : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (hγ : Rows true T γ) {H : ℕ} (H1 : 1 ≤ H) :
    ∑ y : Path T × Bool, mass p π y.1 * coin (along true rowHit T π π y.1 / H) y.2 * ((if y.2 then (H:ℝ) else 0) + ru_kap T γ y.1) =
      ∑ w, mass p π w * along true rowSq T π γ w := by
  have H0 : (H:ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_prod_type]
  have e1 : ∀ w, ∑ b : Bool, mass p π w * coin (along true rowHit T π π w / H) b * ((if b then (H:ℝ) else 0) + ru_kap T γ w) =
      mass p π w * along true (fun k a b i => rowHit k a b i + (∑ j, b j ^ 2 - 2 * b i)) T π γ w := fun w => by
    have := ru_coin (along true rowHit T π π w / H) fun b => (if b then (H:ℝ) else 0) + ru_kap T γ w
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, this, ru_along_add rowHit fun _ _ b i => ∑ j, b j ^ 2 - 2 * b i]
    have h1 := ru_hit_congr (fun _ a i => a i) T π π γ w
    have h2 := ru_guess_congr (fun _ b i => ∑ j, b j ^ 2 - 2 * b i) T π γ γ w
    have h3 : along true rowHit T π γ w = along true rowHit T π π w := h1.symm
    rw [h3, h2]
    change _ = mass p π w * (_ + ru_kap T γ w)
    simp only [ite_true, Bool.false_eq_true, ite_false]
    field_simp; ring
  simp only [e1]
  rw [ru_row_mean _ T p π γ hp hπ]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  refine ru_along_congr (fun k a b i ha _ => ?_) T π γ hπ hγ w
  unfold rowHit rowSq
  have : ∀ i, a i * (a i + (∑ j, b j ^ 2 - 2 * b i)) = (a i - b i) ^ 2 - b i ^ 2 + a i * ∑ j, b j ^ 2 := fun i => by ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ha.2, one_mul, sub_add_cancel]

end agree

theorem ru_agree (T : Tree) (s : Start unitInterval) (hs : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (hq : Homog q) (hp : Homog p) (hπ : Homog π) (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (hα : 0 < α) (_ : α ≤ 1/4) (hβ : 0 < β) (_ : β ≤ 1/4) (H : ℕ) (H1 : 1 ≤ H) (hH : ∀ w, visits true T w ≤ H) :
    let v := fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2
    let d : World unitInterval T := (⟨unif, inferInstance⟩, p, π)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → short (fun θ => agreeLaw H θ.1.1 θ.2.1 θ.2.2) v d α β n ≤ C * quart n := by
  intro v d
  obtain ⟨𝒟⟩ := ru_design hs hq hp hπ
  obtain ⟨a, a0, root⟩ := 𝒟.root hs
  let u : Path T × Bool → ℝ := fun y => (if y.2 then (H:ℝ) else 0) + ru_kap T 𝒟.π₀ y.1
  let c : ℝ := 1 + ∑ y, |u y|
  have uc : ∀ y, |u y| ≤ c := fun y => by
    have := Finset.single_le_sum (f := fun y => |u y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    simp only [c]; linarith
  have c0 : 0 < c := by have : 0 ≤ ∑ y, |u y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
                        simp only [c]; linarith
  obtain ⟨C, C0, h⟩ := ru_root (a := a) (b := 1) (c := c) hα hβ a0 one_pos c0

  let z : World unitInterval T → unitInterval → Path T × Bool → ℝ := fun θ x y =>
    mass (θ.2.1.tab x) (θ.2.2.tab x) y.1 * coin (along true rowHit T (θ.2.2.tab x) (θ.2.2.tab x) y.1 / H) y.2
  have mz : ∀ θ y, Measurable fun x => z θ x y := fun θ y => by
    have mh : Measurable fun x => along true rowHit T (θ.2.2.tab x) (θ.2.2.tab x) y.1 / H :=
      ((ru_along_meas (g := rowHit) (fun k i => (measurable_pi_apply i).comp measurable_fst) T y.1).comp (θ.2.2.meas.prodMk θ.2.2.meas)).div_const _
    refine (θ.2.1.mass_meas θ.2.2 y.1).mul ?_
    obtain ⟨w, b⟩ := y
    cases b
    · exact measurable_const.sub mh
    · exact mh
  have m0 := fun (θ : World unitInterval T) x => mass_nonneg (θ.2.1.rows x) (θ.2.2.rows x)
  have z0 : ∀ θ x y, 0 ≤ z θ x y := fun θ x y => by
    have := ru_hit_mem (θ.2.2.rows x) H1 hH y.1
    refine mul_nonneg (m0 θ x _) ?_
    unfold coin; split_ifs
    · exact this.1
    · linarith [this.2]
  have sum : ∀ θ x (g : Path T → ℝ), ∑ y, z θ x y * g y.1 = ∑ w, mass (θ.2.1.tab x) (θ.2.2.tab x) w * g w := fun θ x g => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [z, mul_assoc]
    rw [← Finset.mul_sum, ru_coin _ fun _ => g w]; ring
  have z1 : ∀ θ x, ∑ y, z θ x y = 1 := fun θ x => by
    have := sum θ x fun _ => 1
    simpa [mass_sum T _ _ (θ.2.1.rows x) (θ.2.2.rows x)] using this
  have mφ : Measurable fun y : unitInterval × (Path T × Bool) => 𝒟.φ y.2.1 :=
    (measurable_of_countable fun y : Path T × Bool => 𝒟.φ y.1).comp measurable_snd
  have mu : Measurable fun y : unitInterval × (Path T × Bool) => u y.2 := (measurable_of_countable u).comp measurable_snd
  have eφ : ∀ θ : World unitInterval T, ∫ y, 𝒟.φ y.2.1 ∂agreeLaw H θ.1.1 θ.2.1 θ.2.2 = ∫ y, 𝒟.φ y.2 ∂law θ.1.1 θ.2.1 θ.2.2 := fun θ => by
    have := θ.1.2
    exact ru_marg θ.1.1 (mz θ) (z0 θ) (z1 θ) θ.2.1 θ.2.2 (fun y : Path T × Bool => y.1) 𝒟.bd fun x => sum θ x 𝒟.φ
  refine ⟨C, C0, h _ v 𝒟.D d (fun y => 𝒟.φ y.2.1) (fun y => u y.2) (fun θ => ?_) mφ mu (fun y => 𝒟.bd _) (fun y => uc _)
    (fun θ => tv_nonneg _ _) 𝒟.D_nonneg (fun θ => ?_) (fun θ => ?_) ?_ (𝒟.D_design _)⟩
  · have := θ.1.2
    exact dens_prob θ.1.1 (mz θ) (z0 θ) (z1 θ)
  · have := θ.1.2
    refine (dens_integral θ.1.1 (mz θ) (z0 θ) (z1 θ) (g := fun y => u y.2) mu fun y => uc _).trans ?_
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact ru_agree_mean (θ.2.1.rows x) (θ.2.2.rows x) 𝒟.rπ H1
  · simp only [eφ]; exact root θ
  · simp only [eφ]; exact 𝒟.tight

end Full
