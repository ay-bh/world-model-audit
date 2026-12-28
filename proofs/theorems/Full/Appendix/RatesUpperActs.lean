import Full.Appendix.RatesUpperBase
import Full.Appendix.RatesUpperSum

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem ru_acts (T : Tree) (s : Start unitInterval) (hs : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (hq : Homog q) (hp : Homog p) (hπ : Homog π) (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (hα : 0 < α) (_ : α ≤ 1/4) (hβ : 0 < β) (_ : β ≤ 1/4) :
    let v := fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2
    let d : World unitInterval T := (⟨unif, inferInstance⟩, p, π)
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      short (fun θ => augLaw (acts m) θ.1.1 θ.2.1 θ.2.2 θ.2.1) v d α β n ≤ C * (1 / Real.sqrt n + 1 / Real.sqrt m * quart n) := by
  intro v d
  obtain ⟨𝒟⟩ := ru_design hs hq hp hπ
  obtain ⟨a₀, a0, root⟩ := 𝒟.root hs
  obtain ⟨H, H1, hH⟩ := ru_visits T
  have H0 : (0:ℝ) < H := by exact_mod_cast H1
  obtain ⟨C, C0, h⟩ := ru_two (a := a₀) (b := 1) (c := 8 * (H:ℝ) ^ 2) hα hβ a0 one_pos (by positivity)
  refine ⟨C, C0, fun n m hn hm => ?_⟩

  obtain ⟨a, b, hab, h1, h2⟩ : ∃ a b : ℕ, a + b = m ∧ a ≤ b ∧ b ≤ a + 1 := ⟨m / 2, m - m / 2, by omega, by omega, by omega⟩
  have hb : 1 ≤ b := by omega
  let u : Aug (acts (a+b)) T → ℝ := ru_Uacts a b T 𝒟.π₀
  let B : ℝ := ∑ y, |u y|
  have uB : ∀ y, |u y| ≤ B := fun y => Finset.single_le_sum (f := fun y => |u y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
  let z : World unitInterval T → unitInterval → Aug (acts (a+b)) T → ℝ := fun θ x y =>
    augMass (acts (a+b)) T (θ.2.1.tab x) (θ.2.2.tab x) (θ.2.1.tab x) y
  have mz : ∀ θ y, Measurable fun x => z θ x y := fun θ y => Rule.augMass_meas θ.2.1 θ.2.2 θ.2.1 y
  have z0 : ∀ θ x y, 0 ≤ z θ x y := fun θ x y => augMass_nonneg T _ _ _ (θ.2.1.rows x) (θ.2.2.rows x) (θ.2.1.rows x) y
  have z1 : ∀ θ x, ∑ y, z θ x y = 1 := fun θ x => augMass_sum T (θ.2.1.rows x) (θ.2.2.rows x) (θ.2.1.rows x)
  have mφ : Measurable fun y : unitInterval × Aug (acts (a+b)) T => 𝒟.φ (Aug.run T y.2) :=
    (measurable_of_countable fun y : Aug (acts (a+b)) T => 𝒟.φ (Aug.run T y)).comp measurable_snd
  have mu : Measurable fun y : unitInterval × Aug (acts (a+b)) T => u y.2 := (measurable_of_countable u).comp measurable_snd
  have eφ : ∀ θ : World unitInterval T, ∫ y, 𝒟.φ (Aug.run T y.2) ∂augLaw (acts (a+b)) θ.1.1 θ.2.1 θ.2.2 θ.2.1 = ∫ y, 𝒟.φ y.2 ∂law θ.1.1 θ.2.1 θ.2.2 :=
    fun θ => by
      have := θ.1.2
      exact ru_marg θ.1.1 (mz θ) (z0 θ) (z1 θ) θ.2.1 θ.2.2 (Aug.run T) 𝒟.bd fun x =>
        augMass_run T _ _ _ (θ.2.1.rows x) (θ.2.2.rows x) (θ.2.1.rows x) 𝒟.φ
  have iD : ∀ θ : World unitInterval T, Integrable (fun x => ∑ w, mass (θ.2.1.tab x) (θ.2.2.tab x) w * along true rowSq T (θ.2.2.tab x) 𝒟.π₀ w) θ.1.1 := by
    intro θ
    have := θ.1.2
    refine Integrable.of_bound (Finset.measurable_fun_sum _ fun w _ => (θ.2.1.mass_meas θ.2.2 w).mul
      ((ru_along_meas ru_rowSq_meas T w).comp (θ.2.2.meas.prodMk measurable_const))).aestronglyMeasurable (2 * H) (.of_forall fun x => ?_)
    have m0 := mass_nonneg (θ.2.1.rows x) (θ.2.2.rows x)
    have s0 := fun w => ru_along_nonneg (g := rowSq) (fun k _ _ i _ _ => ru_rowSq_nonneg _ _ i) T _ _ (θ.2.2.rows x) 𝒟.rπ w
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (m0 w) (s0 w))]
    calc _ ≤ ∑ w, mass (θ.2.1.tab x) (θ.2.2.tab x) w * (2 * H) := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (ru_along_le (g := rowSq) zero_le_two (fun k a b i ha hb => ru_rowSq_le ha hb i) hH (θ.2.2.rows x) 𝒟.rπ w) (m0 w)
      _ = _ := by rw [← Finset.sum_mul, mass_sum _ _ _ (θ.2.1.rows x) (θ.2.2.rows x), one_mul]
  have key := h (fun θ : World unitInterval T => augLaw (acts (a+b)) θ.1.1 θ.2.1 θ.2.2 θ.2.1) v 𝒟.D d (fun y => 𝒟.φ (Aug.run T y.2)) (fun y => u y.2) B
    (fun θ => by have := θ.1.2; exact dens_prob θ.1.1 (mz θ) (z0 θ) (z1 θ)) mφ mu (fun y => 𝒟.bd _) (fun y => uB _)
    (fun θ => tv_nonneg _ _) (fun θ => by
      have := θ.1.2
      refine (dens_integral θ.1.1 (mz θ) (z0 θ) (z1 θ) (g := fun y => u y.2) mu fun y => uB _).trans ?_
      refine integral_congr_ae (.of_forall fun x => ?_)
      exact ru_Uacts_mean (θ.2.1.rows x) (θ.2.2.rows x) (θ.2.1.rows x) 𝒟.rπ hb)
    (fun θ => by rw [eφ]; exact root θ) (by rw [eφ]; exact 𝒟.tight) (𝒟.D_design _) n m hn hm (fun θ => by
      have := θ.1.2
      refine (dens_integral θ.1.1 (mz θ) (z0 θ) (z1 θ) (g := fun y => u y.2 ^ 2) (mu.pow_const 2) (b := B ^ 2) fun y => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (uB _) 2).le.trans ?_
      have e : 8 * (H:ℝ) ^ 2 * (𝒟.D θ + 1 / (m:ℝ) ^ 2) = ∫ x, 8 * (H:ℝ) ^ 2 *
          (∑ w, mass (θ.2.1.tab x) (θ.2.2.tab x) w * along true rowSq T (θ.2.2.tab x) 𝒟.π₀ w + 1 / (m:ℝ) ^ 2) ∂θ.1.1 := by
        rw [integral_const_mul, integral_add (iD θ) (integrable_const _)]; simp [ru_Design.D]
      rw [e]
      refine integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun y _ => mul_nonneg (z0 θ x y) (sq_nonneg _))
        (((iD θ).add (integrable_const _)).const_mul _) (.of_forall fun x => ?_)
      exact ru_Uacts_sq (θ.2.1.rows x) (θ.2.2.rows x) (θ.2.1.rows x) 𝒟.rπ hH H1 hm hab h1 h2)
  subst hab
  exact key

end Full
