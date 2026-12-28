import Full.Appendix.RatesUpperPairPt

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

section law
variable (b : ℕ) (θ : World unitInterval T)

def ru_z (x : unitInterval) (w : Fin b → Path T) : ℝ := ∏ j, mass (θ.2.1.tab x) (θ.2.2.tab x) (w j)

theorem ru_z_meas (w : Fin b → Path T) : Measurable fun x => ru_z b θ x w :=
  Finset.measurable_fun_prod _ fun j _ => θ.2.1.mass_meas θ.2.2 (w j)

theorem ru_z_nonneg (x : unitInterval) (w : Fin b → Path T) : 0 ≤ ru_z b θ x w :=
  Finset.prod_nonneg fun j _ => mass_nonneg (θ.2.1.rows x) (θ.2.2.rows x) _

theorem ru_z_sum (x : unitInterval) : ∑ w, ru_z b θ x w = 1 := ru_draws (mass_sum T _ _ (θ.2.1.rows x) (θ.2.2.rows x)) b

theorem ru_runs_prob : IsProbabilityMeasure (runsLaw b θ.1.1 θ.2.1 θ.2.2) := by
  have := θ.1.2
  exact dens_prob θ.1.1 (ru_z_meas b θ) (ru_z_nonneg b θ) (ru_z_sum b θ)

theorem ru_runs_mean (g : Path T → Path T → ℝ) : ∫ y, g (y.2 0) (y.2 1) ∂runsLaw (b+2) θ.1.1 θ.2.1 θ.2.2 =
    ∫ x, ∑ u, ∑ v, mass (θ.2.1.tab x) (θ.2.2.tab x) u * mass (θ.2.1.tab x) (θ.2.2.tab x) v * g u v ∂θ.1.1 := by
  have := θ.1.2
  have bd : ∀ u v, |g u v| ≤ ∑ r : Path T × Path T, |g r.1 r.2| := fun u v =>
    Finset.single_le_sum (f := fun r : Path T × Path T => |g r.1 r.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (u, v))
  refine (dens_integral θ.1.1 (ru_z_meas (b+2) θ) (ru_z_nonneg (b+2) θ) (ru_z_sum (b+2) θ) (g := fun y => g (y.2 0) (y.2 1))
    ((measurable_of_countable fun w : Fin (b+2) → Path T => g (w 0) (w 1)).comp measurable_snd) fun y => bd _ _).trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact ru_first_two (mass_sum T _ _ (θ.2.1.rows x) (θ.2.2.rows x)) b g

end law

theorem ru_pair_rec {q p : Dyn unitInterval T} {π : Pol unitInterval T} (hq : Homog q) (hp : Homog p) (hπ : Homog π)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → short (fun θ : World unitInterval T => runsLaw (b+2) θ.1.1 θ.2.1 θ.2.2)
      (fun θ => V .recorded q θ.1.1 θ.2.1 θ.2.2) (⟨unif, inferInstance⟩, p, π) α β n ≤ C * (1 / Real.sqrt n) := by
  obtain ⟨q₀, hq⟩ := hq
  obtain ⟨p₀, hp⟩ := hp
  obtain ⟨π₀, hπ⟩ := hπ
  have rp : Rows false T p₀ := hp 0 ▸ p.rows 0
  have rq : Rows false T q₀ := hq 0 ▸ q.rows 0
  have rπ : Rows true T π₀ := hπ 0 ▸ π.rows 0
  obtain ⟨g, g1, g2⟩ := ru_two_runs T rp rq rπ
  let B : ℝ := 1 + ∑ r : Path T × Path T, |g r.1 r.2|
  have gB : ∀ u v, |g u v| ≤ B := fun u v => by
    have := Finset.single_le_sum (f := fun r : Path T × Path T => |g r.1 r.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (u, v))
    simp only [B]; linarith
  have B0 : 0 < B := by
    have : 0 ≤ ∑ r : Path T × Path T, |g r.1 r.2| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [B]; linarith
  obtain ⟨C, C0, h⟩ := ru_one (b := B) hα hβ B0
  refine ⟨C, C0, h _ _ _ (fun y => g (y.2 0) (y.2 1)) (fun θ => ru_runs_prob _ θ)
    ((measurable_of_countable fun w : Fin (b+2) → Path T => g (w 0) (w 1)).comp measurable_snd) (fun y => gB _ _) (fun θ => tv_nonneg _ _) (fun θ => ?_) ?_⟩
  · have := θ.1.2
    rw [ru_runs_mean]
    change _ ≤ tv (law θ.1.1 θ.2.1 θ.2.2) (law θ.1.1 q θ.2.2)
    rw [tv_shared]
    have m0 := fun x => mass_nonneg (θ.2.1.rows x) (θ.2.2.rows x)
    have m1 := fun x => mass_sum T _ _ (θ.2.1.rows x) (θ.2.2.rows x)
    refine integral_mono (Integrable.of_bound (Finset.measurable_fun_sum _ fun u _ => Finset.measurable_fun_sum _ fun v _ =>
      ((θ.2.1.mass_meas θ.2.2 u).mul (θ.2.1.mass_meas θ.2.2 v)).mul_const _).aestronglyMeasurable B (.of_forall fun x => ?_))
      (Integrable.of_bound (ftv_meas (θ.2.1.mass_meas θ.2.2) (q.mass_meas θ.2.2)).aestronglyMeasurable 1 (.of_forall fun x => ?_)) fun x => ?_
    · rw [Real.norm_eq_abs]
      calc _ ≤ ∑ u, ∑ v, mass (θ.2.1.tab x) (θ.2.2.tab x) u * mass (θ.2.1.tab x) (θ.2.2.tab x) v * B :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (m0 x u) (m0 x v))]
              exact mul_le_mul_of_nonneg_left (gB u v) (mul_nonneg (m0 x u) (m0 x v))))
        _ = B := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum, m1 x, mul_one, m1 x, one_mul]
    · rw [Real.norm_of_nonneg (ftv_nonneg _ _)]
      exact ftv_le_one _ (q.rows x) (θ.2.1.rows x) (θ.2.2.rows x)
    · change _ ≤ ftv _ (mass (q.tab x) _)
      rw [hq]; exact g2 _ _ (θ.2.1.rows x) (θ.2.2.rows x)
  · rw [ru_runs_mean]
    change V .recorded q unif p π ≤ _
    rw [tv_design rfl hq hp hπ]
    simp only [hp, hπ, g1]; simp

theorem ru_pair_root {s : Start unitInterval} (hs : s = .generated unif ∨ s = .recorded) {q p : Dyn unitInterval T} {π : Pol unitInterval T}
    (𝒟 : ru_Design s q p π) (θ : World unitInterval T) :
    ∫ y, 𝒟.φ y.2 ∂law θ.1.1 θ.2.1 θ.2.2 - dep T * Real.sqrt (Fintype.card (Path T)) *
      Real.sqrt (∫ x, sqd (mass (θ.2.1.tab x) (θ.2.2.tab x)) (mass 𝒟.p₀ 𝒟.π₀) ∂θ.1.1) ≤ V s q θ.1.1 θ.2.1 θ.2.2 := by
  have := θ.1.2
  obtain ⟨H, _, hH⟩ := ru_visits T
  obtain ⟨K, hK⟩ := ru_width true T
  obtain ⟨-, h2, -⟩ := lemma1 unitInterval T s (ru_s_prob hs) q θ.1.1 θ.2.1 θ.2.2 (ru_ctrl T 𝒟.rπ) (fun _ => 0) measurable_const
    (fun _ => by simp) H K hH hK
  obtain ⟨_, _, e1⟩ := ru_int_along (T := T) ru_rowTV_meas zero_le_one (fun k a b i ha hb => by
    rw [abs_of_nonneg (ru_rowTV_nonneg _ _ _)]; exact ru_rowTV_le ha hb i) θ.1.1 θ.2.1 θ.2.2 (ru_ctrl T 𝒟.rπ)
  rw [e1] at h2
  have h1 := 𝒟.valid θ.1.1 θ.2.1 θ.2.2
  set P := θ.1.1
  let z : unitInterval → Path T → ℝ := fun x => mass (θ.2.1.tab x) (θ.2.2.tab x)
  let a := mass 𝒟.p₀ 𝒟.π₀
  have z0 := fun x => mass_nonneg (θ.2.1.rows x) (θ.2.2.rows x)
  have zl := fun x => mass_le_one (θ.2.1.rows x) (θ.2.2.rows x)
  have a01 : ∀ w, a w ∈ Set.Icc (0:ℝ) 1 := fun w => ⟨mass_nonneg 𝒟.rp 𝒟.rπ w, mass_le_one 𝒟.rp 𝒟.rπ w⟩
  let g : unitInterval → ℝ := fun x => ∑ w, |z x w - a w|
  have g0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have mz : ∀ w, Measurable fun x => z x w := θ.2.1.mass_meas θ.2.2
  have mg : Measurable g := Finset.measurable_fun_sum _ fun w _ => measurable_abs.comp ((mz w).sub_const _)
  have gc : ∀ x, g x ≤ Fintype.card (Path T) := fun x => by
    refine (Finset.sum_le_sum fun w _ => (diff_unit ⟨z0 x w, zl x w⟩ (a01 w)).2).trans (le_of_eq ?_)
    simp
  have ig : Integrable g P := Integrable.of_bound mg.aestronglyMeasurable (Fintype.card (Path T)) (.of_forall fun x => by
    rw [Real.norm_of_nonneg (g0 x)]; exact gc x)
  have ig2 : Integrable (fun x => g x ^ 2) P := Integrable.of_bound (mg.pow_const 2).aestronglyMeasurable ((Fintype.card (Path T) : ℝ) ^ 2)
    (.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (g0 x) (gc x) 2)
  have ms : Measurable fun x => sqd (z x) a := Finset.measurable_fun_sum _ fun w _ => ((mz w).sub_const _).pow_const 2
  have is : Integrable (fun x => sqd (z x) a) P := Integrable.of_bound ms.aestronglyMeasurable (Fintype.card (Path T)) (.of_forall fun x => by
    rw [Real.norm_of_nonneg (sqd_nonneg _ _)]
    refine (sqd_le (fun w => ⟨z0 x w, zl x w⟩) a01).trans ((le_of_eq ?_).trans (gc x))
    exact Finset.sum_congr rfl fun w _ => abs_sub_comm _ _)
  have h3 : ∫ x, ∑ w, z x w * along true rowTV T (θ.2.2.tab x) 𝒟.π₀ w ∂P ≤ dep T * ∫ x, g x ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun w _ => mul_nonneg (z0 x w)
      (ru_along_nonneg (g := rowTV) (fun k _ _ i _ _ => ru_rowTV_nonneg _ _ i) T _ _ (θ.2.2.rows x) 𝒟.rπ w)) (ig.const_mul _) (.of_forall fun x => ?_)
    have := ru_path_err T _ _ _ _ (θ.2.1.rows x) (θ.2.2.rows x) 𝒟.rp 𝒟.rπ 1 1 zero_le_one zero_le_one
    simpa only [one_mul] using this
  have h4 : (∫ x, g x ∂P) ^ 2 ≤ Fintype.card (Path T) * ∫ x, sqd (z x) a ∂P := by
    refine (ru_sq_int P ig ig2).trans ?_
    rw [← integral_const_mul]
    refine integral_mono ig2 (is.const_mul _) fun x => ?_
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Path T))) (f := fun w => |z x w - a w|)
    simp only [sq_abs, Finset.card_univ] at this
    exact this
  have h5 : ∫ x, g x ∂P ≤ Real.sqrt (Fintype.card (Path T)) * Real.sqrt (∫ x, sqd (z x) a ∂P) := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.le_sqrt_of_sq_le h4
  have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (dep T))
  have h7 : ∫ y, ru_U θ.2.2 (ru_ctrl T 𝒟.rπ) y ∂law P θ.2.1 θ.2.2 ≤ dep T * (Real.sqrt (Fintype.card (Path T)) * Real.sqrt (∫ x, sqd (z x) a ∂P)) :=
    h2.trans (h3.trans h6)
  rw [← mul_assoc] at h7
  change _ - dep T * Real.sqrt (Fintype.card (Path T)) * Real.sqrt (∫ x, sqd (z x) a ∂P) ≤ _
  linarith

theorem ru_pair_gen {q p : Dyn unitInterval T} {π : Pol unitInterval T} (hq : Homog q) (hp : Homog p) (hπ : Homog π)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → short (fun θ : World unitInterval T => runsLaw (b+2) θ.1.1 θ.2.1 θ.2.2)
      (fun θ => V (.generated unif) q θ.1.1 θ.2.1 θ.2.2) (⟨unif, inferInstance⟩, p, π) α β n ≤ C * quart n := by
  obtain ⟨𝒟⟩ := ru_design (.inl rfl) hq hp hπ
  let a := mass 𝒟.p₀ 𝒟.π₀
  have a01 : ∀ w, a w ∈ Set.Icc (0:ℝ) 1 := fun w => ⟨mass_nonneg 𝒟.rp 𝒟.rπ w, mass_le_one 𝒟.rp 𝒟.rπ w⟩
  have c0 : (0:ℝ) < Fintype.card (Path T) := by exact_mod_cast Fintype.card_pos
  obtain ⟨C, C0, h⟩ := ru_root (a := dep T * Real.sqrt (Fintype.card (Path T))) (b := 1) (c := Fintype.card (Path T)) hα hβ (by positivity) one_pos c0
  have eφ : ∀ θ : World unitInterval T, ∫ y, 𝒟.φ (y.2 0) ∂runsLaw (b+2) θ.1.1 θ.2.1 θ.2.2 = ∫ y, 𝒟.φ y.2 ∂law θ.1.1 θ.2.1 θ.2.2 := fun θ => by
    have := θ.1.2
    refine (ru_runs_mean b θ fun u _ => 𝒟.φ u).trans ?_
    rw [int_law θ.1.1 θ.2.1 θ.2.2 (g := fun y => 𝒟.φ y.2) ((measurable_of_countable 𝒟.φ).comp measurable_snd) fun y => 𝒟.bd _]
    refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun u _ => ?_)
    simp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, mass_sum T _ _ (θ.2.1.rows x) (θ.2.2.rows x), mul_one]
  refine ⟨C, C0, h _ _ (fun θ : World unitInterval T => ∫ x, sqd (mass (θ.2.1.tab x) (θ.2.2.tab x)) a ∂θ.1.1) _
    (fun y => 𝒟.φ (y.2 0)) (fun y => ker a (y.2 0) (y.2 1)) (fun θ => ru_runs_prob _ θ)
    ((measurable_of_countable fun w : Fin (b+2) → Path T => 𝒟.φ (w 0)).comp measurable_snd)
    ((measurable_of_countable fun w : Fin (b+2) → Path T => ker a (w 0) (w 1)).comp measurable_snd)
    (fun y => 𝒟.bd _) (fun y => ker_abs a01 _ _) (fun θ => tv_nonneg _ _) (fun θ => integral_nonneg fun x => sqd_nonneg _ _) (fun θ => ?_) (fun θ => ?_) ?_ ?_⟩
  · rw [ru_runs_mean]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [← ker_mean (mass_sum T _ _ (θ.2.1.rows x) (θ.2.2.rows x)) a, Fintype.sum_prod_type]
  · rw [eφ]; exact ru_pair_root (.inl rfl) 𝒟 θ
  · rw [eφ]; exact 𝒟.tight
  · simp only [𝒟.hp, 𝒟.hπ]
    simp [a, sqd_self]

theorem ru_pair (T : Tree) (s : Start unitInterval) (hs : s = .generated unif ∨ s = .recorded)
    (q p : Dyn unitInterval T) (π : Pol unitInterval T) (hq : Homog q) (hp : Homog p) (hπ : Homog π) (_ : Pos q π) (_ : Pos p π)
    (_ : ∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w)
    (α β : ℝ) (hα : 0 < α) (_ : α ≤ 1/4) (hβ : 0 < β) (_ : β ≤ 1/4) (b : ℕ) (hb : 2 ≤ b) :
    let v := fun θ : World unitInterval T => V s q θ.1.1 θ.2.1 θ.2.2
    let d : World unitInterval T := (⟨unif, inferInstance⟩, p, π)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → short (fun θ => runsLaw b θ.1.1 θ.2.1 θ.2.2) v d α β n ≤
      C * (match s with | .recorded => 1 / Real.sqrt n | .generated _ => quart n) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rcases hs with rfl | rfl
  · exact ru_pair_gen hq hp hπ hα hβ b
  · exact ru_pair_rec hq hp hπ hα hβ b

end Full
