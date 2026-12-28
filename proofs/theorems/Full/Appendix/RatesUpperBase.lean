import Full.Appendix.RatesUpperTwo
import Full.Appendix.RatesUpperLemma1

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

def ru_ctrl (T : Tree) {t : Tab T} (h : Rows true T t) : Pol unitInterval T := Rule.const unitInterval t h

structure ru_Design (s : Start unitInterval) (q p : Dyn unitInterval T) (π : Pol unitInterval T) where
  p₀ : Tab T
  π₀ : Tab T
  rp : Rows false T p₀
  rπ : Rows true T π₀
  hp : ∀ x, p.tab x = p₀
  hπ : ∀ x, π.tab x = π₀
  φ : Path T → ℝ
  bd : ∀ w, |φ w| ≤ 1
  valid : ∀ (μ : Measure unitInterval) [IsProbabilityMeasure μ] (p' : Dyn unitInterval T) (π' : Pol unitInterval T),
    ∫ y, φ y.2 ∂law μ p' π' - ∫ y, ru_U π' (ru_ctrl T rπ) y ∂law μ p' π' ≤ V s q μ p' π'
  tight : V s q unif p π ≤ ∫ y, φ y.2 ∂law unif p π

theorem ru_s_prob {s : Start unitInterval} (hs : s = .generated unif ∨ s = .recorded) : s.Prob := by
  rintro ν rfl
  rcases hs with h | h
  · injection h with h; rw [h]; infer_instance
  · cases h

theorem ru_design {s : Start unitInterval} (hs : s = .generated unif ∨ s = .recorded) {q p : Dyn unitInterval T} {π : Pol unitInterval T}
    (hq : Homog q) (hp : Homog p) (hπ : Homog π) : Nonempty (ru_Design s q p π) := by
  obtain ⟨q₀, hq⟩ := hq
  obtain ⟨p₀, hp⟩ := hp
  obtain ⟨π₀, hπ⟩ := hπ
  have rp : Rows false T p₀ := hp 0 ▸ p.rows 0
  have rq : Rows false T q₀ := hq 0 ▸ q.rows 0
  have rπ : Rows true T π₀ := hπ 0 ▸ π.rows 0
  have z0 := mass_nonneg rp rπ
  have z1 := mass_sum T p₀ π₀ rp rπ
  have w0 := mass_nonneg rq rπ
  have w1 := mass_sum T q₀ π₀ rq rπ
  let f : Path T → ℝ := fun w => if mass q₀ π₀ w < mass p₀ π₀ w then 1 else 0
  have f01 : ∀ w, f w ∈ Set.Icc (0:ℝ) 1 := fun w => by simp only [f]; split_ifs <;> simp
  let c : ℝ := ∑ w, mass q₀ π₀ w * f w
  have c0 : 0 ≤ c := Finset.sum_nonneg fun w _ => mul_nonneg (w0 w) (f01 w).1
  have c1 : c ≤ 1 := by rw [← w1]; exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (w0 w) (f01 w).2
  have mf : Measurable fun y : unitInterval × Path T => f y.2 := (measurable_of_countable f).comp measurable_snd
  have sub : ∀ (P : Measure (unitInterval × Path T)) [IsProbabilityMeasure P], ∫ y, (f y.2 - c) ∂P = ∫ y, f y.2 ∂P - c := fun P _ => by
    rw [integral_sub (unit_int mf (fun y => f01 _) P) (integrable_const _)]; simp
  refine ⟨⟨p₀, π₀, rp, rπ, hp, hπ, fun w => f w - c, fun w => abs_le.2 ⟨by linarith [(f01 w).1], by linarith [(f01 w).2]⟩, ?_, ?_⟩⟩
  · intro μ _ p' π'
    have := ru_start_prob s (ru_s_prob hs) μ
    have h := ru_gain s (ru_s_prob hs) q μ p' π' (ru_ctrl T rπ) mf fun y => f01 _
    have e : ∫ y, f y.2 ∂law (s.law μ) q (ru_ctrl T rπ) = c := design_mean (p := q) (π := ru_ctrl T rπ) hq (fun _ => rfl) f
    rw [sub]; linarith
  · have hl : s.law unif = unif := by rcases hs with rfl | rfl <;> rfl
    rw [tv_design hl hq hp hπ, sub, design_mean hp hπ f]
    unfold ftv
    simp only [c]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    simp only [f]
    split_ifs with h
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; simp

section design
variable {s : Start unitInterval} {q p : Dyn unitInterval T} {π : Pol unitInterval T} (𝒟 : ru_Design s q p π)

def ru_Design.D (θ : World unitInterval T) : ℝ :=
  ∫ x, ∑ w, mass (θ.2.1.tab x) (θ.2.2.tab x) w * along true rowSq T (θ.2.2.tab x) 𝒟.π₀ w ∂θ.1.1

theorem ru_Design.root (hs : s = .generated unif ∨ s = .recorded) : ∃ a : ℝ, 0 ≤ a ∧ ∀ θ : World unitInterval T,
    ∫ y, 𝒟.φ y.2 ∂law θ.1.1 θ.2.1 θ.2.2 - a * Real.sqrt (𝒟.D θ) ≤ V s q θ.1.1 θ.2.1 θ.2.2 := by
  obtain ⟨H, _, hH⟩ := ru_visits T
  obtain ⟨K, hK⟩ := ru_width true T
  refine ⟨1/2 * Real.sqrt (K * H), by positivity, fun θ => ?_⟩
  have := θ.1.2
  obtain ⟨-, h2, h3⟩ := lemma1 unitInterval T s (ru_s_prob hs) q θ.1.1 θ.2.1 θ.2.2 (ru_ctrl T 𝒟.rπ) (fun _ => 0) measurable_const
    (fun _ => by simp) H K hH hK
  obtain ⟨_, _, e2⟩ := ru_int_along (T := T) ru_rowSq_meas zero_le_two (fun k a b i ha hb => by
    rw [abs_of_nonneg (ru_rowSq_nonneg _ _ _)]; exact ru_rowSq_le ha hb i) θ.1.1 θ.2.1 θ.2.2 (ru_ctrl T 𝒟.rπ)
  rw [e2, Real.sqrt_mul (by positivity), ← mul_assoc] at h3
  have h1 := 𝒟.valid θ.1.1 θ.2.1 θ.2.2
  have h4 := h2.trans h3
  change ∫ y, ru_U θ.2.2 (ru_ctrl T 𝒟.rπ) y ∂law θ.1.1 θ.2.1 θ.2.2 ≤ 1/2 * Real.sqrt (K * H) * Real.sqrt (𝒟.D θ) at h4
  linarith

theorem ru_along_self (T : Tree) (t : Tab T) (w : Path T) : along true rowSq T t t w = 0 := by
  induction T with
  | leaf => rfl
  | node c k f ih =>
    obtain ⟨i, w⟩ := w
    rw [ru_along_node, ih i]
    cases c <;> simp [rowSq]

theorem ru_Design.D_design (P : IsProbabilityMeasure unif) : 𝒟.D (⟨unif, P⟩, p, π) = 0 := by
  unfold ru_Design.D
  simp only [𝒟.hπ, ru_along_self]; simp

theorem ru_Design.D_nonneg (θ : World unitInterval T) : 0 ≤ 𝒟.D θ :=
  integral_nonneg fun x => Finset.sum_nonneg fun w _ => mul_nonneg (mass_nonneg (θ.2.1.rows x) (θ.2.2.rows x) w)
    (ru_along_nonneg (fun k _ _ i _ _ => ru_rowSq_nonneg _ _ i) T _ _ (θ.2.2.rows x) 𝒟.rπ w)

end design

theorem ru_marg {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    {z : unitInterval → Ω → ℝ} (mz : ∀ w, Measurable fun x => z x w) (z0 : ∀ x w, 0 ≤ z x w) (z1 : ∀ x, ∑ w, z x w = 1)
    (p : Dyn unitInterval T) (π : Pol unitInterval T) (r : Ω → Path T) {φ : Path T → ℝ} (bd : ∀ w, |φ w| ≤ 1)
    (h : ∀ x, ∑ a, z x a * φ (r a) = ∑ w, mass (p.tab x) (π.tab x) w * φ w) :
    ∫ y, φ (r y.2) ∂(dens μ fun x w => ENNReal.ofReal (z x w)) = ∫ y, φ y.2 ∂law μ p π := by
  rw [dens_integral μ mz z0 z1 (g := fun y => φ (r y.2)) ((measurable_of_countable fun a => φ (r a)).comp measurable_snd) fun y => bd _,
    int_law μ p π (g := fun y => φ y.2) ((measurable_of_countable φ).comp measurable_snd) fun y => bd _]
  simp_rw [h]

end Full
