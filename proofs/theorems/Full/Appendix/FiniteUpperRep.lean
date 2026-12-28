import Full.Appendix.FiniteUpperSim

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

def tu_rep (m : ℕ) : (T : Tree) → Tab T → Aug (reps m) T → ℝ
  | .leaf, _, _ => 1
  | .node c _ f, q, a => (∏ j, if c then 1 else q.1 (a.2.1 j)) * tu_rep m (f a.1) (q.2 a.1) a.2.2

theorem tu_rep_nonneg (m : ℕ) : ∀ (T : Tree) (q : Tab T), Rows false T q → ∀ a, 0 ≤ tu_rep m T q a
  | .leaf, _, _, _ => zero_le_one
  | .node c k f, q, hq, ⟨i, r, a⟩ => by
    refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) (tu_rep_nonneg m (f i) _ (hq.2 i) a)
    cases c
    · exact (show q.1 ∈ Simplex _ from hq.1).1 _
    · exact zero_le_one

theorem tu_aug_rep (m : ℕ) : ∀ (T : Tree) (p π q : Tab T) (a : Aug (reps m) T),
    augMass (reps m) T p π q a = mass p π (Aug.run T a) * tu_rep m T q a
  | .leaf, _, _, _, _ => by change (1:ℝ) = 1 * 1 * 1; norm_num
  | .node c k f, p, π, q, ⟨i, r, a⟩ => by
    have ih := tu_aug_rep m (f i) (p.2 i) (π.2 i) (q.2 i) a
    change (if c then π.1 i else p.1 i) * (∏ j, if c then π.1 (r j) else q.1 (r j)) * augMass (reps m) (f i) (p.2 i) (π.2 i) (q.2 i) a
      = mass p π (⟨i, Aug.run _ a⟩ : Path (.node c k f)) * ((∏ j, if c then 1 else q.1 (r j)) * tu_rep m (f i) (q.2 i) a)
    have e : (∏ j, if c then π.1 (r j) else q.1 (r j)) = ∏ j, if c then (1:ℝ) else q.1 (r j) := by
      cases c
      · rfl
      · exact Finset.prod_congr rfl fun j _ => Fin.elim0 j
    rw [e, ih, mass_node]; ring

theorem tu_rep_sum (m : ℕ) : ∀ (T : Tree) (q : Tab T), Rows false T q → ∀ g : Path T → ℝ,
    ∑ a : Aug (reps m) T, tu_rep m T q a * g (Aug.run T a) = ∑ w, g w
  | .leaf, _, _, g => by
    change ∑ _a : Unit, (1:ℝ) * g () = ∑ _w : Unit, g ()
    simp
  | .node c k f, q, hq, g => by
    rw [sum_aug, sum_path]
    refine Finset.sum_congr rfl fun i _ => ?_
    have one : ∑ r : Fin (reps m c) → Fin (k+1), ∏ j, (if c then (1:ℝ) else q.1 (r j)) = 1 := by
      cases c
      · have := (Finset.prod_univ_sum (fun _ : Fin (reps m false) => (Finset.univ : Finset (Fin (k+1)))) (fun _ i => q.1 i)).symm
        rw [Fintype.piFinset_univ] at this
        refine this.trans (Finset.prod_eq_one fun j _ => (show q.1 ∈ Simplex _ from hq.1).2)
      · change ∑ r : Fin 0 → Fin (k+1), ∏ j : Fin 0, (1:ℝ) = 1
        simp
    have ih := tu_rep_sum m (f i) (q.2 i) (hq.2 i) fun w => g ⟨i, w⟩
    calc _ = ∑ r : Fin (reps m c) → Fin (k+1), (∏ j, (if c then (1:ℝ) else q.1 (r j))) *
          ∑ a : Aug (reps m) (f i), tu_rep m (f i) (q.2 i) a * g ⟨i, Aug.run _ a⟩ :=
          Finset.sum_congr rfl fun r _ => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            change (∏ j, (if c then (1:ℝ) else q.1 (r j))) * tu_rep m (f i) _ a * g ⟨i, Aug.run _ a⟩ = _
            ring
      _ = _ := by rw [← Finset.sum_mul, one, one_mul, ih]

variable {𝒳 : Type} [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]

theorem tu_dens_single {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (μ : Measure 𝒳) [SFinite μ]
    (z : 𝒳 → Ω → ℝ≥0∞) (y : 𝒳 × Ω) : dens μ z {y} = μ {y.1} * z y.1 y.2 := by
  classical
  have h := lintegral_dens μ (z := z) (fun w => Measurable.of_discrete) (g := Set.indicator {y} 1) (measurable_one.indicator (measurableSet_singleton _))
  rw [lintegral_indicator_one (measurableSet_singleton _)] at h
  rw [h, lintegral_fintype, Finset.sum_eq_single y.1, Finset.sum_eq_single y.2]
  · simp [mul_comm]
  · intro w _ hw
    have : ((y.1, w) : 𝒳 × Ω) ∉ ({y} : Set (𝒳 × Ω)) := fun h => hw (congrArg Prod.snd h)
    rw [Set.indicator_of_notMem this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have : ∀ w, ((x, w) : 𝒳 × Ω) ∉ ({y} : Set (𝒳 × Ω)) := fun w h => hx (congrArg Prod.fst h)
    rw [Finset.sum_eq_zero fun w _ => by rw [Set.indicator_of_notMem (this w), mul_zero], zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

instance tu_aug_nonempty (e : Bool → ℕ) : (T : Tree) → Nonempty (Aug e T)
  | .leaf => ⟨()⟩
  | .node _ _ f => let ⟨a⟩ := tu_aug_nonempty e (f 0); ⟨⟨0, fun _ => 0, a⟩⟩

open Classical in

def tu_ker (q : 𝒳 → Tab T) (y : 𝒳 × Path T) (y' : 𝒳 × Run1 T) : ℝ :=
  if y'.1 = y.1 ∧ Aug.run T y'.2 = y.2 then tu_rep 1 T (q y.1) y'.2 else 0

theorem tu_ker_simplex {q : 𝒳 → Tab T} (hq : ∀ x, Rows false T (q x)) (y : 𝒳 × Path T) : tu_ker q y ∈ Simplex (𝒳 × Run1 T) := by
  classical
  refine ⟨fun y' => ?_, ?_⟩
  · unfold tu_ker; split_ifs
    · exact tu_rep_nonneg 1 T _ (hq _) _
    · exact le_rfl
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y.1]
    · have h := tu_rep_sum 1 T (q y.1) (hq _) fun w => if w = y.2 then 1 else 0
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold tu_ker
      simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun a _ => ?_
      unfold tu_ker
      rw [ite_eq_right fun h => hx h.1]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem tu_ker_law (μ : Measure 𝒳) [IsProbabilityMeasure μ] (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (q : Dyn 𝒳 T) (y' : 𝒳 × Run1 T) :
    augLaw (reps 1) μ p π q {y'} = ∑ y, law μ p π {y} * ENNReal.ofReal (tu_ker q.tab y y') := by
  classical
  unfold augLaw
  rw [tu_dens_single, Finset.sum_eq_single (y'.1, Aug.run T y'.2), law_eq, tu_dens_single]
  · unfold tu_ker
    simp only [and_self, ite_true]
    rw [mul_assoc, ← ENNReal.ofReal_mul (mass_nonneg (p.rows _) (π.rows _) _), tu_aug_rep]
  · intro y _ hy
    unfold tu_ker
    rw [ite_eq_right fun h => hy (Prod.ext h.1.symm h.2.symm), ENNReal.ofReal_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end Full
