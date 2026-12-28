import Full.Appendix.Defs
import Full.MainRates
import Full.Conc
import Full.Pairs

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {T : Tree}

section extra
variable {e : Bool → ℕ}

theorem sum_aug {c : Bool} {k : ℕ} (f : Fin (k+1) → Tree) {A : Type*} [AddCommMonoid A]
    (g : Aug e (.node c k f) → A) :
    ∑ a, g a = ∑ i, ∑ r : Fin (e c) → Fin (k+1), ∑ a : Aug e (f i), g ⟨i, r, a⟩ := by
  refine (Fintype.sum_sigma (α := fun i => (Fin (e c) → Fin (k+1)) × Aug e (f i)) g).trans ?_
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _

theorem augMass_nonneg : ∀ (T : Tree) (p π q : Tab T), Rows false T p → Rows true T π → Rows false T q →
    ∀ a : Aug e T, 0 ≤ augMass e T p π q a
  | .leaf, _, _, _, _, _, _, _ => zero_le_one
  | .node c k f, p, π, q, hp, hπ, hq, ⟨i, r, a⟩ => by
    refine mul_nonneg (mul_nonneg ?_ (Finset.prod_nonneg fun j _ => ?_))
      (augMass_nonneg (f i) _ _ _ (hp.2 i) (hπ.2 i) (hq.2 i) a)
    · cases c
      · exact (show p.1 ∈ Simplex _ from hp.1).1 i
      · exact (show π.1 ∈ Simplex _ from hπ.1).1 i
    · cases c
      · exact (show q.1 ∈ Simplex _ from hq.1).1 _
      · exact (show π.1 ∈ Simplex _ from hπ.1).1 _

theorem augMass_run : ∀ (T : Tree) (p π q : Tab T), Rows false T p → Rows true T π → Rows false T q →
    ∀ g : Path T → ℝ, ∑ a : Aug e T, augMass e T p π q a * g (Aug.run T a) = ∑ w, mass p π w * g w
  | .leaf, _, _, _, _, _, _, g => by
    change ∑ _a : Unit, (1:ℝ) * g () = ∑ _w : Unit, (1 * 1 : ℝ) * g ()
    simp
  | .node c k f, p, π, q, hp, hπ, hq, g => by
    rw [sum_aug, sum_path]
    refine Finset.sum_congr rfl fun i _ => ?_
    have one : ∑ r : Fin (e c) → Fin (k+1), ∏ j, (if c then π.1 (r j) else q.1 (r j)) = 1 := by
      have := (Finset.prod_univ_sum (fun _ : Fin (e c) => (Finset.univ : Finset (Fin (k+1))))
        (fun _ i => if c then π.1 i else q.1 i)).symm
      rw [Fintype.piFinset_univ] at this
      rw [this]
      refine Finset.prod_eq_one fun j _ => ?_
      cases c
      · exact (show q.1 ∈ Simplex _ from hq.1).2
      · exact (show π.1 ∈ Simplex _ from hπ.1).2
    have ih := augMass_run (f i) (p.2 i) (π.2 i) (q.2 i) (hp.2 i) (hπ.2 i) (hq.2 i) fun w => g ⟨i, w⟩
    calc _ = ∑ r : Fin (e c) → Fin (k+1), (∏ j, (if c then π.1 (r j) else q.1 (r j))) *
          ((if c then π.1 i else p.1 i) * ∑ a : Aug e (f i), augMass e (f i) (p.2 i) (π.2 i) (q.2 i) a * g ⟨i, Aug.run _ a⟩) :=
          Finset.sum_congr rfl fun r _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            change (if c then π.1 i else p.1 i) * (∏ j, (if c then π.1 (r j) else q.1 (r j))) * augMass e (f i) _ _ _ a * g ⟨i, Aug.run _ a⟩ = _
            ring
      _ = _ := by
          rw [← Finset.sum_mul, one, one_mul, ih, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mass_node, mul_assoc]

theorem augMass_sum (T : Tree) {p π q : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (hq : Rows false T q) :
    ∑ a : Aug e T, augMass e T p π q a = 1 := by
  have := augMass_run (e := e) T p π q hp hπ hq fun _ => 1
  simpa [mass_sum T p π hp hπ] using this

theorem augMass_le_one (T : Tree) {p π q : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (hq : Rows false T q)
    (a : Aug e T) : augMass e T p π q a ≤ 1 := by
  rw [← augMass_sum (e := e) T hp hπ hq]
  exact Finset.single_le_sum (fun a _ => augMass_nonneg T p π q hp hπ hq a) (Finset.mem_univ a)

theorem augMass_meas : ∀ (T : Tree) (a : Aug e T), Measurable fun t : Tab T × Tab T × Tab T => augMass e T t.1 t.2.1 t.2.2 a
  | .leaf, _ => measurable_const
  | .node c k f, ⟨i, r, a⟩ => by
    have m1 : Measurable fun t : Tab (.node c k f) × Tab (.node c k f) × Tab (.node c k f) => t.1.1 :=
      (meas_row f).comp measurable_fst
    have m2 : Measurable fun t : Tab (.node c k f) × Tab (.node c k f) × Tab (.node c k f) => t.2.1.1 :=
      (meas_row f).comp (measurable_fst.comp measurable_snd)
    have m3 : Measurable fun t : Tab (.node c k f) × Tab (.node c k f) × Tab (.node c k f) => t.2.2.1 :=
      (meas_row f).comp (measurable_snd.comp measurable_snd)
    have ih := (augMass_meas (f i) a).comp (g := fun t : Tab (f i) × Tab (f i) × Tab (f i) => augMass e (f i) t.1 t.2.1 t.2.2 a)
      (f := fun t : Tab (.node c k f) × Tab (.node c k f) × Tab (.node c k f) => (t.1.2 i, t.2.1.2 i, t.2.2.2 i))
      (((meas_child f i).comp measurable_fst).prodMk (((meas_child f i).comp (measurable_fst.comp measurable_snd)).prodMk
        ((meas_child f i).comp (measurable_snd.comp measurable_snd))))
    have a1 : Measurable fun t : Tab (.node c k f) × Tab (.node c k f) × Tab (.node c k f) =>
        if c then t.2.1.1 i else t.1.1 i := by
      cases c
      · exact (measurable_pi_apply i).comp m1
      · exact (measurable_pi_apply i).comp m2
    have a2 : Measurable fun t : Tab (.node c k f) × Tab (.node c k f) × Tab (.node c k f) =>
        ∏ j, if c then t.2.1.1 (r j) else t.2.2.1 (r j) := by
      refine Finset.measurable_fun_prod _ fun j _ => ?_
      cases c
      · exact (measurable_pi_apply (r j)).comp m3
      · exact (measurable_pi_apply (r j)).comp m2
    exact (a1.mul a2).mul ih

theorem Rule.augMass_meas (p : Dyn 𝒳 T) (π : Pol 𝒳 T) (q : Dyn 𝒳 T) (a : Aug e T) :
    Measurable fun x => augMass e T (p.tab x) (π.tab x) (q.tab x) a :=
  (Full.augMass_meas T a).comp (p.meas.prodMk (π.meas.prodMk q.meas))

end extra

section finite
variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

theorem dens_prob (μ : Measure 𝒳) [IsProbabilityMeasure μ] {z : 𝒳 → Ω → ℝ} (mz : ∀ w, Measurable fun x => z x w)
    (z0 : ∀ x w, 0 ≤ z x w) (z1 : ∀ x, ∑ w, z x w = 1) :
    IsProbabilityMeasure (dens μ fun x w => ENNReal.ofReal (z x w)) := by
  constructor
  rw [dens_univ μ fun w => (mz w).ennreal_ofReal]
  have : ∀ x, ∑ w, ENNReal.ofReal (z x w) = 1 := fun x => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => z0 x w, z1 x, ENNReal.ofReal_one]
  simp [this]

theorem dens_integral (μ : Measure 𝒳) [IsProbabilityMeasure μ] {z : 𝒳 → Ω → ℝ} (mz : ∀ w, Measurable fun x => z x w)
    (z0 : ∀ x w, 0 ≤ z x w) (z1 : ∀ x, ∑ w, z x w = 1) {g : 𝒳 × Ω → ℝ} (mg : Measurable g) {b : ℝ}
    (hg : ∀ y, |g y| ≤ b) : ∫ y, g y ∂(dens μ fun x w => ENNReal.ofReal (z x w)) = ∫ x, ∑ w, z x w * g (x, w) ∂μ := by
  have mu : Measurable fun y : 𝒳 × Ω => z y.1 y.2 := meas_uncurry mz
  have z2 : ∀ x w, z x w ≤ 1 := fun x w => by
    rw [← z1 x]; exact Finset.single_le_sum (fun w _ => z0 x w) (Finset.mem_univ w)
  unfold dens
  rw [integral_withDensity_eq_integral_toReal_smul mu.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e : ∀ y : 𝒳 × Ω, (ENNReal.ofReal (z y.1 y.2)).toReal • g y = z y.1 y.2 * g y := fun y => by
    rw [ENNReal.toReal_ofReal (z0 _ _), smul_eq_mul]
  simp_rw [e]
  refine (int_prod_count (f := fun x w => z x w * g (x, w)) μ (fun w => (mz w).mul (mg.comp (measurable_id.prodMk measurable_const)))
      (h := fun _ => b) (integrable_const b) fun x w => ?_).2
  rw [abs_mul, abs_of_nonneg (z0 x w)]
  calc _ ≤ 1 * |g (x, w)| := mul_le_mul_of_nonneg_right (z2 x w) (abs_nonneg _)
    _ ≤ b := by rw [one_mul]; exact hg _

end finite

end Full
