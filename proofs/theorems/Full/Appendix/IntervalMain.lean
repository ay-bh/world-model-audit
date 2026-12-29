import Full.Appendix.IntervalScore

/-! The ordinary-log limit on decision loss under bounds on action probabilities. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳] {S : Tree} {l u : ℝ} {d : 𝒳 → Advice S fun _ => 0}

def flScore (l u : ℝ) (d : 𝒳 → Advice S fun _ => 0) (φ : 𝒳 × (Path S × Fin 3) → ℝ) (y : 𝒳 × Path (Bin S)) : ℝ :=
  lift S (fun _ => 0) (fun h a o => flSc l u (d y.1 h) (fun j => φ (y.1, (h, j))) a o) y.2

theorem flBil_meas (P₁ P₂ N₁ N₂ : ℝ) : Measurable (flBil P₁ P₂ N₁ N₂) := by
  have m : ∀ j : Fin 3, Measurable fun t : Fin 3 → ℝ => t j := fun j => measurable_pi_apply j
  have c : ∀ r : ℝ, Measurable fun _ : Fin 3 → ℝ => r := fun r => measurable_const
  exact (m 2).mul ((((m 0).mul (c P₁)).add (((c 1).sub (m 0)).mul (c P₂))).sub
    (((m 1).mul (c N₁)).add (((c 1).sub (m 1)).mul (c N₂))))

theorem flScore_meas (md : ∀ h, Measurable fun x => d x h) {φ : 𝒳 × (Path S × Fin 3) → ℝ} (mφ : Measurable φ) :
    Measurable (flScore l u d φ) := by
  refine meas_uncurry (f := fun x w => lift S (fun _ => 0) (fun h a o => flSc l u (d x h) (fun j => φ (x, (h, j))) a o) w)
    fun w => lift_meas (fun h a o => ?_) w
  have m : Measurable fun q : (Fin 3 → ℝ) × Fin 2 => flSc l u q.2 q.1 a o :=
    meas_uncurry (f := fun (t : Fin 3 → ℝ) (c : Fin 2) => flSc l u c t a o) fun c => flBil_meas _ _ _ _
  have m1 : Measurable fun x => fun j : Fin 3 => φ (x, (h, j)) := Measurable.of_eval fun j => slice_meas mφ (h, j)
  have m2 : Measurable fun x => ((fun j : Fin 3 => φ (x, (h, j))), (d x h : Fin 2)) := m1.prodMk (md h)
  have key := m.comp m2
  exact key

theorem flScore_abs (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) {φ : 𝒳 × (Path S × Fin 3) → ℝ}
    (hφ : ∀ y, φ y ∈ Set.Icc (0:ℝ) 1) (y : 𝒳 × Path (Bin S)) : |flScore l u d φ y| ≤ 2 * flK l u := by
  obtain ⟨x, w⟩ := y
  obtain ⟨h, a, o, rfl⟩ := glue_surj S _ w
  unfold flScore
  rw [lift_glue]
  exact flSc_abs l0 lu u1 _ (fun j => hφ _) a o

def flN (l u : ℝ) (d : 𝒳 → Advice S fun _ => 0) (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S))
    (φ : 𝒳 × (Path S × Fin 3) → ℝ) (x : 𝒳) (h : Path S) : ℝ :=
  flVal l u (flA (d x) (π.tab x) h) (flV (d x) (p.tab x) h) (flV' (d x) (p.tab x) h) fun j => φ (x, (h, j))

theorem flScore_fiber (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)) (φ : 𝒳 × (Path S × Fin 3) → ℝ) (x : 𝒳) :
    ∑ w, mass (p.tab x) (π.tab x) w * flScore l u d φ (x, w)
      = ∑ h, reach S (fun _ => 0) (p.tab x) (π.tab x) h * flN l u d p π φ x h := by
  rw [sum_glue]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold flN
  rw [← flSc_mean l u _ _ _ (d x h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  have hO : outp S (fun _ => 0) (p.tab x) h a o = flRow 1 (succ S (fun _ => 0) (p.tab x) h a) o := by
    rw [succ_eq]; exact congrFun (fl_row_eq (outp_simplex S _ _ (p.rows x) h a) 1) o
  have hF : fin S (fun _ => 0) (π.tab x) h a = flRow (1 - d x h) (flA (d x) (π.tab x) h) a :=
    congrFun (fl_row_eq (fin_simplex S _ _ (π.rows x) h) (other (d x) h)) a
  have hV : succ S (fun _ => 0) (p.tab x) h a
      = if a = 1 - d x h then flV (d x) (p.tab x) h else flV' (d x) (p.tab x) h := by
    rcases fl_other_or (d x h) a with e | e
    · rw [ite_eq_left e, e]; rfl
    · rw [ite_eq_right (by rw [e]; exact fl_other_ne (d x h)), e]; rfl
  unfold flScore
  rw [mass_glue, lift_glue, hO, hF, hV]
  ring

theorem flScore_int (md : ∀ h, Measurable fun x => d x h) (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)) {φ : 𝒳 × (Path S × Fin 3) → ℝ}
    (mφ : Measurable φ) (hφ : ∀ y, φ y ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun x => ∑ h, reach S (fun _ => 0) (p.tab x) (π.tab x) h * flN l u d p π φ x h) μ ∧
    ∫ y, flScore l u d φ y ∂(law μ p π)
      = ∫ x, ∑ h, reach S (fun _ => 0) (p.tab x) (π.tab x) h * flN l u d p π φ x h ∂μ := by
  have ms := flScore_meas (l := l) (u := u) md mφ
  have e := int_law μ p π ms (flScore_abs l0 lu u1 hφ)
  constructor
  · have mm : Measurable fun x => ∑ w, mass (p.tab x) (π.tab x) w * flScore l u d φ (x, w) :=
      Finset.measurable_fun_sum _ fun w _ => (p.mass_meas π w).mul (slice_meas ms w)
    refine (Integrable.of_bound mm.aestronglyMeasurable (2 * flK l u) (.of_forall fun x => ?_)).congr
      (.of_forall fun x => flScore_fiber p π φ x)
    have z0 := mass_nonneg (p.rows x) (π.rows x)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ w, mass (p.tab x) (π.tab x) w * (2 * flK l u) := Finset.sum_le_sum fun w _ => by
          rw [abs_mul, abs_of_nonneg (z0 w)]
          exact mul_le_mul_of_nonneg_left (flScore_abs l0 lu u1 hφ _) (z0 w)
      _ = 2 * flK l u := by rw [← Finset.sum_mul, mass_sum _ _ _ (p.rows x) (π.rows x), one_mul]
  · rw [e]; exact integral_congr_ae (.of_forall fun x => flScore_fiber p π φ x)

theorem flScore_valid (md : ∀ h, Measurable fun x => d x h) (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)) (ok : ∀ x, flOk l u (d x) (π.tab x))
    {φ : 𝒳 × (Path S × Fin 3) → ℝ} (mφ : Measurable φ) (hφ : ∀ y, φ y ∈ Set.Icc (0:ℝ) 1) :
    ∫ y, flScore l u d φ y ∂(law μ p π) ≤ meanBound l u d μ p π := by
  obtain ⟨i, e⟩ := flScore_int (d := d) md l0 lu u1 μ p π mφ hφ
  rw [e]
  refine integral_mono i (flM_int md l0 u1 μ p π ok) fun x => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_left ?_ (reach_nonneg S _ _ _ (p.rows x) (π.rows x) h)
  rw [fl_boundAt (π.rows x)]
  exact flVal_le fun j => hφ _

def flBest (l u : ℝ) (d : 𝒳 → Advice S fun _ => 0) (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S))
    (y : 𝒳 × (Path S × Fin 3)) : ℝ :=
  let A := flA (d y.1) (π.tab y.1) y.2.1
  let v := flV (d y.1) (p.tab y.1) y.2.1
  let v' := flV' (d y.1) (p.tab y.1) y.2.1
  flPick (A * v / u) (1 - A * (1 - v) / l) ((1 - A) * v' / (1 - u)) (1 - (1 - A) * (1 - v') / (1 - l)) y.2.2

theorem flPick_meas (j : Fin 3) : Measurable fun y : (ℝ × ℝ) × (ℝ × ℝ) => flPick y.1.1 y.1.2 y.2.1 y.2.2 j := by
  have m1 : Measurable fun y : (ℝ × ℝ) × (ℝ × ℝ) => y.1.1 := by fun_prop
  have m2 : Measurable fun y : (ℝ × ℝ) × (ℝ × ℝ) => y.1.2 := by fun_prop
  have m3 : Measurable fun y : (ℝ × ℝ) × (ℝ × ℝ) => y.2.1 := by fun_prop
  have m4 : Measurable fun y : (ℝ × ℝ) × (ℝ × ℝ) => y.2.2 := by fun_prop
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · change Measurable fun y : (ℝ × ℝ) × (ℝ × ℝ) => if y.1.2 ≤ y.1.1 then (1:ℝ) else 0
    exact Measurable.ite (measurableSet_le m2 m1) measurable_const measurable_const
  · change Measurable fun y : (ℝ × ℝ) × (ℝ × ℝ) => if y.2.1 ≤ y.2.2 then (1:ℝ) else 0
    exact Measurable.ite (measurableSet_le m3 m4) measurable_const measurable_const
  · change Measurable fun y : (ℝ × ℝ) × (ℝ × ℝ) => if 0 ≤ max y.1.1 y.1.2 - min y.2.1 y.2.2 then (1:ℝ) else 0
    exact Measurable.ite (measurableSet_le measurable_const ((m1.max m2).sub (m3.min m4))) measurable_const measurable_const

theorem flBest_meas (md : ∀ h, Measurable fun x => d x h) (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)) :
    Measurable (flBest l u d p π) := by
  refine meas_uncurry (f := fun x (q : Path S × Fin 3) => flBest l u d p π (x, q)) fun q => ?_
  have a := flA_meas md π.meas q.1
  have v := flV_meas md p.meas q.1
  have v' := flV'_meas md p.meas q.1
  have c : ∀ r : ℝ, Measurable fun _ : 𝒳 => r := fun r => measurable_const
  have P₁ := (a.mul v).div_const u
  have P₂ := (c 1).sub ((a.mul ((c 1).sub v)).div_const l)
  have N₁ := (((c 1).sub a).mul v').div_const (1-u)
  have N₂ := (c 1).sub ((((c 1).sub a).mul ((c 1).sub v')).div_const (1-l))
  have key := (flPick_meas q.2).comp ((P₁.prodMk P₂).prodMk (N₁.prodMk N₂))
  exact key

theorem flScore_tight (md : ∀ h, Measurable fun x => d x h) (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (p : Dyn 𝒳 (Bin S)) (π : Pol 𝒳 (Bin S)) (ok : ∀ x, flOk l u (d x) (π.tab x))
    {φ : 𝒳 × (Path S × Fin 3) → ℝ} (mφ : Measurable φ) (hφ : ∀ y, φ y ∈ Set.Icc (0:ℝ) 1) :
    meanBound l u d μ p π - 2 * flK l u * ∫ y, |φ y - flBest l u d p π y|
        ∂(dens μ fun x (q : Path S × Fin 3) => ENNReal.ofReal (reach S (fun _ => 0) (p.tab x) (π.tab x) q.1))
      ≤ ∫ y, flScore l u d φ y ∂(law μ p π) := by
  have mb := flBest_meas (l := l) (u := u) md p π
  have hb : ∀ y, flBest l u d p π y ∈ Set.Icc (0:ℝ) 1 := fun y => flPick_mem _ _ _ _ _
  have mD : Measurable fun y => |φ y - flBest l u d p π y| := (mφ.sub mb).abs
  have hD : ∀ y, |φ y - flBest l u d p π y| ∈ Set.Icc (0:ℝ) 1 := fun y => diff_unit (hφ y) (hb y)
  have r0 : ∀ x h, 0 ≤ reach S (fun _ => 0) (p.tab x) (π.tab x) h := fun x h => reach_nonneg S _ _ _ (p.rows x) (π.rows x) h
  have r1 : ∀ x h, reach S (fun _ => 0) (p.tab x) (π.tab x) h ≤ 1 := fun x h => by
    rw [← reach_sum (p.rows x) (π.rows x)]
    exact Finset.single_le_sum (fun h _ => r0 x h) (Finset.mem_univ h)
  have mr : ∀ q : Path S × Fin 3, Measurable fun x => reach S (fun _ => 0) (p.tab x) (π.tab x) q.1 := fun q =>
    (reach_meas S _ q.1).comp (p.meas.prodMk π.meas)
  rw [int_dens μ (z := fun x (q : Path S × Fin 3) => reach S (fun _ => 0) (p.tab x) (π.tab x) q.1) mr
    (fun x q => r0 x q.1) (integrable_const (1:ℝ)) (fun x q => r1 x q.1) mD fun y => unit_abs (hD y)]
  obtain ⟨i, e⟩ := flScore_int (d := d) md l0 lu u1 μ p π mφ hφ
  have iA := fiber_int μ (g := fun x q => |φ (x, q) - flBest l u d p π (x, q)|) mr (fun x q => r0 x q.1) (fun x q => r1 x q.1)
    (fun q => slice_meas mD q) fun x q => unit_abs (hD (x, q))
  have iB := flM_int md l0 u1 μ p π ok
  rw [e, ← integral_const_mul]
  change (∫ x, flM l u (d x) (p.tab x) (π.tab x) ∂μ) - _ ≤ _
  rw [← integral_sub iB (iA.const_mul _)]
  refine integral_mono (iB.sub (iA.const_mul _)) i fun x => ?_
  change (∑ h, _) - 2 * flK l u * ∑ q : Path S × Fin 3, _ ≤ ∑ h, _
  rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun h _ => ?_
  have pull : ∑ j : Fin 3, reach S (fun _ => 0) (p.tab x) (π.tab x) h * |φ (x, (h, j)) - flBest l u d p π (x, (h, j))|
      = reach S (fun _ => 0) (p.tab x) (π.tab x) h * ∑ j : Fin 3, |φ (x, (h, j)) - flBest l u d p π (x, (h, j))| :=
    (Finset.mul_sum _ _ _).symm
  change _ - 2 * flK l u * ∑ j : Fin 3, reach S (fun _ => 0) (p.tab x) (π.tab x) h *
    |φ (x, (h, j)) - flBest l u d p π (x, (h, j))| ≤ _
  rw [pull, mul_left_comm, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (r0 x h)
  have hA : flA (d x) (π.tab x) h ∈ Set.Icc (0:ℝ) 1 := ⟨l0.le.trans (ok x h).1, (ok x h).2.trans u1.le⟩
  have key := flVal_lip l0 lu u1 hA (flV_mem (p.rows x) h (other (d x) h)) (flV_mem (p.rows x) h (d x h))
    (t := fun j => φ (x, (h, j))) (t' := fun j => flBest l u d p π (x, (h, j))) (fun j => hφ _) fun j => hb _
  have eq : flVal l u (flA (d x) (π.tab x) h) (flV (d x) (p.tab x) h) (flV' (d x) (p.tab x) h)
      (fun j => flBest l u d p π (x, (h, j))) = boundAt l u (d x) (p.tab x) (π.tab x) h := by
    rw [fl_boundAt (π.rows x)]; exact flPick_eq _ _ _ _
  rw [← eq]
  exact key

theorem proposition4 : Proposition4 := by
  intro 𝒳 _ _ S d md l u l0 lu u1
  refine ⟨fun μ _ na p π hg α n k 𝒜 hon => ⟨fun r r0 r1 => fl_power l0 lu u1 md μ na p π hg 𝒜 hon r0.le r1.le, ?_⟩, ?_⟩
  · rintro rfl
    simpa using fl_power l0 lu u1 md μ na p π hg 𝒜 hon le_rfl zero_le_one
  intro α hα
  obtain ⟨φ, mφ, bφ, dφ⟩ := exists_library (𝒳 × (Path S × Fin 3))
  have a0 : 0 < min α 1 := lt_min hα one_pos
  have K0 := flK_pos l0 u1
  let f : ℕ → 𝒳 × Path (Bin S) → ℝ := fun i => flScore l u d (φ i)
  let c : ℕ → ℝ := fun _ => 2 * flK l u
  have mf : ∀ i, Measurable (f i) := fun i => flScore_meas md (mφ i)
  have hc : ∀ i, 0 < c i := fun _ => by positivity
  have hf : ∀ i y, |f i y| ≤ c i := fun i y => flScore_abs l0 lu u1 (bφ i) y
  refine ⟨fun n => best f c (min α 1) n, fun n => best_meas mf c _ n, fun μ _ p π hg => ?_⟩
  have ok := fl_ok hg
  have valid : ∀ i, ∫ y, f i y ∂(law μ p π) ≤ meanBound l u d μ p π := fun i =>
    flScore_valid md l0 lu u1 μ p π ok (mφ i) (bφ i)
  have B0 : 0 ≤ meanBound l u d μ p π := fl_bound_nonneg' μ p π
  have tight : ∀ ε > 0, ∃ i, meanBound l u d μ p π - ε < ∫ y, f i y ∂(law μ p π) := by
    intro ε hε
    have hr : ∀ x (q : Path S × Fin 3), reach S (fun _ => 0) (p.tab x) (π.tab x) q.1 ≤ 1 := fun x q => by
      rw [← reach_sum (p.rows x) (π.rows x)]
      exact Finset.single_le_sum (fun h _ => reach_nonneg S _ _ _ (p.rows x) (π.rows x) h) (Finset.mem_univ q.1)
    have := dens_finite μ (z := fun x (q : Path S × Fin 3) => reach S (fun _ => 0) (p.tab x) (π.tab x) q.1)
      (fun q => (reach_meas S _ q.1).comp (p.meas.prodMk π.meas)) hr
    obtain ⟨i, hi⟩ := dφ (dens μ fun x (q : Path S × Fin 3) => ENNReal.ofReal (reach S (fun _ => 0) (p.tab x) (π.tab x) q.1))
      (flBest l u d p π) (flBest_meas md p π) (fun y => flPick_mem _ _ _ _ _) (ε / (2 * flK l u)) (by positivity)
    refine ⟨i, ?_⟩
    have h1 := flScore_tight md l0 lu u1 μ p π ok (mφ i) (bφ i)
    rw [lt_div_iff₀ (by positivity)] at hi
    change _ < ∫ y, flScore l u d (φ i) y ∂(law μ p π)
    linarith
  refine ⟨fun n => ?_, best_tendsto _ mf hc hf a0 (min_le_right _ _) valid B0 tight⟩
  refine (measure_mono fun w hw => lt_of_le_of_lt (fl_bound_le_loss md l0 u1 μ p π ok) hw).trans
    ((best_honest _ mf hc hf a0 (min_le_right _ _) valid B0 n).trans (ENNReal.ofReal_le_ofReal ?_))
  refine (div_le_self a0.le ?_).trans (min_le_left _ _)
  exact one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

end Full
