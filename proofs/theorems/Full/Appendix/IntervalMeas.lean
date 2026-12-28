import Full.Appendix.IntervalTree

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem flW_meas (l u : ℝ) : Measurable (flW l u) := by unfold flW; fun_prop

theorem flX_meas (u : ℝ) : Measurable fun y : ℝ × ℝ => flX u y.1 y.2 := by
  unfold flX; exact measurable_fst.min (measurable_snd.div_const _)

theorem flY_meas (l u : ℝ) : Measurable fun y : ℝ × ℝ => flY l u y.1 y.2 := by
  unfold flY; exact (measurable_snd.sub ((flX_meas u).const_mul u)).div_const _

theorem flS_meas (l u : ℝ) (j : Fin 2) : Measurable fun y : ℝ × ℝ => flS l u y.1 y.2 j := by
  have m0 : Measurable fun y : ℝ × ℝ => flW l u y.1 := (flW_meas l u).comp measurable_fst
  have m1 : Measurable fun y : ℝ × ℝ => (flW l u y.1, y.1 * y.2) := m0.prodMk (measurable_fst.mul measurable_snd)
  unfold flS
  split_ifs
  · exact ((flX_meas u).comp m1).div m0
  · exact ((flY_meas l u).comp m1).div (measurable_const.sub m0)

theorem flF_meas (l u : ℝ) (j : Fin 2) : Measurable fun y : ℝ × ℝ => flF l u y.1 y.2 j := by
  have m0 : Measurable fun y : ℝ × ℝ => flW l u y.1 := (flW_meas l u).comp measurable_fst
  have m1 : Measurable fun y : ℝ × ℝ => (1 - flW l u y.1, (1 - y.1) * (1 - y.2)) :=
    (measurable_const.sub m0).prodMk ((measurable_const.sub measurable_fst).mul (measurable_const.sub measurable_snd))
  unfold flF
  split_ifs
  · exact ((flY_meas (1-u) (1-l)).comp m1).div m0
  · exact ((flX_meas (1-l)).comp m1).div (measurable_const.sub m0)

theorem flRow_meas (s a : Fin 2) : Measurable fun t => flRow s t a := by
  unfold flRow; split_ifs
  · exact measurable_id
  · exact measurable_const.sub measurable_id

section
variable {S : Tree} {Y : Type*} [MeasurableSpace Y] {l u : ℝ} {d : Y → Advice S fun _ => 0} {p π : Y → Tab (Bin S)}

theorem other_meas (md : ∀ h, Measurable fun y => d y h) (h : Path S) : Measurable fun y => other (d y) h :=
  (measurable_of_countable fun c : Fin 2 => 1 - c).comp (md h)

theorem flA_meas (md : ∀ h, Measurable fun y => d y h) (mπ : Measurable π) (h : Path S) :
    Measurable fun y => flA (d y) (π y) h := by
  have m : Measurable fun q : Tab (Bin S) × Fin 2 => fin S (fun _ => 0) q.1 h q.2 :=
    meas_uncurry fun a => fin_meas S (fun _ => 0) h a
  exact m.comp (mπ.prodMk (other_meas md h))

theorem flV_meas (md : ∀ h, Measurable fun y => d y h) (mp : Measurable p) (h : Path S) :
    Measurable fun y => flV (d y) (p y) h := by
  have m : Measurable fun q : Tab (Bin S) × Fin 2 => succ S (fun _ => 0) q.1 h q.2 := meas_uncurry fun a => succ_meas h a
  exact m.comp (mp.prodMk (other_meas md h))

theorem flV'_meas (md : ∀ h, Measurable fun y => d y h) (mp : Measurable p) (h : Path S) :
    Measurable fun y => flV' (d y) (p y) h := by
  have m : Measurable fun q : Tab (Bin S) × Fin 2 => succ S (fun _ => 0) q.1 h q.2 := meas_uncurry fun a => succ_meas h a
  exact m.comp (mp.prodMk (md h))

theorem flDraw_meas (md : ∀ h, Measurable fun y => d y h) (mπ : Measurable π) (g : Path S → Fin 2) :
    Measurable fun y => flDraw l u (d y) (π y) g := by
  have m : Measurable fun y => flWt l u (d y) (π y) := Measurable.of_eval fun h => Measurable.of_eval fun a =>
    (flRow_meas 1 a).comp ((flW_meas l u).comp (flA_meas md mπ h))
  exact (draw_meas (S := S) (K := fun _ => 0) g).comp ((setFin_meas S fun _ => 0).comp (mπ.prodMk m))

theorem flπ_meas (md : ∀ h, Measurable fun y => d y h) (mπ : Measurable π) {g : Y → Path S → Fin 2} (mg : Measurable g) :
    Measurable fun y => flπ l u (d y) (π y) (g y) := by
  refine (setFin_meas S fun _ => 0).comp (mπ.prodMk ?_)
  refine Measurable.of_eval fun h => Measurable.of_eval fun a => ?_
  have me : MeasurableSet {y | a = other (d y) h} := measurableSet_eq_fun measurable_const (other_meas md h)
  have mq : Measurable fun y => flQ l u (g y h) := (measurable_of_countable (flQ l u)).comp ((measurable_pi_apply h).comp mg)
  exact Measurable.ite me mq (measurable_const.sub mq)

theorem flp_meas (md : ∀ h, Measurable fun y => d y h) (mp : Measurable p) (mπ : Measurable π) {g : Y → Path S → Fin 2}
    (mg : Measurable g) : Measurable fun y => flp l u (d y) (p y) (π y) (g y) := by
  refine (setOut_meas S fun _ => 0).comp (mp.prodMk ?_)
  refine Measurable.of_eval fun h => Measurable.of_eval fun a => Measurable.of_eval fun o => ?_
  have me : MeasurableSet {y | a = other (d y) h} := measurableSet_eq_fun measurable_const (other_meas md h)
  have mj : Measurable fun y => g y h := (measurable_pi_apply h).comp mg
  have m1 : Measurable fun y => flS l u (flA (d y) (π y) h) (flV (d y) (p y) h) (g y h) := by
    have m : Measurable fun q : (ℝ × ℝ) × Fin 2 => flS l u q.1.1 q.1.2 q.2 := meas_uncurry fun j => flS_meas l u j
    exact m.comp (((flA_meas md mπ h).prodMk (flV_meas md mp h)).prodMk mj)
  have m2 : Measurable fun y => flF l u (flA (d y) (π y) h) (flV' (d y) (p y) h) (g y h) := by
    have m : Measurable fun q : (ℝ × ℝ) × Fin 2 => flF l u q.1.1 q.1.2 q.2 := meas_uncurry fun j => flF_meas l u j
    exact m.comp (((flA_meas md mπ h).prodMk (flV'_meas md mp h)).prodMk mj)
  exact (flRow_meas 1 o).comp (Measurable.ite me m1 (measurable_const.sub m2))

theorem flB_meas (md : ∀ h, Measurable fun y => d y h) (mp : Measurable p) (mπ : Measurable π) (h : Path S) :
    Measurable fun y => flB l u (flA (d y) (π y) h) (flV (d y) (p y) h) (flV' (d y) (p y) h) := by
  have a := flA_meas md mπ h
  have v := flV_meas md mp h
  have v' := flV'_meas md mp h
  have c : ∀ r : ℝ, Measurable fun _ : Y => r := fun r => measurable_const
  unfold flB
  exact ((((a.mul v).div_const u).max ((c 1).sub ((a.mul ((c 1).sub v)).div_const l))).sub
    (((((c 1).sub a).mul v').div_const (1-u)).min ((c 1).sub ((((c 1).sub a).mul ((c 1).sub v')).div_const (1-l))))).max (c 0)

end

end Full
