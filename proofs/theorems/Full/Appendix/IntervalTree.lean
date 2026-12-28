import Full.Appendix.IntervalPoint

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem fl_lastAct : ∀ (S : Tree) (K : Path S → ℕ) (π : Tab (Dec S K)) (h : Path S) (a : Fin (K h + 2)),
    lastAct S K π h a = fin S K π h a
  | .leaf, _, _, (), _ => rfl
  | .node _ _ f, K, π, ⟨i, h⟩, a => fl_lastAct (f i) (fun h => K ⟨i, h⟩) (π.2 i) h a

def flRow (s : Fin 2) (t : ℝ) (a : Fin 2) : ℝ := if a = s then t else 1 - t

theorem flRow_simplex (s : Fin 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : flRow s t ∈ Simplex (Fin 2) := by
  refine ⟨fun a => ?_, ?_⟩
  · unfold flRow; split_ifs; exacts [ht.1, by linarith [ht.2]]
  · rw [Fin.sum_univ_two]
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> simp [flRow]

theorem fl_row_eq {r : Fin 2 → ℝ} (hr : r ∈ Simplex (Fin 2)) (s : Fin 2) : r = flRow s (r s) := by
  have h := hr.2
  rw [Fin.sum_univ_two] at h
  have : s = 0 ∨ s = 1 := by omega
  funext a
  have ha : a = 0 ∨ a = 1 := by omega
  rcases this with rfl | rfl <;> rcases ha with rfl | rfl <;> simp [flRow] <;> linarith

theorem fl_other_ne (c : Fin 2) : c ≠ 1 - c := by revert c; decide
theorem fl_other_or (c a : Fin 2) : a = 1 - c ∨ a = c := by revert c a; decide

section
variable {S : Tree}

abbrev flAdv (S : Tree) := Path S → Fin 2

variable (l u : ℝ) (d : Advice S fun _ => 0) (p π : Tab (Bin S))

def flA (h : Path S) : ℝ := fin S (fun _ => 0) π h (other d h)

def flV (h : Path S) : ℝ := succ S (fun _ => 0) p h (other d h)

def flV' (h : Path S) : ℝ := succ S (fun _ => 0) p h (d h)

def flAct (g : Path S → Fin 2) (h : Path S) : Fin 2 → ℝ := flRow (other d h) (flQ l u (g h))

def flOut (g : Path S → Fin 2) (h : Path S) (a : Fin 2) : Fin 2 → ℝ :=
  flRow 1 (if a = other d h then flS l u (flA d π h) (flV d p h) (g h) else 1 - flF l u (flA d π h) (flV' d p h) (g h))

def flWt (h : Path S) : Fin 2 → ℝ := flRow 1 (flW l u (flA d π h))

def flDraw (g : Path S → Fin 2) : ℝ := draw (S := S) (K := fun _ => 0) (setFin S (fun _ => 0) π (flWt l u d π)) g

variable {l u d p π}

theorem flWt_eq (h : Path S) (j : Fin 2) : flWt l u d π h j = flP l u (flA d π h) j := rfl

theorem fl_rec {π : Tab (Bin S)} (hπ : Rows true _ π) (h : Path S) : fin S (fun _ => 0) π h (d h) = 1 - flA d π h := by
  have := congrFun (fl_row_eq (fin_simplex S _ π hπ h) (other d h)) (d h)
  rw [this]
  exact ite_eq_right (fl_other_ne (d h))

theorem flV_mem {p : Tab (Bin S)} (hp : Rows false _ p) (h : Path S) (a : Fin 2) :
    succ S (fun _ => 0) p h a ∈ Set.Icc (0:ℝ) 1 := ⟨succ_nonneg hp h a, succ_le_one hp h a⟩

theorem fl_boundAt {π : Tab (Bin S)} (hπ : Rows true _ π) (h : Path S) :
    boundAt l u d p π h = flB l u (flA d π h) (flV d p h) (flV' d p h) := by
  unfold boundAt
  simp only [fl_lastAct]
  rw [show fin S (fun _ => 0) π h (d h) = 1 - flA d π h from fl_rec hπ h]
  rfl

theorem fl_regret (p : Tab (Bin S)) (h : Path S) : regret d p h = max (flV d p h - flV' d p h) 0 := by
  unfold regret
  have e : Finset.univ.sup' Finset.univ_nonempty (succ S (fun _ => 0) p h) = max (flV d p h) (flV' d p h) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun a _ => ?_
      rcases fl_other_or (d h) a with e | e
      · rw [e]; exact le_max_left _ _
      · rw [e]; exact le_max_right _ _
    · exact max_le (le_best h _) (le_best h _)
  rw [e]
  change max (flV d p h) (flV' d p h) - flV' d p h = _
  rw [← max_sub_sub_right, sub_self]

variable (l u d) in

def flOk (π : Tab (Bin S)) : Prop := ∀ h, flA d π h ∈ Set.Icc l u

theorem fl_grp (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (hp : Rows false _ p) (ok : flOk l u d π) (h : Path S) :
    (∀ j, flS l u (flA d π h) (flV d p h) j ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ j, flF l u (flA d π h) (flV' d p h) j ∈ Set.Icc (0:ℝ) 1) ∧
      ∑ j, flP l u (flA d π h) j * (flQ l u j * flS l u (flA d π h) (flV d p h) j) = flA d π h * flV d p h ∧
      ∑ j, flP l u (flA d π h) j * ((1 - flQ l u j) * flF l u (flA d π h) (flV' d p h) j)
        = (1 - flA d π h) * (1 - flV' d p h) ∧
      ∑ j, flP l u (flA d π h) j * max (flS l u (flA d π h) (flV d p h) j - (1 - flF l u (flA d π h) (flV' d p h) j)) 0
        = flB l u (flA d π h) (flV d p h) (flV' d p h) :=
  fl_group l0 lu u1 (ok h) (flV_mem hp h (other d h)) (flV_mem hp h (d h))

theorem flWt_simplex (ok : flOk l u d π) (h : Path S) : flWt l u d π h ∈ Simplex (Fin 2) := by
  obtain ⟨h1, h2, _⟩ := flW_spec (ok h)
  exact flRow_simplex 1 ⟨h1, h2⟩

theorem flDraw_simplex (hπ : Rows true _ π) (ok : flOk l u d π) : flDraw l u d π ∈ Simplex (Path S → Fin 2) :=
  draw_simplex (setFin_rows S _ _ _ hπ fun h => flWt_simplex ok h)

theorem flDraw_sum (hπ : Rows true _ π) (ok : flOk l u d π) (h : Path S) (φ : Fin 2 → ℝ) :
    ∑ g, flDraw l u d π g * φ (g h) = ∑ j, flP l u (flA d π h) j * φ j := by
  have hr := setFin_rows S (fun _ => 0) π (flWt l u d π) hπ fun h => flWt_simplex ok h
  have e : ∀ g : Path S → Fin 2, flDraw l u d π g * φ (g h)
      = ∑ j, (flDraw l u d π g * (if g h = j then 1 else 0)) * φ j := fun g => by
    simp
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  refine (draw_marginal hr h j).trans ?_
  rw [fin_set]; exact flWt_eq h j

theorem flQ_mem {l u : ℝ} (lu : l ≤ u) (j : Fin 2) : flQ l u j ∈ Set.Icc l u := by
  unfold flQ; split_ifs; exacts [⟨lu, le_rfl⟩, ⟨le_rfl, lu⟩]

theorem flAct_simplex (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (g : Path S → Fin 2) (h : Path S) :
    flAct l u d g h ∈ Simplex (Fin 2) :=
  flRow_simplex _ ⟨l0.le.trans (flQ_mem lu _).1, (flQ_mem lu _).2.trans u1.le⟩

theorem flOut_simplex (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (hp : Rows false _ p) (ok : flOk l u d π)
    (g : Path S → Fin 2) (h : Path S) (a : Fin 2) : flOut l u d p π g h a ∈ Simplex (Fin 2) := by
  obtain ⟨h1, h2, _⟩ := fl_grp l0 lu u1 hp ok h
  refine flRow_simplex _ ?_
  split_ifs
  · exact h1 _
  · exact ⟨by linarith [(h2 (g h)).2], by linarith [(h2 (g h)).1]⟩

def flp (l u : ℝ) (d : Advice S fun _ => 0) (p π : Tab (Bin S)) (g : Path S → Fin 2) : Tab (Bin S) :=
  setOut S (fun _ => 0) p (flOut l u d p π g)
def flπ (l u : ℝ) (d : Advice S fun _ => 0) (π : Tab (Bin S)) (g : Path S → Fin 2) : Tab (Bin S) :=
  setFin S (fun _ => 0) π (flAct l u d g)

theorem flπ_ok (lu : l ≤ u) (g : Path S → Fin 2) : flOk l u d (flπ l u d π g) := fun h => by
  unfold flA flπ
  rw [fin_set]
  have : flAct l u d g h (other d h) = flQ l u (g h) := ite_eq_left rfl
  exact this ▸ flQ_mem lu _

theorem fl_avg (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (hp : Rows false _ p) (hπ : Rows true _ π)
    (ok : flOk l u d π) (w : Path (Bin S)) :
    ∑ g, flDraw l u d π g * mass (flp l u d p π g) (flπ l u d π g) w = mass p π w := by
  obtain ⟨h, a, o, rfl⟩ := glue_surj S _ w
  obtain ⟨-, -, h3, h4, -⟩ := fl_grp l0 lu u1 hp ok h
  obtain ⟨-, -, h5⟩ := flW_spec (ok h)
  have h6 : ∑ j, flP l u (flA d π h) j * flQ l u j = flA d π h := by
    rw [Fin.sum_univ_two]; change (1 - flW l u (flA d π h)) * l + flW l u (flA d π h) * u = _; linarith
  have h7 : ∑ j, flP l u (flA d π h) j = 1 := by
    rw [Fin.sum_univ_two]; change (1 - flW l u (flA d π h)) + flW l u (flA d π h) = _; ring
  let φ : Fin 2 → ℝ := fun j => reach S (fun _ => 0) p π h * (flRow (other d h) (flQ l u j) a *
    flRow 1 (if a = other d h then flS l u (flA d π h) (flV d p h) j else 1 - flF l u (flA d π h) (flV' d p h) j) o)
  have e : ∀ g, flDraw l u d π g * mass (flp l u d p π g) (flπ l u d π g) (glue S (fun _ => 0) h a o)
      = flDraw l u d π g * φ (g h) := by
    intro g
    unfold flp flπ
    rw [mass_glue, reach_setOut, reach_setFin, fin_set, outp_set]; rfl
  simp_rw [e]
  rw [flDraw_sum hπ ok h φ, mass_glue]
  have hO : outp S (fun _ => 0) p h a o = flRow 1 (succ S (fun _ => 0) p h a) o := by
    rw [succ_eq]; exact congrFun (fl_row_eq (outp_simplex S _ p hp h a) 1) o
  have hF : fin S (fun _ => 0) π h a = flRow (other d h) (flA d π h) a :=
    congrFun (fl_row_eq (fin_simplex S _ π hπ h) (other d h)) a
  rw [hO, hF]
  have pull : ∑ j, flP l u (flA d π h) j * φ j = reach S (fun _ => 0) p π h * ∑ j, flP l u (flA d π h) j *
      (flRow (other d h) (flQ l u j) a * flRow 1 (if a = other d h then flS l u (flA d π h) (flV d p h) j
        else 1 - flF l u (flA d π h) (flV' d p h) j) o) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [pull]
  congr 1
  have ho : o = 0 ∨ o = 1 := by omega
  rw [Fin.sum_univ_two] at h3 h4 h6 h7 ⊢
  rcases fl_other_or (d h) a with ea | ea
  · have ea' : a = other d h := ea
    have r1 : ∀ t, flRow (other d h) t a = t := fun t => ite_eq_left ea'
    have hV : succ S (fun _ => 0) p h a = flV d p h := by rw [ea']; rfl
    rw [hV]
    simp only [r1]
    simp only [ea', ite_true]
    rcases ho with rfl | rfl
    · have r2 : ∀ t, flRow 1 t 0 = 1 - t := fun t => ite_eq_right (by decide)
      simp only [r2]
      linear_combination h6 - h3
    · have r2 : ∀ t, flRow 1 t 1 = t := fun t => ite_eq_left rfl
      simp only [r2]
      linear_combination h3
  · have ne : ¬ a = other d h := by rw [ea]; exact fl_other_ne (d h)
    have r1 : ∀ t, flRow (other d h) t a = 1 - t := fun t => ite_eq_right ne
    have hV : succ S (fun _ => 0) p h a = flV' d p h := by rw [ea]; rfl
    rw [hV]
    simp only [r1, ne, ite_false]
    rcases ho with rfl | rfl
    · have r2 : ∀ t, flRow 1 t 0 = 1 - t := fun t => ite_eq_right (by decide)
      simp only [r2]
      linear_combination h4
    · have r2 : ∀ t, flRow 1 t 1 = t := fun t => ite_eq_left rfl
      simp only [r2]
      linear_combination h7 - h6 - h4

theorem fl_loss (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) (hp : Rows false _ p) (hπ : Rows true _ π)
    (ok : flOk l u d π) :
    ∑ g, flDraw l u d π g * lossAt d (flp l u d p π g) (flπ l u d π g)
      = ∑ h, reach S (fun _ => 0) p π h * boundAt l u d p π h := by
  unfold lossAt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  obtain ⟨-, -, -, -, h5⟩ := fl_grp l0 lu u1 hp ok h
  let φ : Fin 2 → ℝ := fun j => max (flS l u (flA d π h) (flV d p h) j - (1 - flF l u (flA d π h) (flV' d p h) j)) 0
  have e : ∀ g, flDraw l u d π g * (reach S (fun _ => 0) (flp l u d p π g) (flπ l u d π g) h * regret d (flp l u d p π g) h)
      = reach S (fun _ => 0) p π h * (flDraw l u d π g * φ (g h)) := by
    intro g
    have e1 : flV d (flp l u d p π g) h = flS l u (flA d π h) (flV d p h) (g h) := by
      unfold flp
      rw [flV, succ_eq, outp_set]; unfold flOut
      rw [ite_eq_left rfl]; rfl
    have e2 : flV' d (flp l u d p π g) h = 1 - flF l u (flA d π h) (flV' d p h) (g h) := by
      unfold flp
      rw [flV', succ_eq, outp_set]; unfold flOut
      rw [ite_eq_right (show ¬ d h = other d h from fl_other_ne (d h))]; rfl
    rw [fl_regret, e1, e2]
    unfold flp flπ
    rw [reach_setOut, reach_setFin]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, flDraw_sum hπ ok h φ, fl_boundAt hπ]
  exact congrArg _ h5

end

end Full
