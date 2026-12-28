import Full.Lower

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {𝒳 : Type} [MeasurableSpace 𝒳]

def glue : (S : Tree) → (K : Path S → ℕ) → (h : Path S) → Fin (K h + 2) → Fin 2 → Path (Dec S K)
  | .leaf, K, (), a, o => (show Path (.node true (K () + 1) fun _ => .node false 1 fun _ => .leaf) from ⟨a, ⟨o, ()⟩⟩)
  | .node c k f, K, ⟨i, h⟩, a, o =>
    (show Path (.node c k fun i => Dec (f i) fun h => K ⟨i, h⟩) from ⟨i, glue (f i) (fun h => K ⟨i, h⟩) h a o⟩)

def fin : (S : Tree) → (K : Path S → ℕ) → Tab (Dec S K) → (h : Path S) → Fin (K h + 2) → ℝ
  | .leaf, _, π, (), a => (show Tab (.node true _ _) from π).1 a
  | .node c k f, K, π, ⟨i, h⟩, a => fin (f i) (fun h => K ⟨i, h⟩) ((show Tab (.node c k _) from π).2 i) h a

def outp : (S : Tree) → (K : Path S → ℕ) → Tab (Dec S K) → (h : Path S) → Fin (K h + 2) → Fin 2 → ℝ
  | .leaf, _, p, (), a, o => ((show Tab (.node true _ _) from p).2 a).1 o
  | .node c k f, K, p, ⟨i, h⟩, a, o => outp (f i) (fun h => K ⟨i, h⟩) ((show Tab (.node c k _) from p).2 i) h a o

theorem glue_surj : ∀ (S : Tree) (K : Path S → ℕ) (w : Path (Dec S K)), ∃ h a o, w = glue S K h a o
  | .leaf, _, ⟨a, ⟨o, ()⟩⟩ => ⟨(), a, o, rfl⟩
  | .node _ _ f, K, ⟨i, w⟩ => by
    obtain ⟨h, a, o, e⟩ := glue_surj (f i) (fun h => K ⟨i, h⟩) w
    exact ⟨⟨i, h⟩, a, o, by rw [e]; rfl⟩

theorem sum_glue {M : Type*} [AddCommMonoid M] : ∀ (S : Tree) (K : Path S → ℕ) (g : Path (Dec S K) → M),
    ∑ w, g w = ∑ h, ∑ a, ∑ o, g (glue S K h a o)
  | .leaf, K, g => by
    refine (sum_path _ g).trans ?_
    have e : ∀ F : Path .leaf → M, ∑ h, F h = F () := fun F => Fintype.sum_unique (ι := Unit) F
    rw [e]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (sum_path _ _).trans (Finset.sum_congr rfl fun o _ => ?_)
    exact e _
  | .node c k f, K, g => by
    refine (sum_path _ g).trans ?_
    rw [sum_path]
    exact Finset.sum_congr rfl fun i _ => sum_glue (f i) (fun h => K ⟨i, h⟩) fun w => g ⟨i, w⟩

theorem mass_glue : ∀ (S : Tree) (K : Path S → ℕ) (p π : Tab (Dec S K)) (h : Path S) (a : Fin (K h + 2)) (o : Fin 2),
    mass p π (glue S K h a o) = reach S K p π h * (fin S K π h a * outp S K p h a o)
  | .leaf, K, p, π, (), a, o => by
    refine (mass_node _ p π a _).trans ?_
    refine (congrArg (_ * ·) (mass_node (c := false) (k := 1) (fun _ => .leaf) (p.2 a) (π.2 a) o ())).trans ?_
    change (π.1 a) * ((p.2 a).1 o * (1 * 1)) = 1 * ((π.1 a) * ((p.2 a).1 o))
    ring
  | .node c k f, K, p, π, ⟨i, h⟩, a, o => by
    refine (mass_node _ p π i _).trans ?_
    rw [mass_glue (f i) (fun h => K ⟨i, h⟩) _ _ h a o, ← mul_assoc]; rfl

theorem succ_eq : ∀ (S : Tree) (K : Path S → ℕ) (p : Tab (Dec S K)) (h : Path S) (a : Fin (K h + 2)),
    succ S K p h a = outp S K p h a 1
  | .leaf, _, _, (), _ => rfl
  | .node _ _ f, K, p, ⟨i, h⟩, a => succ_eq (f i) (fun h => K ⟨i, h⟩) (p.2 i) h a

theorem fin_simplex : ∀ (S : Tree) (K : Path S → ℕ) (π : Tab (Dec S K)), Rows true _ π → ∀ h, fin S K π h ∈ Simplex _
  | .leaf, _, _, hπ, () => by have h := hπ.1; simp only [reduceIte] at h; exact h
  | .node _ _ f, K, π, hπ, ⟨i, h⟩ => fin_simplex (f i) (fun h => K ⟨i, h⟩) (π.2 i) (hπ.2 i) h

theorem outp_simplex : ∀ (S : Tree) (K : Path S → ℕ) (p : Tab (Dec S K)), Rows false _ p → ∀ h a, outp S K p h a ∈ Simplex _
  | .leaf, _, _, hp, (), a => by have h := (hp.2 a).1; simp only [reduceIte] at h; exact h
  | .node _ _ f, K, p, hp, ⟨i, h⟩, a => outp_simplex (f i) (fun h => K ⟨i, h⟩) (p.2 i) (hp.2 i) h a

theorem reach_nonneg : ∀ (S : Tree) (K : Path S → ℕ) (p π : Tab (Dec S K)), Rows false _ p → Rows true _ π →
    ∀ h, 0 ≤ reach S K p π h
  | .leaf, _, _, _, _, _, () => zero_le_one
  | .node c k f, K, p, π, hp, hπ, ⟨i, h⟩ => by
    refine mul_nonneg ?_ (reach_nonneg (f i) (fun h => K ⟨i, h⟩) _ _ (hp.2 i) (hπ.2 i) h)
    cases c
    · have h1 : p.1 ∈ Simplex _ := by simpa using hp.1
      exact h1.1 i
    · have h1 : π.1 ∈ Simplex _ := by simpa using hπ.1
      exact h1.1 i

section
variable {S : Tree} {K : Path S → ℕ}

theorem outp_sum {p : Tab (Dec S K)} (hp : Rows false _ p) (h : Path S) (a : Fin (K h + 2)) :
    outp S K p h a 0 + outp S K p h a 1 = 1 := by
  rw [← (outp_simplex S K p hp h a).2, Fin.sum_univ_two]

theorem succ_nonneg {p : Tab (Dec S K)} (hp : Rows false _ p) (h : Path S) (a : Fin (K h + 2)) : 0 ≤ succ S K p h a := by
  rw [succ_eq]; exact (outp_simplex S K p hp h a).1 1

theorem succ_le_one {p : Tab (Dec S K)} (hp : Rows false _ p) (h : Path S) (a : Fin (K h + 2)) : succ S K p h a ≤ 1 := by
  rw [succ_eq]; linarith [outp_sum hp h a, (outp_simplex S K p hp h a).1 0]

theorem reach_sum {p π : Tab (Dec S K)} (hp : Rows false _ p) (hπ : Rows true _ π) : ∑ h, reach S K p π h = 1 := by
  rw [← mass_sum _ p π hp hπ, sum_glue]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp_rw [mass_glue]
  have : ∀ a, ∑ o, reach S K p π h * (fin S K π h a * outp S K p h a o) = reach S K p π h * fin S K π h a := fun a => by
    rw [← Finset.mul_sum, ← Finset.mul_sum, (outp_simplex S K p hp h a).2, mul_one]
  simp_rw [this]
  rw [← Finset.mul_sum, (fin_simplex S K π hπ h).2, mul_one]

theorem le_best {p : Tab (Dec S K)} (h : Path S) (a : Fin (K h + 2)) :
    succ S K p h a ≤ Finset.univ.sup' Finset.univ_nonempty (succ S K p h) := Finset.le_sup' _ (Finset.mem_univ a)

theorem regret_nonneg (d : Advice S K) (p : Tab (Dec S K)) (h : Path S) : 0 ≤ regret d p h := sub_nonneg.2 (le_best h _)

theorem regret_le_one (d : Advice S K) {p : Tab (Dec S K)} (hp : Rows false _ p) (h : Path S) : regret d p h ≤ 1 := by
  have : Finset.univ.sup' Finset.univ_nonempty (succ S K p h) ≤ 1 := Finset.sup'_le _ _ fun a _ => succ_le_one hp h a
  unfold regret; linarith [succ_nonneg hp h (d h)]

theorem lossAt_nonneg (d : Advice S K) {p π : Tab (Dec S K)} (hp : Rows false _ p) (hπ : Rows true _ π) : 0 ≤ lossAt d p π :=
  Finset.sum_nonneg fun h _ => mul_nonneg (reach_nonneg S K p π hp hπ h) (regret_nonneg d p h)

theorem lossAt_le_one (d : Advice S K) {p π : Tab (Dec S K)} (hp : Rows false _ p) (hπ : Rows true _ π) : lossAt d p π ≤ 1 := by
  rw [← reach_sum hp hπ]
  exact Finset.sum_le_sum fun h _ => mul_le_of_le_one_right (reach_nonneg S K p π hp hπ h) (regret_le_one d hp h)

end

theorem reach_meas : ∀ (S : Tree) (K : Path S → ℕ) (h : Path S),
    Measurable fun t : Tab (Dec S K) × Tab (Dec S K) => reach S K t.1 t.2 h
  | .leaf, _, () => measurable_const
  | .node c k f, K, ⟨i, h⟩ => by
    have ih := (reach_meas (f i) (fun h => K ⟨i, h⟩) h).comp
      (((meas_child (c := c) (fun i => Dec (f i) fun h => K ⟨i, h⟩) i).comp measurable_fst).prodMk
        ((meas_child (c := c) (fun i => Dec (f i) fun h => K ⟨i, h⟩) i).comp measurable_snd))
    refine Measurable.mul (f := fun t : Tab (Dec (.node c k f) K) × Tab (Dec (.node c k f) K) =>
      if c then (show Tab (.node c k _) from t.2).1 i else (show Tab (.node c k _) from t.1).1 i) ?_ ih
    cases c
    · exact (measurable_pi_apply i).comp ((meas_row (c := false) fun i => Dec (f i) fun h => K ⟨i, h⟩).comp measurable_fst)
    · exact (measurable_pi_apply i).comp ((meas_row (c := true) fun i => Dec (f i) fun h => K ⟨i, h⟩).comp measurable_snd)

theorem fin_meas : ∀ (S : Tree) (K : Path S → ℕ) (h : Path S) (a : Fin (K h + 2)),
    Measurable fun t : Tab (Dec S K) => fin S K t h a
  | .leaf, K, (), a => (measurable_pi_apply a).comp (meas_row (c := true) fun _ : Fin (K () + 1 + 1) => Tree.node false 1 fun _ => .leaf)
  | .node c k f, K, ⟨i, h⟩, a => (fin_meas (f i) (fun h => K ⟨i, h⟩) h a).comp
      (meas_child (c := c) (fun i => Dec (f i) fun h => K ⟨i, h⟩) i)

theorem outp_meas : ∀ (S : Tree) (K : Path S → ℕ) (h : Path S) (a : Fin (K h + 2)) (o : Fin 2),
    Measurable fun t : Tab (Dec S K) => outp S K t h a o
  | .leaf, K, (), a, o => (measurable_pi_apply o).comp ((meas_row (c := false) fun _ : Fin (1+1) => Tree.leaf).comp
      (meas_child (c := true) (fun _ : Fin (K () + 1 + 1) => Tree.node false 1 fun _ => .leaf) a))
  | .node c k f, K, ⟨i, h⟩, a, o => (outp_meas (f i) (fun h => K ⟨i, h⟩) h a o).comp
      (meas_child (c := c) (fun i => Dec (f i) fun h => K ⟨i, h⟩) i)

section
variable {S : Tree} {K : Path S → ℕ}

theorem succ_meas (h : Path S) (a : Fin (K h + 2)) : Measurable fun t : Tab (Dec S K) => succ S K t h a := by
  simp_rw [succ_eq]; exact outp_meas S K h a 1

theorem regret_meas {Y : Type*} [MeasurableSpace Y] {d : Y → Advice S K} (md : ∀ h, Measurable fun y => d y h)
    {p : Y → Tab (Dec S K)} (mp : Measurable p) (h : Path S) : Measurable fun y => regret (d y) (p y) h := by
  have m1 : Measurable fun y => Finset.univ.sup' Finset.univ_nonempty (succ S K (p y) h) := by
    have : Measurable (Finset.univ.sup' Finset.univ_nonempty fun a : Fin (K h + 2) => fun y => succ S K (p y) h a) :=
      Finset.measurable_sup' _ fun a _ => (succ_meas h a).comp mp
    have e : (fun y => Finset.univ.sup' Finset.univ_nonempty (succ S K (p y) h))
        = Finset.univ.sup' Finset.univ_nonempty fun a : Fin (K h + 2) => fun y => succ S K (p y) h a := by
      funext y; rw [Finset.sup'_apply]
    rw [e]; exact this
  have m : Measurable fun q : Tab (Dec S K) × Fin (K h + 2) => succ S K q.1 h q.2 := meas_uncurry fun a => succ_meas h a
  exact m1.sub (m.comp (mp.prodMk (md h)))

theorem lossAt_meas {Y : Type*} [MeasurableSpace Y] {d : Y → Advice S K} (md : ∀ h, Measurable fun y => d y h)
    {p π : Y → Tab (Dec S K)} (mp : Measurable p) (mπ : Measurable π) : Measurable fun y => lossAt (d y) (p y) (π y) :=
  Finset.measurable_fun_sum _ fun h _ => ((reach_meas S K h).comp (mp.prodMk mπ)).mul (regret_meas md mp h)

end

def setOut : (S : Tree) → (K : Path S → ℕ) → Tab (Dec S K) → ((h : Path S) → Fin (K h + 2) → Fin 2 → ℝ) → Tab (Dec S K)
  | .leaf, K, p, r => (show Tab (.node true (K () + 1) fun _ => .node false 1 fun _ => .leaf) from
      ((show Tab (.node true _ _) from p).1, fun a => (r () a, fun _ => ())))
  | .node c k f, K, p, r => (show Tab (.node c k fun i => Dec (f i) fun h => K ⟨i, h⟩) from
      ((show Tab (.node c k _) from p).1, fun i => setOut (f i) (fun h => K ⟨i, h⟩) ((show Tab (.node c k _) from p).2 i) fun h => r ⟨i, h⟩))

def setFin : (S : Tree) → (K : Path S → ℕ) → Tab (Dec S K) → ((h : Path S) → Fin (K h + 2) → ℝ) → Tab (Dec S K)
  | .leaf, K, π, r => (show Tab (.node true (K () + 1) fun _ => .node false 1 fun _ => .leaf) from
      (r (), (show Tab (.node true _ _) from π).2))
  | .node c k f, K, π, r => (show Tab (.node c k fun i => Dec (f i) fun h => K ⟨i, h⟩) from
      ((show Tab (.node c k _) from π).1, fun i => setFin (f i) (fun h => K ⟨i, h⟩) ((show Tab (.node c k _) from π).2 i) fun h => r ⟨i, h⟩))

theorem outp_set : ∀ (S : Tree) (K : Path S → ℕ) (p : Tab (Dec S K)) (r) (h : Path S), outp S K (setOut S K p r) h = r h
  | .leaf, _, _, _, () => rfl
  | .node _ _ f, K, p, r, ⟨i, h⟩ => outp_set (f i) (fun h => K ⟨i, h⟩) (p.2 i) (fun h => r ⟨i, h⟩) h

theorem fin_set : ∀ (S : Tree) (K : Path S → ℕ) (π : Tab (Dec S K)) (r) (h : Path S), fin S K (setFin S K π r) h = r h
  | .leaf, _, _, _, () => rfl
  | .node _ _ f, K, π, r, ⟨i, h⟩ => fin_set (f i) (fun h => K ⟨i, h⟩) (π.2 i) (fun h => r ⟨i, h⟩) h

theorem reach_setOut : ∀ (S : Tree) (K : Path S → ℕ) (p π : Tab (Dec S K)) (r) (h : Path S),
    reach S K (setOut S K p r) π h = reach S K p π h
  | .leaf, _, _, _, _, () => rfl
  | .node c _ f, K, p, π, r, ⟨i, h⟩ => by
    refine congrArg₂ (· * ·) ?_ (reach_setOut (f i) (fun h => K ⟨i, h⟩) (p.2 i) (π.2 i) (fun h => r ⟨i, h⟩) h)
    cases c <;> rfl

theorem reach_setFin : ∀ (S : Tree) (K : Path S → ℕ) (p π : Tab (Dec S K)) (r) (h : Path S),
    reach S K p (setFin S K π r) h = reach S K p π h
  | .leaf, _, _, _, _, () => rfl
  | .node c _ f, K, p, π, r, ⟨i, h⟩ => by
    refine congrArg₂ (· * ·) ?_ (reach_setFin (f i) (fun h => K ⟨i, h⟩) (p.2 i) (π.2 i) (fun h => r ⟨i, h⟩) h)
    cases c <;> rfl

theorem setOut_rows : ∀ (S : Tree) (K : Path S → ℕ) (p : Tab (Dec S K)) (r), Rows false _ p → (∀ h a, r h a ∈ Simplex _) →
    Rows false _ (setOut S K p r)
  | .leaf, _, p, r, hp, hr => ⟨hp.1, fun a => ⟨by change (if false = false then _ else _); rw [ite_eq_left rfl]; exact hr () a, fun _ => trivial⟩⟩
  | .node _ _ f, K, p, r, hp, hr => ⟨hp.1, fun i => setOut_rows (f i) (fun h => K ⟨i, h⟩) (p.2 i) (fun h => r ⟨i, h⟩) (hp.2 i) fun h => hr ⟨i, h⟩⟩

theorem setFin_rows : ∀ (S : Tree) (K : Path S → ℕ) (π : Tab (Dec S K)) (r), Rows true _ π → (∀ h, r h ∈ Simplex _) →
    Rows true _ (setFin S K π r)
  | .leaf, _, p, r, hp, hr => ⟨by change (if true = true then _ else _); rw [ite_eq_left rfl]; exact hr (), hp.2⟩
  | .node _ _ f, K, p, r, hp, hr => ⟨hp.1, fun i => setFin_rows (f i) (fun h => K ⟨i, h⟩) (p.2 i) (fun h => r ⟨i, h⟩) (hp.2 i) fun h => hr ⟨i, h⟩⟩

theorem setOut_meas : ∀ (S : Tree) (K : Path S → ℕ),
    Measurable fun t : Tab (Dec S K) × ((h : Path S) → Fin (K h + 2) → Fin 2 → ℝ) => setOut S K t.1 t.2
  | .leaf, K => by
    refine ((meas_row (c := true) fun _ : Fin (K () + 1 + 1) => Tree.node false 1 fun _ => .leaf).comp measurable_fst).prodMk ?_
    refine Measurable.of_eval fun a => Measurable.prodMk ?_ measurable_const
    exact (measurable_pi_apply a).comp ((measurable_pi_apply (X := fun h : Path .leaf => Fin (K h + 2) → Fin 2 → ℝ) ()).comp measurable_snd)
  | .node c k f, K => by
    refine ((meas_row (c := c) fun i => Dec (f i) fun h => K ⟨i, h⟩).comp measurable_fst).prodMk ?_
    refine Measurable.of_eval fun i => ?_
    refine (setOut_meas (f i) fun h => K ⟨i, h⟩).comp (((meas_child (c := c) (fun i => Dec (f i) fun h => K ⟨i, h⟩) i).comp measurable_fst).prodMk ?_)
    exact Measurable.of_eval fun h => (measurable_pi_apply (X := fun h : Path (.node c k f) => Fin (K h + 2) → Fin 2 → ℝ) ⟨i, h⟩).comp measurable_snd

theorem setFin_meas : ∀ (S : Tree) (K : Path S → ℕ),
    Measurable fun t : Tab (Dec S K) × ((h : Path S) → Fin (K h + 2) → ℝ) => setFin S K t.1 t.2
  | .leaf, K => by
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_fst)
    exact (measurable_pi_apply (X := fun h : Path .leaf => Fin (K h + 2) → ℝ) ()).comp measurable_snd
  | .node c k f, K => by
    refine ((meas_row (c := c) fun i => Dec (f i) fun h => K ⟨i, h⟩).comp measurable_fst).prodMk ?_
    refine Measurable.of_eval fun i => ?_
    refine (setFin_meas (f i) fun h => K ⟨i, h⟩).comp (((meas_child (c := c) (fun i => Dec (f i) fun h => K ⟨i, h⟩) i).comp measurable_fst).prodMk ?_)
    exact Measurable.of_eval fun h => (measurable_pi_apply (X := fun h : Path (.node c k f) => Fin (K h + 2) → ℝ) ⟨i, h⟩).comp measurable_snd

section
variable {S : Tree} {K : Path S → ℕ}

def draw (π : Tab (Dec S K)) (g : Advice S K) : ℝ := ∏ h, fin S K π h (g h)

theorem draw_simplex {π : Tab (Dec S K)} (hπ : Rows true _ π) : draw π ∈ Simplex (Advice S K) := by
  refine ⟨fun g => Finset.prod_nonneg fun h _ => (fin_simplex S K π hπ h).1 _, ?_⟩
  unfold draw
  rw [← Fintype.prod_sum fun h a => fin S K π h a]
  exact Finset.prod_eq_one fun h _ => (fin_simplex S K π hπ h).2

theorem draw_meas (g : Advice S K) : Measurable fun π : Tab (Dec S K) => draw π g :=
  Finset.measurable_fun_prod _ fun h _ => fin_meas S K h (g h)

theorem draw_marginal {π : Tab (Dec S K)} (hπ : Rows true _ π) (h : Path S) (a : Fin (K h + 2)) :
    ∑ g, draw π g * (if g h = a then 1 else 0) = fin S K π h a := by
  let a' : Advice S K := Function.update (fun _ => 0) h a
  have ha : a' h = a := Function.update_self _ _ _
  let G : (i : Path S) → Fin (K i + 2) → ℝ := fun i j => if i = h then (if j = a' i then 1 else 0) else 1
  have e : ∀ g : Advice S K, draw π g * (if g h = a then 1 else 0) = ∏ i, fin S K π i (g i) * G i (g i) := by
    intro g
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single h (fun i _ hi => by simp only [G, hi, ite_false]) (fun hn => absurd (Finset.mem_univ h) hn)]
    simp only [G, ite_true, ha]
  simp_rw [e]
  rw [← Fintype.prod_sum fun i j => fin S K π i j * G i j, Finset.prod_eq_single h]
  · simp only [G, ite_true, ha, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
  · intro i _ hi
    simp only [G, hi, ite_false, mul_one]; exact (fin_simplex S K π hπ i).2
  · exact fun hn => absurd (Finset.mem_univ h) hn

def drawFin (g : Advice S K) (h : Path S) (a : Fin (K h + 2)) : ℝ := if g h = a then 1 else 0

def drawOut (d g : Advice S K) (p : Tab (Dec S K)) (h : Path S) (a : Fin (K h + 2)) (o : Fin 2) : ℝ :=
  if g h = a then outp S K p h a o else if a = d h then (if o = 1 then 1 else 0) else (if o = 1 then 0 else 1)

theorem drawFin_simplex (g : Advice S K) (h : Path S) : drawFin g h ∈ Simplex _ :=
  ⟨fun a => by unfold drawFin; split_ifs <;> norm_num, by unfold drawFin; simp⟩

theorem drawOut_simplex (d g : Advice S K) {p : Tab (Dec S K)} (hp : Rows false _ p) (h : Path S) (a : Fin (K h + 2)) :
    drawOut d g p h a ∈ Simplex _ := by
  by_cases h1 : g h = a
  · have : drawOut d g p h a = outp S K p h a := by funext o; simp only [drawOut, h1, ite_true]
    rw [this]; exact outp_simplex S K p hp h a
  · refine ⟨fun o => ?_, ?_⟩
    · unfold drawOut; simp only [h1, ite_false]; split_ifs <;> norm_num
    · unfold drawOut; simp only [h1, ite_false]; rw [Fin.sum_univ_two]; split_ifs <;> simp_all

theorem draw_avg {π : Tab (Dec S K)} (hπ : Rows true _ π) (d : Advice S K) (p : Tab (Dec S K)) (w : Path (Dec S K)) :
    ∑ g, draw π g * mass (setOut S K p (drawOut d g p)) (setFin S K π (drawFin g)) w = mass p π w := by
  obtain ⟨h, a, o, rfl⟩ := glue_surj S K w
  have e : ∀ g, draw π g * mass (setOut S K p (drawOut d g p)) (setFin S K π (drawFin g)) (glue S K h a o)
      = (draw π g * (if g h = a then 1 else 0)) * (reach S K p π h * outp S K p h a o) := by
    intro g
    rw [mass_glue, reach_setOut, reach_setFin, fin_set, outp_set]
    unfold drawFin drawOut
    by_cases h1 : g h = a
    · simp only [h1, ite_true]; ring
    · simp only [h1, ite_false]; ring
  simp_rw [e]
  rw [← Finset.sum_mul, draw_marginal hπ, mass_glue]; ring

theorem draw_regret (d g : Advice S K) {p : Tab (Dec S K)} (hp : Rows false _ p) (h : Path S) :
    regret d (setOut S K p (drawOut d g p)) h = 0 := by
  refine le_antisymm ?_ (regret_nonneg _ _ _)
  unfold regret
  rw [sub_nonpos]
  refine Finset.sup'_le _ _ fun a _ => ?_
  rw [succ_eq, succ_eq, outp_set]
  by_cases h1 : g h = d h
  · by_cases h2 : a = d h
    · rw [h2]
    · have e1 : drawOut d g p h a 1 = 0 := by
        unfold drawOut
        have : ¬ g h = a := fun e => h2 (e.symm.trans h1)
        simp only [this, h2, ite_false, ite_true]
      rw [e1]; exact (drawOut_simplex d g hp h (d h)).1 1
  · have e1 : drawOut d g p h (d h) 1 = 1 := by
      unfold drawOut; simp only [h1, ite_false, ite_true]
    rw [e1]
    have h2 := drawOut_simplex d g hp h a
    have h3 := h2.2
    rw [Fin.sum_univ_two] at h3
    linarith [h2.1 0]

theorem draw_loss (d g : Advice S K) {p : Tab (Dec S K)} (hp : Rows false _ p) (π : Tab (Dec S K)) :
    lossAt d (setOut S K p (drawOut d g p)) π = 0 :=
  Finset.sum_eq_zero fun h _ => by rw [draw_regret d g hp h, mul_zero]

end

end Full
