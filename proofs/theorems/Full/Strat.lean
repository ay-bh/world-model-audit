import Full.Basic

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def Strat : Tree → Type
  | .leaf => Unit
  | .node true k f => Fin (k+1) × ((i : Fin (k+1)) → Strat (f i))
  | .node false k f => (i : Fin (k+1)) → Strat (f i)

instance instFintypeStrat : (T : Tree) → Fintype (Strat T)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node true k f =>
    letI := fun i => instFintypeStrat (f i)
    inferInstanceAs (Fintype (Fin (k+1) × ((i : Fin (k+1)) → Strat (f i))))
  | .node false k f =>
    letI := fun i => instFintypeStrat (f i)
    inferInstanceAs (Fintype ((i : Fin (k+1)) → Strat (f i)))

instance instDecEqStrat : (T : Tree) → DecidableEq (Strat T)
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .node true k f =>
    letI := fun i => instDecEqStrat (f i)
    inferInstanceAs (DecidableEq (Fin (k+1) × ((i : Fin (k+1)) → Strat (f i))))
  | .node false k f =>
    letI := fun i => instDecEqStrat (f i)
    inferInstanceAs (DecidableEq ((i : Fin (k+1)) → Strat (f i)))

instance instNonemptyStrat : (T : Tree) → Nonempty (Strat T)
  | .leaf => ⟨()⟩
  | .node true _ f => ⟨(0, fun i => (instNonemptyStrat (f i)).some)⟩
  | .node false _ f => ⟨fun i => (instNonemptyStrat (f i)).some⟩

instance (T : Tree) : MeasurableSpace (Strat T) := ⊤
instance (T : Tree) : DiscreteMeasurableSpace (Strat T) := ⟨fun _ => trivial⟩

def pure : (T : Tree) → Strat T → Tab T
  | .leaf, _ => ()
  | .node true _ f, s => (Pi.single s.1 1, fun i => pure (f i) (s.2 i))
  | .node false _ f, s => (0, fun i => pure (f i) (s i))

def wt : (T : Tree) → Tab T → Strat T → ℝ
  | .leaf, _, _ => 1
  | .node true _ f, t, s => t.1 s.1 * ∏ i, wt (f i) (t.2 i) (s.2 i)
  | .node false _ f, t, s => ∏ i, wt (f i) (t.2 i) (s i)

theorem single_simplex {J : Type*} [Fintype J] [DecidableEq J] (a : J) :
    (Pi.single a 1 : J → ℝ) ∈ Simplex J := by
  refine ⟨fun i => ?_, by simp⟩
  by_cases h : i = a
  · subst h; simp
  · simp [h]

theorem pure_rows : ∀ (T : Tree) (s : Strat T), Rows true T (pure T s)
  | .leaf, _ => trivial
  | .node true k f, s => ⟨by simpa [pure] using single_simplex s.1, fun i => pure_rows (f i) (s.2 i)⟩
  | .node false k f, s => ⟨by simp [pure], fun i => pure_rows (f i) (s i)⟩

theorem wt_nonneg : ∀ (T : Tree) (t : Tab T), Rows true T t → ∀ s, 0 ≤ wt T t s
  | .leaf, _, _, _ => zero_le_one
  | .node true k f, t, h, s => by
    have h1 : t.1 ∈ Simplex _ := by simpa using h.1
    exact mul_nonneg (h1.1 _) (Finset.prod_nonneg fun i _ => wt_nonneg (f i) _ (h.2 i) _)
  | .node false k f, t, h, s => Finset.prod_nonneg fun i _ => wt_nonneg (f i) _ (h.2 i) _

theorem sum_pi_prod {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*} [∀ i, Fintype (S i)]
    (g : (i : I) → S i → ℝ) : ∑ s : (i : I) → S i, ∏ i, g i (s i) = ∏ i, ∑ u, g i u := by
  rw [Finset.prod_univ_sum]; simp

theorem sum_pi_marginal {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
    [∀ i, Fintype (S i)] (g : (i : I) → S i → ℝ) (h1 : ∀ i, ∑ u, g i u = 1) (j : I)
    (h : S j → ℝ) :
    ∑ s : (i : I) → S i, (∏ i, g i (s i)) * h (s j) = ∑ u, g j u * h u := by
  have e : ∀ s : (i : I) → S i, (∏ i, g i (s i)) * h (s j)
      = ∏ i, Function.update g j (fun u => g j u * h u) i (s i) := by
    intro s
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ
        (fun i => Function.update g j (fun u => g j u * h u) i (s i)) (Finset.mem_univ j)]
    have : ∏ i ∈ Finset.univ.erase j, Function.update g j (fun u => g j u * h u) i (s i)
        = ∏ i ∈ Finset.univ.erase j, g i (s i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [this, Function.update_self]; ring
  simp_rw [e]
  rw [sum_pi_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  rw [Finset.prod_eq_one, mul_one]
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]; exact h1 i

theorem wt_sum : ∀ (T : Tree) (t : Tab T), Rows true T t → ∑ s, wt T t s = 1
  | .leaf, _, _ => by change ∑ _ : Unit, (1:ℝ) = 1; simp
  | .node true k f, t, h => by
    have h1 : t.1 ∈ Simplex _ := by simpa using h.1
    change ∑ s : Fin (k+1) × ((i : Fin (k+1)) → Strat (f i)),
      t.1 s.1 * ∏ i, wt (f i) (t.2 i) (s.2 i) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_pi_prod, fun i => wt_sum (f i) _ (h.2 i)]
    simpa using h1.2
  | .node false k f, t, h => by
    change ∑ s : (i : Fin (k+1)) → Strat (f i), ∏ i, wt (f i) (t.2 i) (s i) = 1
    rw [sum_pi_prod]; simp [fun i => wt_sum (f i) _ (h.2 i)]

theorem wt_fac : ∀ (T : Tree) (t : Tab T), Rows true T t → ∀ w,
    ∑ s, wt T t s * fac true T (pure T s) w = fac true T t w
  | .leaf, _, _, _ => by change ∑ _ : Unit, (1:ℝ) * 1 = 1; simp
  | .node true k f, t, h, ⟨i, w⟩ => by
    change ∑ s : Fin (k+1) × ((i : Fin (k+1)) → Strat (f i)),
      (t.1 s.1 * ∏ i, wt (f i) (t.2 i) (s.2 i)) *
        ((Pi.single s.1 1 : Fin (k+1) → ℝ) i * fac true (f i) (pure (f i) (s.2 i)) w)
      = t.1 i * fac true (f i) (t.2 i) w
    rw [Fintype.sum_prod_type]
    have : ∀ a : Fin (k+1), ∑ s : (i : Fin (k+1)) → Strat (f i),
        (t.1 a * ∏ i, wt (f i) (t.2 i) (s i)) *
          ((Pi.single a 1 : Fin (k+1) → ℝ) i * fac true (f i) (pure (f i) (s i)) w)
        = t.1 a * (Pi.single a 1 : Fin (k+1) → ℝ) i * fac true (f i) (t.2 i) w := by
      intro a
      rw [← wt_fac (f i) _ (h.2 i) w, ← sum_pi_marginal (fun i => wt (f i) (t.2 i))
        (fun i => wt_sum (f i) _ (h.2 i)) i (fun s => fac true (f i) (pure (f i) s) w),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp_rw [this, ← Finset.sum_mul]
    congr 1
    simp [Pi.single_apply]
  | .node false k f, t, h, ⟨i, w⟩ => by
    change ∑ s : (i : Fin (k+1)) → Strat (f i), (∏ i, wt (f i) (t.2 i) (s i)) *
        (1 * fac true (f i) (pure (f i) (s i)) w) = 1 * fac true (f i) (t.2 i) w
    simp_rw [one_mul]
    rw [← wt_fac (f i) _ (h.2 i) w]
    exact sum_pi_marginal (fun i => wt (f i) (t.2 i)) (fun i => wt_sum (f i) _ (h.2 i)) i
      (fun s => fac true (f i) (pure (f i) s) w)

theorem wt_meas : ∀ (T : Tree) (s : Strat T), Measurable fun t : Tab T => wt T t s
  | .leaf, _ => measurable_const
  | .node true k f, s => by
    have : Measurable fun t : Tab (.node true k f) => ∏ i, wt (f i) (t.2 i) (s.2 i) :=
      Finset.measurable_fun_prod _ fun i _ => (wt_meas (f i) (s.2 i)).comp (meas_child f i)
    exact ((measurable_pi_apply s.1).comp (meas_row f)).mul this
  | .node false k f, s => by
    have : Measurable fun t : Tab (.node false k f) => ∏ i, wt (f i) (t.2 i) (s i) :=
      Finset.measurable_fun_prod _ fun i _ => (wt_meas (f i) (s i)).comp (meas_child f i)
    exact this

def Facs (T : Tree) : Set (Path T → ℝ) := {d | ∃ π, Rows true T π ∧ d = fac true T π}

theorem facs_node_true {k : ℕ} {f : Fin (k+1) → Tree} {d : Path (.node true k f) → ℝ} :
    d ∈ Facs (.node true k f) ↔ ∃ r ∈ Simplex (Fin (k+1)), ∃ e : (i : Fin (k+1)) → Path (f i) → ℝ,
      (∀ i, e i ∈ Facs (f i)) ∧ ∀ i w, d ⟨i, w⟩ = r i * e i w := by
  constructor
  · rintro ⟨π, h, rfl⟩
    refine ⟨π.1, by simpa using h.1, fun i => fac true (f i) (π.2 i), fun i => ⟨_, h.2 i, rfl⟩,
      fun i w => by simp [fac_node]⟩
  · rintro ⟨r, hr, e, he, hd⟩
    choose t ht et using he
    refine ⟨(r, t), ⟨by simpa using hr, ht⟩, ?_⟩
    funext ⟨i, w⟩
    have e1 : e i w = fac true (f i) (t i) w := congrFun (et i) w
    refine (hd i w).trans ?_
    change r i * e i w = r i * fac true (f i) (t i) w
    rw [e1]

theorem facs_node_false {k : ℕ} {f : Fin (k+1) → Tree} {d : Path (.node false k f) → ℝ} :
    d ∈ Facs (.node false k f) ↔ ∀ i, (fun w => d ⟨i, w⟩) ∈ Facs (f i) := by
  constructor
  · rintro ⟨π, h, rfl⟩ i
    exact ⟨π.2 i, h.2 i, by funext w; simp [fac_node]⟩
  · intro h
    choose t ht et using h
    refine ⟨((0 : Fin (k+1) → ℝ), t), ⟨by simp, ht⟩, ?_⟩
    funext ⟨i, w⟩
    have e1 : d ⟨i, w⟩ = fac true (f i) (t i) w := congrFun (et i) w
    refine e1.trans ?_
    change _ = 1 * fac true (f i) (t i) w
    rw [one_mul]

theorem facs_convex : ∀ T : Tree, Convex ℝ (Facs T)
  | .leaf => by
    intro x ⟨_, _, hx⟩ y ⟨_, _, hy⟩ a b _ _ hab
    refine ⟨(), trivial, ?_⟩
    subst hx; subst hy
    funext w
    change a * 1 + b * 1 = 1
    linarith
  | .node false k f => by
    intro x hx y hy a b ha hb hab
    rw [facs_node_false] at *
    exact fun i => facs_convex (f i) (hx i) (hy i) ha hb hab
  | .node true k f => by
    intro x hx y hy a b ha hb hab
    rw [facs_node_true] at *
    obtain ⟨r, hr, e, he, hx⟩ := hx
    obtain ⟨r', hr', e', he', hy⟩ := hy
    refine ⟨fun i => a * r i + b * r' i, ⟨fun i => add_nonneg (mul_nonneg ha (hr.1 i))
      (mul_nonneg hb (hr'.1 i)), ?_⟩, fun i => if a * r i + b * r' i = 0 then e i else
        (a * r i / (a * r i + b * r' i)) • e i + (b * r' i / (a * r i + b * r' i)) • e' i, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr.2, hr'.2]; simpa using hab
    · intro i
      have n1 := mul_nonneg ha (hr.1 i); have n2 := mul_nonneg hb (hr'.1 i)
      beta_reduce
      split_ifs with h0
      · exact he i
      · exact facs_convex (f i) (he i) (he' i) (div_nonneg n1 (add_nonneg n1 n2))
          (div_nonneg n2 (add_nonneg n1 n2)) (by rw [← add_div, div_self h0])
    · intro i w
      have n1 := mul_nonneg ha (hr.1 i); have n2 := mul_nonneg hb (hr'.1 i)
      have g : (a • x + b • y) ⟨i, w⟩ = a * r i * e i w + b * r' i * e' i w := by
        change a * x ⟨i, w⟩ + b * y ⟨i, w⟩ = _
        rw [hx, hy]; ring
      refine g.trans ?_
      beta_reduce
      split_ifs with h0
      · have e1 : a * r i = 0 := by linarith
        have e2 : b * r' i = 0 := by linarith
        rw [h0, e1, e2]; ring
      · change _ = (a * r i + b * r' i) * ((a * r i / (a * r i + b * r' i)) * e i w +
          (b * r' i / (a * r i + b * r' i)) * e' i w)
        field_simp

theorem mix_controller (l : Strat T → ℝ) (hl : l ∈ Simplex (Strat T)) :
    ∃ π, Rows true T π ∧ ∀ w, fac true T π w = ∑ s, l s * fac true T (pure T s) w := by
  have := (facs_convex T).sum_mem (t := Finset.univ) (w := l)
    (z := fun s => fac true T (pure T s)) (fun s _ => hl.1 s) hl.2
    (fun s _ => ⟨_, pure_rows T s, rfl⟩)
  obtain ⟨π, h, e⟩ := this
  refine ⟨π, h, fun w => ?_⟩
  rw [← e]; simp

def dis : (T : Tree) → Strat T → (Path T → ℝ) → Tab T
  | .leaf, _, _ => ()
  | .node true _ f, s, u => (0, fun i => dis (f i) (s.2 i) fun w => u ⟨i, w⟩)
  | .node false _ f, s, u =>
    (if ∑ w, u w = 0 then Pi.single 0 1 else fun i => (∑ w, u ⟨i, w⟩) / ∑ w, u w,
      fun i => dis (f i) (s i) fun w => u ⟨i, w⟩)

theorem dis_rows : ∀ (T : Tree) (s : Strat T) (u : Path T → ℝ), (∀ w, 0 ≤ u w) →
    Rows false T (dis T s u)
  | .leaf, _, _, _ => trivial
  | .node true k f, s, u, hu =>
    ⟨by simp [dis], fun i => dis_rows (f i) (s.2 i) _ fun w => hu ⟨i, w⟩⟩
  | .node false k f, s, u, hu => by
    refine ⟨?_, fun i => dis_rows (f i) (s i) _ fun w => hu ⟨i, w⟩⟩
    simp only [dis, ite_true]
    split_ifs with h
    · exact single_simplex 0
    · refine ⟨fun i => div_nonneg (Finset.sum_nonneg fun w _ => hu _)
        (Finset.sum_nonneg fun w _ => hu _), ?_⟩
      rw [← Finset.sum_div, ← sum_path f u, div_self h]

theorem dis_mass : ∀ (T : Tree) (s : Strat T) (u : Path T → ℝ), (∀ w, 0 ≤ u w) →
    (∀ w, fac true T (pure T s) w = 0 → u w = 0) → ∀ w,
    (∑ v, u v) * mass (dis T s u) (pure T s) w = u w
  | .leaf, s, u, _, _, w => by
    have e : ∑ v : Path .leaf, u v = u w :=
      Fintype.sum_eq_single (α := Unit) (f := u) w fun v hv => absurd rfl hv
    rw [e]; change u w * (1 * 1) = u w; ring
  | .node true k f, s, u, hu, h0, ⟨i, w⟩ => by
    rw [mass_node]
    simp only [ite_true]
    change (∑ v, u v) * ((Pi.single s.1 1 : Fin (k+1) → ℝ) i *
      mass (dis (f i) (s.2 i) fun w => u ⟨i, w⟩) (pure (f i) (s.2 i)) w) = _
    have hz : ∀ j, j ≠ s.1 → ∀ v, u ⟨j, v⟩ = 0 := fun j hj v => h0 ⟨j, v⟩ (by
      rw [fac_node]; simp [pure, hj])
    by_cases hi : i = s.1
    · have e : ∑ v, u v = ∑ v, u ⟨i, v⟩ := by
        rw [sum_path]
        refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
        exact Finset.sum_eq_zero fun v _ => hz j (hi ▸ hj) v
      rw [e]
      have := dis_mass (f i) (s.2 i) (fun w => u ⟨i, w⟩) (fun v => hu _)
        (fun v hv => h0 ⟨i, v⟩ (by rw [fac_node]; simp [pure, hv])) w
      subst hi
      simpa using this
    · simp [hi, hz i hi w]
  | .node false k f, s, u, hu, h0, ⟨i, w⟩ => by
    rw [mass_node]
    simp only [Bool.false_eq_true, ite_false]
    have ih := dis_mass (f i) (s i) (fun w => u ⟨i, w⟩) (fun v => hu _)
        (fun v hv => h0 ⟨i, v⟩ (by rw [fac_node]; simp [pure, hv])) w
    simp only [dis, pure]
    split_ifs with h
    · rw [h, zero_mul]
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => hu v).1 h _ (Finset.mem_univ _)).symm
    · rw [← mul_assoc, mul_div_cancel₀ _ h]; exact ih

theorem dis_meas : ∀ (T : Tree) (s : Strat T), Measurable (dis T s)
  | .leaf, _ => measurable_const
  | .node true k f, s => by
    refine Measurable.prodMk measurable_const (Measurable.of_eval fun i => ?_)
    exact (dis_meas (f i) (s.2 i)).comp (Measurable.of_eval fun w => measurable_pi_apply _)
  | .node false k f, s => by
    have hs : Measurable fun u : Path (.node false k f) → ℝ => ∑ w, u w :=
      Finset.measurable_fun_sum _ fun w _ => measurable_pi_apply w
    refine Measurable.prodMk ?_ (Measurable.of_eval fun i => ?_)
    · refine Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_const ?_
      refine Measurable.of_eval fun i => Measurable.div ?_ hs
      exact Finset.measurable_fun_sum _ fun w _ => measurable_pi_apply _
    · exact (dis_meas (f i) (s i)).comp (Measurable.of_eval fun w => measurable_pi_apply _)

theorem pure_fac : ∀ (T : Tree) (s : Strat T) (w : Path T),
    fac true T (pure T s) w = 0 ∨ fac true T (pure T s) w = 1
  | .leaf, _, _ => Or.inr rfl
  | .node true k f, s, ⟨i, w⟩ => by
    rw [fac_node]
    rcases pure_fac (f i) (s.2 i) w with h | h
    · left; simp [pure, h]
    · by_cases hi : i = s.1
      · right; subst hi; simp [pure, h]
      · left; simp [pure, hi]
  | .node false k f, s, ⟨i, w⟩ => by
    rw [fac_node]; simpa [pure] using pure_fac (f i) (s i) w

theorem exists_consistent : ∀ (T : Tree) (w : Path T), ∃ s, fac true T (pure T s) w = 1
  | .leaf, _ => ⟨(), rfl⟩
  | .node true k f, ⟨i, w⟩ => by
    obtain ⟨s, hs⟩ := exists_consistent (f i) w
    classical
    refine ⟨(i, Function.update (fun j => (instNonemptyStrat (f j)).some) i s), ?_⟩
    rw [fac_node]; simp [pure, hs]
  | .node false k f, ⟨i, w⟩ => by
    obtain ⟨s, hs⟩ := exists_consistent (f i) w
    classical
    refine ⟨Function.update (fun j => (instNonemptyStrat (f j)).some) i s, ?_⟩
    rw [fac_node]; simp [pure, hs]

end Full
