import Full.Attain

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

def sqd (z a : Path T → ℝ) : ℝ := ∑ w, (z w - a w) ^ 2

theorem sqd_nonneg (z a : Path T → ℝ) : 0 ≤ sqd z a := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem sqd_self (z : Path T → ℝ) : sqd z z = 0 := by simp [sqd]
theorem sqd_zero {z a : Path T → ℝ} (h : sqd z a = 0) : z = a := by
  funext w
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h w (Finset.mem_univ w)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem sqd_le {z a : Path T → ℝ} (hz : ∀ w, z w ∈ Set.Icc (0:ℝ) 1) (ha : ∀ w, a w ∈ Set.Icc (0:ℝ) 1) :
    sqd z a ≤ ∑ w, |a w - z w| := by
  refine Finset.sum_le_sum fun w _ => ?_
  obtain ⟨h0, h1⟩ := diff_unit (ha w) (hz w)
  rw [← sq_abs, abs_sub_comm]; nlinarith

theorem sqd_lip {z a b : Path T → ℝ} (hz : ∀ w, z w ∈ Set.Icc (0:ℝ) 1) (ha : ∀ w, a w ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ w, b w ∈ Set.Icc (0:ℝ) 1) : sqd z b ≤ sqd z a + 2 * ∑ w, |a w - b w| := by
  unfold sqd
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have h1 := le_abs_self (a w - b w); have h2 := neg_abs_le (a w - b w)
  obtain ⟨z0, z1⟩ := hz w; obtain ⟨a0, a1⟩ := ha w; obtain ⟨b0, b1⟩ := hb w
  have e : (z w - b w)^2 = (z w - a w)^2 + (a w - b w) * (2 * z w - a w - b w) := by ring
  rw [e]
  have : (a w - b w) * (2 * z w - a w - b w) ≤ |a w - b w| * |2 * z w - a w - b w| := by
    rw [← abs_mul]; exact le_abs_self _
  have h3 : |2 * z w - a w - b w| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg (a w - b w))]

def Sys (T : Tree) : Set (Tab T × Tab T) := {t | Rows false T t} ×ˢ {t | Rows true T t}

theorem sys_compact (T : Tree) : IsCompact (Sys T) := (rows_compact false T).prod (rows_compact true T)

theorem mass_cont (w : Path T) : Continuous fun t : Tab T × Tab T => mass t.1 t.2 w :=
  ((fac_cont false T w).comp continuous_fst).mul ((fac_cont true T w).comp continuous_snd)

theorem mass_unit {t : Tab T × Tab T} (h : t ∈ Sys T) (w : Path T) : mass t.1 t.2 w ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mass_nonneg h.1 h.2 w, mass_le_one h.1 h.2 w⟩

def disc (M : ℝ) (a : Path T → ℝ) (t : Tab T × Tab T) : ℝ := max (1 - M * sqd (mass t.1 t.2) a) 0

theorem disc_nonneg (M : ℝ) (a : Path T → ℝ) (t : Tab T × Tab T) : 0 ≤ disc M a t := le_max_right _ _
theorem disc_le_one {M : ℝ} (hM : 0 ≤ M) (a : Path T → ℝ) (t : Tab T × Tab T) : disc M a t ≤ 1 :=
  max_le (by linarith [mul_nonneg hM (sqd_nonneg (mass t.1 t.2) a)]) zero_le_one

def pval (M : ℝ) (q g a : Path T → ℝ) (t : Tab T × Tab T) : ℝ :=
  (∑ w, q w * fac true T t.2 w * g w) * disc M a t

def pcost (M : ℝ) (q g a : Path T → ℝ) : ℝ := sSup (pval M q g a '' Sys T)

theorem pval_cont (M : ℝ) : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ) × (Path T → ℝ)) × (Tab T × Tab T) =>
    pval M y.1.1 y.1.2.1 y.1.2.2 y.2 := by
  have hm : ∀ w, Continuous fun y : ((Path T → ℝ) × (Path T → ℝ) × (Path T → ℝ)) × (Tab T × Tab T) =>
      mass y.2.1 y.2.2 w := fun w => (mass_cont w).comp continuous_snd
  have hf : ∀ w, Continuous fun y : ((Path T → ℝ) × (Path T → ℝ) × (Path T → ℝ)) × (Tab T × Tab T) =>
      fac true T y.2.2 w := fun w => (fac_cont true T w).comp (continuous_snd.comp continuous_snd)
  have h1 : ∀ w, Continuous fun y : ((Path T → ℝ) × (Path T → ℝ) × (Path T → ℝ)) × (Tab T × Tab T) => y.1.1 w :=
    fun w => by fun_prop
  have h2 : ∀ w, Continuous fun y : ((Path T → ℝ) × (Path T → ℝ) × (Path T → ℝ)) × (Tab T × Tab T) => y.1.2.1 w :=
    fun w => by fun_prop
  have h3 : ∀ w, Continuous fun y : ((Path T → ℝ) × (Path T → ℝ) × (Path T → ℝ)) × (Tab T × Tab T) => y.1.2.2 w :=
    fun w => by fun_prop
  refine Continuous.mul (continuous_finsetSum _ fun w _ => ((h1 w).mul (hf w)).mul (h2 w)) ?_
  have hd : Continuous fun y : ((Path T → ℝ) × (Path T → ℝ) × (Path T → ℝ)) × (Tab T × Tab T) =>
      sqd (mass y.2.1 y.2.2) y.1.2.2 := continuous_finsetSum _ fun w _ => ((hm w).sub (h3 w)).pow 2
  exact (continuous_const.sub (continuous_const.mul hd)).max continuous_const

theorem pcost_meas (M : ℝ) : Measurable fun y : (Path T → ℝ) × (Path T → ℝ) × (Path T → ℝ) =>
    pcost M y.1 y.2.1 y.2.2 :=
  ((sys_compact T).continuous_sSup (f := fun (y : (Path T → ℝ) × (Path T → ℝ) × (Path T → ℝ)) t =>
    pval M y.1 y.2.1 y.2.2 t) (pval_cont M)).measurable

section
variable {M : ℝ} (hM : 0 ≤ M) {q : Tab T} (hq : Rows false T q)

include hq in
theorem test_mem {g : Path T → ℝ} (hg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1) {π : Tab T} (hπ : Rows true T π) :
    ∑ w, fac false T q w * fac true T π w * g w ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun w _ => mul_nonneg (mass_nonneg hq hπ w) (hg w).1, ?_⟩
  rw [← mass_sum T q π hq hπ]
  exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (mass_nonneg hq hπ w) (hg w).2

include hM hq in
theorem pval_mem {g : Path T → ℝ} (hg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1) (a : Path T → ℝ) {t : Tab T × Tab T}
    (ht : t ∈ Sys T) : pval M (fac false T q) g a t ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0, h1⟩ := test_mem hq hg ht.2
  exact ⟨mul_nonneg h0 (disc_nonneg _ _ _), mul_le_one_real h1 (disc_nonneg _ _ _) (disc_le_one hM _ _)⟩

include hM hq in
theorem pval_le {g : Path T → ℝ} (hg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1) (a : Path T → ℝ) {t : Tab T × Tab T}
    (ht : t ∈ Sys T) : pval M (fac false T q) g a t ≤ pcost M (fac false T q) g a :=
  le_csSup ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (pval_mem hM hq hg a ht).2⟩ ⟨t, ht, rfl⟩

theorem sys_nonempty (T : Tree) {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π) : (Sys T).Nonempty :=
  ⟨(p, π), hp, hπ⟩

include hM hq in
theorem pcost_mem {g : Path T → ℝ} (hg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1) (a : Path T → ℝ) :
    pcost M (fac false T q) g a ∈ Set.Icc (0:ℝ) 1 := by
  have hs : (q, pure T (instNonemptyStrat T).some) ∈ Sys T := ⟨hq, pure_rows T _⟩
  refine ⟨(pval_mem hM hq hg a hs).1.trans (pval_le hM hq hg a hs), csSup_le ⟨_, _, hs, rfl⟩ ?_⟩
  rintro _ ⟨t, ht, rfl⟩; exact (pval_mem hM hq hg a ht).2

include hM hq in

theorem pcost_lip {g g' a a' : Path T → ℝ} (hg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1) (hg' : ∀ w, g' w ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ w, a w ∈ Set.Icc (0:ℝ) 1) (ha' : ∀ w, a' w ∈ Set.Icc (0:ℝ) 1) :
    pcost M (fac false T q) g a ≤ pcost M (fac false T q) g' a' +
      (∑ w, |g w - g' w| + 2 * M * ∑ w, |a w - a' w|) := by
  have hs : (q, pure T (instNonemptyStrat T).some) ∈ Sys T := ⟨hq, pure_rows T _⟩
  refine csSup_le ⟨_, _, hs, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  refine le_trans ?_ (add_le_add_left (pval_le hM hq hg' a' ht) _)
  obtain ⟨A0, A1⟩ := test_mem hq hg ht.2
  obtain ⟨B0, B1⟩ := test_mem hq hg' ht.2
  have h1 : ∑ w, fac false T q w * fac true T t.2 w * g w ≤ ∑ w, fac false T q w * fac true T t.2 w * g' w
      + ∑ w, |g w - g' w| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have m0 := mass_nonneg hq ht.2 w; have m1 := mass_le_one hq ht.2 w
    unfold mass at m0 m1
    have := le_abs_self (g w - g' w)
    nlinarith [abs_nonneg (g w - g' w), mul_le_mul_of_nonneg_left this m0, mul_le_mul_of_nonneg_right m1 (abs_nonneg (g w - g' w))]
  have h2 : disc M a t ≤ disc M a' t + 2 * M * ∑ w, |a w - a' w| := by
    have := sqd_lip (mass_unit ht) ha ha'
    have h3 : 0 ≤ ∑ w, |a w - a' w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine max_le ?_ (add_nonneg (disc_nonneg _ _ _) (by positivity))
    refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    nlinarith [mul_le_mul_of_nonneg_left this hM]
  unfold pval
  have d0 := disc_nonneg M a t; have d1 := disc_le_one hM a t
  have d0' := disc_nonneg M a' t
  have s0 : 0 ≤ ∑ w, |g w - g' w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have s1 : 0 ≤ 2 * M * ∑ w, |a w - a' w| := mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  calc _ ≤ (∑ w, fac false T q w * fac true T t.2 w * g' w + ∑ w, |g w - g' w|) * disc M a t :=
        mul_le_mul_of_nonneg_right h1 d0
    _ ≤ (∑ w, fac false T q w * fac true T t.2 w * g' w) * (disc M a' t + 2 * M * ∑ w, |a w - a' w|) + ∑ w, |g w - g' w| := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h2 B0) (mul_le_of_le_one_right s0 d1)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right B1 s1]
end

theorem fac_unique : ∀ (T : Tree) (p π p' π' : Tab T), Rows false T p → Rows true T π → Rows false T p' →
    Rows true T π' → (∀ w, mass p π w = mass p' π' w) → ∀ w, 0 < mass p π w → fac true T π w = fac true T π' w
  | .leaf, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .node c k f, p, π, p', π', hp, hπ, hp', hπ', h, ⟨i, w⟩, pos => by
    let u : Fin (k+1) → ℝ := fun i => if c then π.1 i else p.1 i
    let u' : Fin (k+1) → ℝ := fun i => if c then π'.1 i else p'.1 i
    have e1 : ∀ i, ∑ w, mass p π (⟨i, w⟩ : Path (.node c k f)) = u i := fun i => by
      simp_rw [mass_node]
      rw [← Finset.mul_sum, mass_sum _ _ _ (hp.2 i) (hπ.2 i), mul_one]
    have e2 : ∀ i, ∑ w, mass p' π' (⟨i, w⟩ : Path (.node c k f)) = u' i := fun i => by
      simp_rw [mass_node]
      rw [← Finset.mul_sum, mass_sum _ _ _ (hp'.2 i) (hπ'.2 i), mul_one]
    have eu : u i = u' i := by
      rw [← e1, ← e2]; exact Finset.sum_congr rfl fun w _ => h ⟨i, w⟩
    have pos' := pos
    rw [mass_node] at pos'
    change 0 < u i * mass (p.2 i) (π.2 i) w at pos'
    have m0 := mass_nonneg (hp.2 i) (hπ.2 i) w
    have u0 : 0 ≤ u i := by
      rw [← e1]; exact Finset.sum_nonneg fun w _ => mass_nonneg hp hπ _
    have upos : 0 < u i := lt_of_le_of_ne u0 fun h => by rw [← h, zero_mul] at pos'; exact lt_irrefl _ pos'
    have mpos : 0 < mass (p.2 i) (π.2 i) w := lt_of_le_of_ne m0 fun h => by
      rw [← h, mul_zero] at pos'; exact lt_irrefl _ pos'
    have ih := fac_unique (f i) (p.2 i) (π.2 i) (p'.2 i) (π'.2 i) (hp.2 i) (hπ.2 i) (hp'.2 i) (hπ'.2 i)
      (fun w => by
        have h1 := h ⟨i, w⟩
        rw [mass_node, mass_node] at h1
        change u i * _ = u' i * _ at h1
        rw [← eu] at h1
        exact mul_left_cancel₀ upos.ne' h1) w mpos
    rw [fac_node, fac_node, ih]
    cases c
    · simp
    · have : π.1 i = π'.1 i := by simpa [u, u'] using eu
      rw [this]

theorem pcost_limit {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
    {g : Path T → ℝ} (hg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1) (gz : ∀ w, g w ≠ 0 → 0 < mass p π w) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ M, M₀ ≤ M →
      pcost M (fac false T q) g (mass p π) ≤ ∑ w, mass q π w * g w + ε := by
  have hs : (q, pure T (instNonemptyStrat T).some) ∈ Sys T := ⟨hq, pure_rows T _⟩
  set D := ∑ w, mass q π w * g w with hD
  have D0 : 0 ≤ D := Finset.sum_nonneg fun w _ => mul_nonneg (mass_nonneg hq hπ w) (hg w).1
  let F : Tab T × Tab T → ℝ := fun t => ∑ w, fac false T q w * fac true T t.2 w * g w
  have cF : Continuous F := continuous_finsetSum _ fun w _ =>
    (continuous_const.mul ((fac_cont true T w).comp continuous_snd)).mul continuous_const
  have cd : Continuous fun t : Tab T × Tab T => sqd (mass t.1 t.2) (mass p π) :=
    continuous_finsetSum _ fun w _ => ((mass_cont w).sub continuous_const).pow 2
  let B : Set (Tab T × Tab T) := Sys T ∩ {t | D + ε ≤ F t}
  have kB : IsCompact B := (sys_compact T).inter_right (isClosed_le continuous_const cF)
  have posB : ∀ t ∈ B, 0 < sqd (mass t.1 t.2) (mass p π) := by
    intro t ht
    refine lt_of_le_of_ne (sqd_nonneg _ _) fun h => ?_
    have e := sqd_zero h.symm
    have : F t = D := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h0 : g w = 0
      · rw [h0, mul_zero, mul_zero]
      · have := fac_unique T p π t.1 t.2 hp hπ ht.1.1 ht.1.2 (fun w => (congrFun e w).symm) w (gz w h0)
        rw [← this]; rfl
    have h2 : D + ε ≤ F t := ht.2
    linarith
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ B, δ ≤ sqd (mass t.1 t.2) (mass p π) := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun t ht => by rw [h] at ht; exact ht.elim⟩
    · obtain ⟨t, ht, hm⟩ := kB.exists_isMinOn h cd.continuousOn
      exact ⟨_, posB t ht, fun s hs => hm hs⟩
  refine ⟨1/δ, by positivity, fun M hM => ?_⟩
  have M0 : 0 ≤ M := le_trans (by positivity) hM
  refine csSup_le ⟨_, _, hs, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  by_cases h : D + ε ≤ F t
  · have h1 := hδ t ⟨ht, h⟩
    have : disc M (mass p π) t = 0 := by
      refine max_eq_right ?_
      have := mul_le_mul hM h1 δ0.le M0
      rw [one_div_mul_cancel δ0.ne'] at this
      linarith
    unfold pval
    rw [this, mul_zero]; linarith
  · obtain ⟨F0, _⟩ := test_mem hq hg ht.2
    have := mul_le_of_le_one_right F0 (disc_le_one M0 (mass p π) t)
    change (∑ w, fac false T q w * fac true T t.2 w * g w) * disc M (mass p π) t ≤ D + ε
    have h3 : ∑ w, fac false T q w * fac true T t.2 w * g w < D + ε := not_le.1 h
    linarith

def ker (a : Path T → ℝ) (w₁ w₂ : Path T) : ℝ :=
  ∑ w, ((if w₁ = w then 1 else 0) - a w) * ((if w₂ = w then 1 else 0) - a w)

theorem ker_abs {a : Path T → ℝ} (ha : ∀ w, a w ∈ Set.Icc (0:ℝ) 1) (w₁ w₂ : Path T) :
    |ker a w₁ w₂| ≤ Fintype.card (Path T) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _w : Path T, (1:ℝ) := Finset.sum_le_sum fun w _ => by
        have h : ∀ v : Path T, |(if v = w then (1:ℝ) else 0) - a w| ≤ 1 := fun v =>
          (diff_unit (by split_ifs <;> simp) (ha w)).2
        rw [abs_mul]; exact mul_le_one_real (h _) (abs_nonneg _) (h _)
    _ = _ := by simp

theorem ker_mean {z : Path T → ℝ} (h1 : ∑ w, z w = 1) (a : Path T → ℝ) :
    ∑ r : Path T × Path T, z r.1 * z r.2 * ker a r.1 r.2 = sqd z a := by
  have m : ∀ w, ∑ v, z v * ((if v = w then (1:ℝ) else 0) - a w) = z w - a w := fun w => by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
    simp
  have : ∀ r : Path T × Path T, z r.1 * z r.2 * ker a r.1 r.2 = ∑ w,
      (z r.1 * ((if r.1 = w then (1:ℝ) else 0) - a w)) * (z r.2 * ((if r.2 = w then (1:ℝ) else 0) - a w)) := by
    intro r; unfold ker; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  rw [sq, ← m w, Finset.sum_mul_sum]

end Full
