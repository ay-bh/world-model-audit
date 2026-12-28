import Full.Appendix.Runs

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace Full

def TaEnt : Tree → Type
  | .leaf => Empty
  | .node _ k f => (i : Fin (k+1)) × Option (TaEnt (f i))

instance instFintypeTaEnt : (T : Tree) → Fintype (TaEnt T)
  | .leaf => inferInstanceAs (Fintype Empty)
  | .node _ k f =>
    letI := fun i => instFintypeTaEnt (f i)
    inferInstanceAs (Fintype ((i : Fin (k+1)) × Option (TaEnt (f i))))

instance (T : Tree) : MeasurableSpace (TaEnt T) := ⊤
instance (T : Tree) : DiscreteMeasurableSpace (TaEnt T) := ⟨fun _ => trivial⟩

theorem ta_sum_ent {b : Bool} {k : ℕ} (f : Fin (k+1) → Tree) (g : TaEnt (.node b k f) → ℝ) :
    ∑ e, g e = ∑ i, (g ⟨i, none⟩ + ∑ e : TaEnt (f i), g ⟨i, some e⟩) := by
  refine (Fintype.sum_sigma (α := fun i => Option (TaEnt (f i))) g).trans ?_
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_option _

def ta_sub {b : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (u : TaEnt (.node b k f) → ℝ) (i : Fin (k+1)) :
    TaEnt (f i) → ℝ := fun e => u ⟨i, some e⟩

def ta_row {b : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (u : TaEnt (.node b k f) → ℝ) (i : Fin (k+1)) : ℝ :=
  u ⟨i, none⟩

def ta_ent : (T : Tree) → (π q : Tab T) → TaEnt T → ℝ
  | .node b _ _, π, q, ⟨i, none⟩ => if b then π.1 i else q.1 i
  | .node _ _ f, π, q, ⟨i, some e⟩ => ta_ent (f i) (π.2 i) (q.2 i) e

def ta_prd : (T : Tree) → (TaEnt T → ℝ) → Path T → ℝ
  | .leaf, _, _ => 1
  | .node _ _ f, u, w => ta_row u w.1 * ta_prd (f w.1) (ta_sub u w.1) w.2

def ta_dst : (T : Tree) → (b c : TaEnt T → ℝ) → Path T → ℝ
  | .leaf, _, _, _ => 0
  | .node _ _ f, b, c, w =>
    ∑ j, (ta_row b j - ta_row c j) ^ 2 + ta_dst (f w.1) (ta_sub b w.1) (ta_sub c w.1) w.2

def ta_pen : (T : Tree) → (TaEnt T → ℝ) → Run1 T → ℝ
  | .leaf, _, _ => 0
  | .node true _ f, u, a =>
    (∑ j, ta_row u j ^ 2 - 2 * ta_row u a.1) + ta_pen (f a.1) (ta_sub u a.1) a.2.2
  | .node false _ f, u, a =>
    (∑ j, ta_row u j ^ 2 - 2 * ta_row u (a.2.1 (0 : Fin 1))) + ta_pen (f a.1) (ta_sub u a.1) a.2.2

def ta_unit {T : Tree} (u : TaEnt T → ℝ) : Prop := ∀ e, u e ∈ Set.Icc (0:ℝ) 1

theorem ta_ent_row {b : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (π q : Tab (.node b k f)) (i : Fin (k+1)) :
    ta_row (ta_ent _ π q) i = if b then π.1 i else q.1 i := rfl
theorem ta_ent_sub {b : Bool} {k : ℕ} {f : Fin (k+1) → Tree} (π q : Tab (.node b k f)) (i : Fin (k+1)) :
    ta_sub (ta_ent _ π q) i = ta_ent (f i) (π.2 i) (q.2 i) := rfl

theorem ta_simplex_unit {J : Type*} [Fintype J] {r : J → ℝ} (h : r ∈ Simplex J) (i : J) : r i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨h.1 i, by rw [← h.2]; exact Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)⟩

theorem ta_ent_unit : ∀ (T : Tree) (π q : Tab T), Rows true T π → Rows false T q → ta_unit (ta_ent T π q)
  | .leaf, _, _, _, _ => fun e => e.elim
  | .node b k f, π, q, hπ, hq => by
    rintro ⟨i, _ | e⟩
    · change (if b then π.1 i else q.1 i) ∈ _
      cases b
      · exact ta_simplex_unit (show q.1 ∈ Simplex _ from hq.1) i
      · exact ta_simplex_unit (show π.1 ∈ Simplex _ from hπ.1) i
    · exact ta_ent_unit (f i) _ _ (hπ.2 i) (hq.2 i) e

theorem ta_ent_prd : ∀ (T : Tree) (π q : Tab T) (w : Path T), ta_prd T (ta_ent T π q) w = mass q π w
  | .leaf, _, _, _ => by simp [ta_prd, mass]
  | .node b k f, π, q, ⟨i, w⟩ => by
    rw [mass_node, ← ta_ent_prd (f i)]; rfl

theorem ta_prd_unit : ∀ (T : Tree) (u : TaEnt T → ℝ), ta_unit u → ∀ w, ta_prd T u w ∈ Set.Icc (0:ℝ) 1
  | .leaf, _, _, _ => ⟨zero_le_one, le_rfl⟩
  | .node b k f, u, hu, ⟨i, w⟩ => by
    have h1 := hu ⟨i, none⟩
    have h2 := ta_prd_unit (f i) (ta_sub u i) (fun e => hu ⟨i, some e⟩) w
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one_real h1.2 h2.1 h2.2⟩

theorem ta_dst_nonneg : ∀ (T : Tree) (b c : TaEnt T → ℝ) (w : Path T), 0 ≤ ta_dst T b c w
  | .leaf, _, _, _ => le_rfl
  | .node _ _ f, _, _, ⟨i, w⟩ =>
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (ta_dst_nonneg (f i) _ _ w)

theorem ta_prd_sq : ∀ (T : Tree) (b c : TaEnt T → ℝ), ta_unit b → ta_unit c → ∀ w,
    (ta_prd T b w - ta_prd T c w) ^ 2 ≤ 2 ^ steps T w * ta_dst T b c w
  | .leaf, _, _, _, _, _ => by simp [ta_prd, ta_dst]
  | .node _ k f, b, c, hb, hc, ⟨i, w⟩ => by
    have ih := ta_prd_sq (f i) (ta_sub b i) (ta_sub c i) (fun e => hb ⟨i, some e⟩) (fun e => hc ⟨i, some e⟩) w
    have hB := ta_prd_unit (f i) (ta_sub b i) (fun e => hb ⟨i, some e⟩) w
    have h1 : ta_row c i ∈ Set.Icc (0:ℝ) 1 := hc ⟨i, none⟩
    have hs : (ta_row b i - ta_row c i) ^ 2 ≤ ∑ j, (ta_row b j - ta_row c j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (ta_row b j - ta_row c j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    change (ta_row b i * ta_prd (f i) (ta_sub b i) w - ta_row c i * ta_prd (f i) (ta_sub c i) w) ^ 2 ≤
      2 ^ (1 + steps (f i) w) * (∑ j, (ta_row b j - ta_row c j) ^ 2 + ta_dst (f i) (ta_sub b i) (ta_sub c i) w)
    set x := ta_row b i
    set y := ta_row c i
    set X := ta_prd (f i) (ta_sub b i) w
    set Y := ta_prd (f i) (ta_sub c i) w
    set D := ta_dst (f i) (ta_sub b i) (ta_sub c i) w
    set S := ∑ j, (ta_row b j - ta_row c j) ^ 2
    set P : ℝ := 2 ^ steps (f i) w with hP
    have P1 : 1 ≤ P := one_le_pow₀ (by norm_num)
    have e : x * X - y * Y = (x - y) * X + y * (X - Y) := by ring
    have a1 : ((x - y) * X) ^ 2 ≤ (x - y) ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hB.1 hB.2)
    have a2 : (y * (X - Y)) ^ 2 ≤ (X - Y) ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h1.1 h1.2)
    have a3 : ((x - y) * X + y * (X - Y)) ^ 2 ≤ 2 * ((x - y) * X) ^ 2 + 2 * (y * (X - Y)) ^ 2 := by
      nlinarith [sq_nonneg ((x - y) * X - y * (X - Y))]
    have S0 : 0 ≤ S := (sq_nonneg _).trans hs
    have a4 : S ≤ P * S := le_mul_of_one_le_left S0 P1
    rw [e, pow_add, pow_one]
    nlinarith

theorem ta_prd_lip : ∀ (T : Tree) (b c : TaEnt T → ℝ), ta_unit b → ta_unit c → ∀ w,
    |ta_prd T b w - ta_prd T c w| ≤ ∑ e, |b e - c e|
  | .leaf, _, _, _, _, _ => by simpa [ta_prd] using Finset.sum_nonneg fun _ _ => abs_nonneg _
  | .node _ k f, b, c, hb, hc, ⟨i, w⟩ => by
    have ih := ta_prd_lip (f i) (ta_sub b i) (ta_sub c i) (fun e => hb ⟨i, some e⟩) (fun e => hc ⟨i, some e⟩) w
    have hB := ta_prd_unit (f i) (ta_sub b i) (fun e => hb ⟨i, some e⟩) w
    have h1 : ta_row c i ∈ Set.Icc (0:ℝ) 1 := hc ⟨i, none⟩
    rw [ta_sum_ent]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => |b ⟨i, none⟩ - c ⟨i, none⟩| +
      ∑ e : TaEnt (f i), |b ⟨i, some e⟩ - c ⟨i, some e⟩|) (fun j _ => add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (Finset.mem_univ i))
    change |ta_row b i * ta_prd (f i) (ta_sub b i) w - ta_row c i * ta_prd (f i) (ta_sub c i) w| ≤
      |ta_row b i - ta_row c i| + ∑ e, |ta_sub b i e - ta_sub c i e|
    have e : ta_row b i * ta_prd (f i) (ta_sub b i) w - ta_row c i * ta_prd (f i) (ta_sub c i) w =
      (ta_row b i - ta_row c i) * ta_prd (f i) (ta_sub b i) w +
        ta_row c i * (ta_prd (f i) (ta_sub b i) w - ta_prd (f i) (ta_sub c i) w) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hB.1]; exact mul_le_of_le_one_right (abs_nonneg _) hB.2
    · rw [abs_mul, abs_of_nonneg h1.1]; exact (mul_le_of_le_one_left (abs_nonneg _) h1.2).trans ih

theorem ta_dst_lip : ∀ (T : Tree) (b c : TaEnt T → ℝ), ta_unit b → ta_unit c → ∀ w,
    ta_dst T b c w ≤ ∑ e, |b e - c e|
  | .leaf, _, _, _, _, _ => by simpa [ta_dst] using Finset.sum_nonneg fun _ _ => abs_nonneg _
  | .node _ k f, b, c, hb, hc, ⟨i, w⟩ => by
    have ih := ta_dst_lip (f i) (ta_sub b i) (ta_sub c i) (fun e => hb ⟨i, some e⟩) (fun e => hc ⟨i, some e⟩) w
    rw [ta_sum_ent, Finset.sum_add_distrib]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (ih.trans
      (Finset.single_le_sum (f := fun i => ∑ e : TaEnt (f i), |b ⟨i, some e⟩ - c ⟨i, some e⟩|)
        (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    have h := diff_unit (hb ⟨j, none⟩) (hc ⟨j, none⟩)
    change (b ⟨j, none⟩ - c ⟨j, none⟩) ^ 2 ≤ _
    rw [← sq_abs]; nlinarith [h.1, h.2]

theorem ta_pen_abs : ∀ (T : Tree) (u : TaEnt T → ℝ), ta_unit u → ∀ a, |ta_pen T u a| ≤ 3 * ∑ e, u e
  | .leaf, u, hu, _ => by simpa [ta_pen] using Finset.sum_nonneg fun e _ => (hu e).1
  | .node b k f, u, hu, ⟨i, r, a⟩ => by
    have ih := ta_pen_abs (f i) (ta_sub u i) (fun e => hu ⟨i, some e⟩) a
    have r0 : ∀ j, ta_row u j ∈ Set.Icc (0:ℝ) 1 := fun j => hu ⟨j, none⟩
    have loc : ∀ l, |∑ j, ta_row u j ^ 2 - 2 * ta_row u l| ≤ 3 * ∑ j, ta_row u j := fun l => by
      have h1 : 0 ≤ ∑ j, ta_row u j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : ∑ j, ta_row u j ^ 2 ≤ ∑ j, ta_row u j := Finset.sum_le_sum fun j _ => by
        nlinarith [(r0 j).1, (r0 j).2]
      have h3 : ta_row u l ≤ ∑ j, ta_row u j := Finset.single_le_sum (fun j _ => (r0 j).1) (Finset.mem_univ l)
      have h4 := (r0 l).1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have sub : ∑ e, ta_sub u i e ≤ ∑ i, ∑ e : TaEnt (f i), u ⟨i, some e⟩ :=
      Finset.single_le_sum (f := fun i => ∑ e : TaEnt (f i), u ⟨i, some e⟩)
        (fun j _ => Finset.sum_nonneg fun e _ => (hu _).1) (Finset.mem_univ i)
    rw [ta_sum_ent, Finset.sum_add_distrib, mul_add]
    cases b
    · exact (abs_add_le _ _).trans (add_le_add (loc _) (ih.trans (by linarith)))
    · exact (abs_add_le _ _).trans (add_le_add (loc _) (ih.trans (by linarith)))

end Full
