import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Algebra.Order.Field

namespace Sharp
noncomputable section

scoped instance realTopology : TopologicalSpace ℝ := Preorder.topology ℝ
scoped instance realOrder : OrderTopology ℝ := ⟨rfl⟩

def payoff (l X Y : ℝ) : ℝ := l * min X Y - min X 1

def shift (c x y : ℝ) : ℝ := 2*c + (c+1/4)*(x+y)

theorem shift_swap (c x y : ℝ) : shift c x y = shift c y x := by
  unfold shift
  rw [add_comm x y]

def last (c X Y : ℝ) : ℝ := min X Y * (1 + 2*c - 1 / max 1 Y)

def mix (p a b : ℝ) := p * a + (1-p) * b

theorem mix_le {p a b c d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : a ≤ c) (hb : b ≤ d) :
    mix p a b ≤ mix p c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha hp) (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp'))

theorem mix_affine (p a b m h : ℝ) :
    mix p (h + m*a) (h + m*b) = h + m*mix p a b := by
  unfold mix
  ring

@[simp] theorem mix_same (p a : ℝ) : mix p a a = a := by unfold mix; ring
@[simp] theorem mix_left (a b : ℝ) : mix 1 a b = a := by simp [mix]
@[simp] theorem mix_right (a b : ℝ) : mix 0 a b = b := by simp [mix]
theorem mix_swap (p a b : ℝ) : mix (1-p) b a = mix p a b := by unfold mix; ring

def level : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => ((level n).2 + 1, (level n).1 + 1)
def plus (n : ℕ) := (level n).1
def minus (n : ℕ) := (level n).2
theorem plus_next (n : ℕ) : plus (n+1) = minus n + 1 := rfl
theorem minus_next (n : ℕ) : minus (n+1) = plus n + 1 := rfl
theorem level_cases (n : ℕ) :
    (plus n = n+1 ∧ minus n = n) ∨ (plus n = n ∧ minus n = n+1) := by
  induction n with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ n ih =>
    rw [plus_next, minus_next]
    rcases ih with ⟨h, k⟩|⟨h, k⟩ <;> simp [h, k]

theorem plus_pos (n : ℕ) : 0 < plus n := by
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ n => rw [plus_next]; exact Nat.succ_pos _

end
end Sharp

namespace Sharp
noncomputable section

structure Law where
  supp : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ i ∈ supp, 0 ≤ w i
  total : ∑ i ∈ supp, w i = 1

namespace Law

def avg (μ : Law) (f : ℕ → ℝ) : ℝ := ∑ i ∈ μ.supp, μ.w i * f i

theorem mono (μ : Law) {f g : ℕ → ℝ} (h : ∀ i ∈ μ.supp, f i ≤ g i) :
    μ.avg f ≤ μ.avg g :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (μ.pos i hi)

@[simp] theorem const (μ : Law) (a : ℝ) : μ.avg (fun _ => a) = a := by
  simp only [avg, ← Finset.sum_mul, μ.total, one_mul]

theorem add (μ : Law) (f g : ℕ → ℝ) :
    μ.avg (fun i => f i + g i) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem sub (μ : Law) (f g : ℕ → ℝ) :
    μ.avg (fun i => f i - g i) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem scale (μ : Law) (a : ℝ) (f : ℕ → ℝ) :
    μ.avg (fun i => a * f i) = a * μ.avg f := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lin {μ : Law} {f g u : ℕ → ℝ} {l m b : ℝ}
    (h : ∀ i ∈ μ.supp, l * f i - g i ≤ b + m * u i) :
    l * μ.avg f - μ.avg g ≤ b + m * μ.avg u := by
  have he := μ.mono h
  rwa [μ.sub, μ.scale, μ.add, μ.const, μ.scale] at he

end Law

inductive Game : ℕ → ℝ → ℝ → ℝ → ℝ → Prop
| leaf {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Game 0 Y X (min X Y) (min X 1)
| node {n : ℕ} {x y : ℝ} (μ : Law) (z a b : ℕ → ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (mean : μ.avg z ≤ x)
    (step : ∀ i ∈ μ.supp, Game n y (z i) (a i) (b i)) :
    Game (n+1) x y (μ.avg a) (μ.avg b)

def Achieves (d : ℕ) (v V : ℝ) := Game d 1 1 (1-v) (1-V)

namespace Game

theorem pos {n : ℕ} {x y a b : ℝ} (g : Game n x y a b) : 0 ≤ x ∧ 0 ≤ y := by
  cases g with
  | leaf hx hy => exact ⟨hy, hx⟩
  | node _ _ _ _ hx hy _ _ => exact ⟨hx, hy⟩

theorem overlaps {n : ℕ} {x y a b : ℝ} (g : Game n x y a b) :
    0 ≤ a ∧ a ≤ x ∧ a ≤ y ∧ 0 ≤ b ∧ b ≤ 1 := by
  induction g with
  | leaf hx hy =>
    exact ⟨le_min hx hy, min_le_right _ _, min_le_left _ _, le_min hx zero_le_one, min_le_right _ _⟩
  | @node n x y μ z a b hx hy hm step ih =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using μ.mono (f := fun _ => 0) (g := a) fun i hi => (ih i hi).1
    · exact (μ.mono (f := a) (g := z) fun i hi => (ih i hi).2.2.1).trans hm
    · simpa using μ.mono (f := a) (g := fun _ => y) fun i hi => (ih i hi).2.1
    · simpa using μ.mono (f := fun _ => 0) (g := b) fun i hi => (ih i hi).2.2.2.1
    · simpa using μ.mono (f := b) (g := fun _ => 1) fun i hi => (ih i hi).2.2.2.2

theorem leaf_large {l X Y : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    l * min X Y - min X 1 ≤ l^2 / 4 * Y * X := by
  rcases le_total X 1 with h|h
  · rw [min_eq_left h]
    have h1 := mul_le_mul_of_nonneg_left (min_le_left X Y) hl
    have h2 := mul_le_mul_of_nonneg_right hl1 hx
    have h3 : 0 ≤ l^2 / 4 * Y * X := by positivity
    linarith
  · rw [min_eq_right h]
    have hh : min X Y * min X Y ≤ Y * X :=
      mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min hx hy) hy
    have h1 := mul_le_mul_of_nonneg_left hh (sq_nonneg l)
    nlinarith only [h1, sq_nonneg (l * min X Y - 2)]

theorem large {l x y a b : ℝ} {n : ℕ}
    (g : Game n x y a b) (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    l*a - b ≤ l^2 / 4 * x * y := by
  induction g with
  | leaf hx hy => exact leaf_large hl hl1 hx hy
  | @node n x y μ z a b hx hy hm step ih =>
    have hs : l * μ.avg a - μ.avg b ≤ 0 + (l^2/4*y) * μ.avg z :=
      Law.lin fun i hi => by simpa only [zero_add] using ih i hi
    have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ l^2/4*y by positivity)
    linarith

theorem last_factor_nonneg {c Y : ℝ} (hc : 0 ≤ c) :
    0 ≤ 1+2*c-1/max 1 Y := by
  have hm : 1 ≤ max 1 Y := le_max_left _ _
  have hd : 1 / max 1 Y ≤ 1 := (div_le_iff₀ (by linarith : 0 < max 1 Y)).mpr (by linarith)
  linarith

theorem leaf_last {c X Y : ℝ} (hx : 0 ≤ X) (_hy : 0 ≤ Y) :
    (1+2*c) * min X Y - min X 1 ≤ last c X Y := by
  have hm : 1 ≤ max 1 Y := le_max_left _ _
  have hh : min X Y / max 1 Y ≤ min X 1 := by
    apply le_min
    · exact (div_le_iff₀ (by linarith : 0 < max 1 Y)).mpr
        (by nlinarith [min_le_left X Y])
    · exact (div_le_iff₀ (by linarith : 0 < max 1 Y)).mpr
        (by linarith [min_le_right X Y, le_max_right (1 : ℝ) Y])
  unfold last
  rw [← mul_one_div (min X Y) (max 1 Y)] at hh
  nlinarith only [hh]

theorem zero {x y a b : ℝ} (g : Game 0 x y a b) :
    a = min y x ∧ b = min y 1 := by
  cases g
  exact ⟨rfl, rfl⟩

theorem one {x y a b c : ℝ} (g : Game 1 x y a b) (hc : 0 ≤ c) :
    (1+2*c)*a - b ≤ last c x y := by
  cases g with
  | @node n x y μ z a b hx hy hm step =>
    have hh : ∀ i ∈ μ.supp, (1+2*c)*a i-b i ≤ last c (z i) y := by
      intro i hi
      have gi := step i hi
      rw [gi.zero.1, gi.zero.2]
      exact leaf_last gi.pos.2 gi.pos.1
    let k := 1+2*c-1/max 1 y
    have hk : 0 ≤ k := last_factor_nonneg hc
    rcases le_total x y with h|h
    · have hl : (1+2*c)*μ.avg a - μ.avg b ≤ 0 + k * μ.avg z := by
        apply Law.lin
        intro i hi
        apply (hh i hi).trans
        unfold last
        rw [zero_add, mul_comm k]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) hk
      unfold last
      rw [min_eq_left h, mul_comm x]
      simpa only [zero_add] using hl.trans (by
        rw [zero_add]
        exact mul_le_mul_of_nonneg_left hm hk)
    · have hl : (1+2*c)*μ.avg a - μ.avg b ≤ y*k + 0 * μ.avg z := by
        apply Law.lin
        intro i hi
        apply (hh i hi).trans
        unfold last
        rw [zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) hk
      unfold last
      rw [min_eq_right h]
      simpa only [zero_mul, add_zero] using hl

theorem two {a b r : ℝ} (g : Game 2 1 1 a b) (hr : 1/2 ≤ r) :
    (2*r)*a - b ≤ r^2 := by
  cases g with
  | node μ z a b hx hy hm step =>
    have hl : (2*r)*μ.avg a - μ.avg b ≤ 0 + r^2 * μ.avg z := by
      apply Law.lin
      intro i hi
      have h := (step i hi).one (c := r-1/2) (by linarith)
      rw [show 1 + 2 * (r-1/2) = 2*r by ring] at h
      apply h.trans
      have hz := (step i hi).pos.2
      unfold last
      rw [show 1 + 2 * (r-1/2) = 2*r by ring, zero_add]
      rcases le_total (z i) 1 with h1|h1
      · rw [min_eq_right h1, max_eq_left h1, div_one]
        nlinarith only [mul_nonneg hz (sq_nonneg (r-1))]
      · rw [min_eq_left h1, max_eq_right h1, one_mul]
        have hz' : 0 < z i := by linarith
        field_simp
        nlinarith only [sq_nonneg (r*z i-1)]
    nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg r)]

end Game

theorem high_branch {d : ℕ} {v V : ℝ} (h : Achieves d v V) (hv : 1/2 ≤ v) :
    V ≤ 2*v-v^2 := by
  unfold Achieves at h
  have hv' := h.overlaps.1
  have h' := h.large (l := 2*(1-v)) (by linarith) (by linarith)
  nlinarith

theorem two_branch {v V : ℝ} (h : Achieves 2 v V) : V ≤ 2*v-v^2 := by
  rcases le_total (1/2) v with hv|hv
  · exact high_branch h hv
  · unfold Achieves at h
    have h' := h.two (r := 1-v) (by linarith)
    nlinarith

end
end Sharp

namespace Sharp
noncomputable section
open Set

def UnitSeg (t : ℝ) := 0 ≤ t ∧ t ≤ 1

theorem exists_root {k : ℕ} (hk : k ≠ 0) {t : ℝ} (ht : UnitSeg t) :
    ∃ r : ℝ, UnitSeg r ∧ r^k = t := by
  have hc : Continuous (fun x : ℝ => x^k) := continuous_id.pow k
  have hh : t ∈ Icc ((0:ℝ)^k) ((1:ℝ)^k) := by
    simpa [zero_pow hk, UnitSeg] using ht
  exact intermediate_value_Icc (show (0:ℝ) ≤ 1 by exact zero_le_one) hc.continuousOn hh

def extRoot (k : ℕ) (t : ℝ) : ℝ := by
  classical
  exact if h : k ≠ 0 ∧ UnitSeg t then Classical.choose (exists_root h.1 h.2) else t

theorem extRoot_good {k : ℕ} (hk : k ≠ 0) {t : ℝ} (ht : UnitSeg t) :
    UnitSeg (extRoot k t) ∧ extRoot k t ^ k = t := by
  unfold extRoot
  rw [dite_eq_left (show k ≠ 0 ∧ UnitSeg t from ⟨hk,ht⟩)]
  exact Classical.choose_spec (exists_root hk ht)

theorem extRoot_out {k : ℕ} {t : ℝ} (ht : ¬ UnitSeg t) :
    extRoot k t = t := by
  unfold extRoot
  rw [dite_eq_right (fun h => ht h.2)]

theorem extRoot_zero (t : ℝ) : extRoot 0 t = t := by
  unfold extRoot
  rw [dite_eq_right (fun h => h.1 rfl)]

theorem extRoot_mono (k : ℕ) : Monotone (extRoot k) := by
  intro x y h
  by_cases hk : k = 0
  · simp [hk, extRoot_zero, h]
  by_cases hx : UnitSeg x
  · have hxx := extRoot_good hk hx
    by_cases hy : UnitSeg y
    · have hyy := extRoot_good hk hy
      exact le_of_pow_le_pow_left₀ hk hyy.1.1 (by rw [hxx.2, hyy.2]; exact h)
    · rw [extRoot_out hy]
      have h' : 1 ≤ y := le_of_not_gt fun g => hy ⟨hx.1.trans h, g.le⟩
      exact hxx.1.2.trans h'
  · rw [extRoot_out hx]
    by_cases hy : UnitSeg y
    · have h' : x ≤ 0 := le_of_not_gt fun g => hx ⟨g.le, h.trans hy.2⟩
      exact h'.trans (extRoot_good hk hy).1.1
    · rwa [extRoot_out hy]

theorem extRoot_pow {k : ℕ} (hk : k ≠ 0) {r : ℝ} (hr : UnitSeg r) :
    extRoot k (r^k) = r := by
  have hs : UnitSeg (r^k) := ⟨pow_nonneg hr.1 k, pow_le_one₀ hr.1 hr.2⟩
  have hu := extRoot_good hk hs
  exact le_antisymm (le_of_pow_le_pow_left₀ hk hr.1 hu.2.le)
    (le_of_pow_le_pow_left₀ hk hu.1.1 hu.2.ge)

theorem extRoot_surj (k : ℕ) : Function.Surjective (extRoot k) := by
  intro r
  by_cases hk : k = 0
  · exact ⟨r, hk ▸ extRoot_zero r⟩
  by_cases hr : UnitSeg r
  · exact ⟨r^k, extRoot_pow hk hr⟩
  · exact ⟨r, extRoot_out hr⟩

def root (k : ℕ) (t : ℝ) := extRoot k (max 0 t)

theorem root_cont (k : ℕ) : Continuous (root k) :=
  ((extRoot_mono k).continuous_of_surjective (extRoot_surj k)).comp
    (continuous_const.max continuous_id)

theorem root_zero (k : ℕ) : root k 0 = 0 := by
  unfold root
  rw [max_self]
  by_cases hk : k = 0
  · exact hk ▸ extRoot_zero 0
  · simpa [zero_pow hk] using extRoot_pow hk (r := 0) ⟨le_rfl, zero_le_one⟩

theorem root_one (k : ℕ) : root k 1 = 1 := by
  unfold root
  rw [max_eq_right zero_le_one]
  by_cases hk : k = 0
  · exact hk ▸ extRoot_zero 1
  · simpa using extRoot_pow hk (r := 1) ⟨zero_le_one, le_rfl⟩

theorem root_mono (k : ℕ) : Monotone (root k) :=
  fun _ _ h => extRoot_mono k (max_le_max le_rfl h)

theorem root_nonneg (k : ℕ) (t : ℝ) : 0 ≤ root k t := by
  rw [← root_zero k]
  exact extRoot_mono k (by rw [max_self]; exact le_max_left _ _)

theorem root_unit (k : ℕ) {t : ℝ} (ht : UnitSeg t) : UnitSeg (root k t) :=
  ⟨root_nonneg _ _, (root_mono k ht.2).trans_eq (root_one k)⟩

theorem pow_root {k : ℕ} (hk : k ≠ 0) {t : ℝ} (ht : UnitSeg t) :
    (root k t)^k = t := by
  unfold root
  rw [max_eq_right ht.1]
  exact (extRoot_good hk ht).2

theorem root_pow {k : ℕ} (hk : k ≠ 0) {r : ℝ} (hr : UnitSeg r) :
    root k (r^k) = r := by
  unfold root
  rw [max_eq_right (pow_nonneg hr.1 k)]
  exact extRoot_pow hk hr

theorem root_pos {k : ℕ} (hk : k ≠ 0) {t : ℝ} (ht : UnitSeg t) (h : 0 < t) :
    0 < root k t := by
  apply lt_of_le_of_ne (root_nonneg k t)
  intro he
  have hp := pow_root hk ht
  rw [← he, zero_pow hk] at hp
  exact h.ne hp

theorem root_lt_one {k : ℕ} (hk : k ≠ 0) {t : ℝ} (ht : UnitSeg t) (h : t < 1) :
    root k t < 1 := by
  apply lt_of_le_of_ne (root_unit k ht).2
  intro he
  have hp := pow_root hk ht
  rw [he, one_pow] at hp
  exact h.ne hp.symm

def T (k : ℕ) (t : ℝ) := (k : ℝ)*(1-root k t)/(2*(1+root k t))

def P (k : ℕ) (t : ℝ) := root k t / (1 + root k t)^2

def D (k : ℕ) (c t z : ℝ) := (t+z)/4 + (t-z)*(T k t - c)

theorem T_cont (k : ℕ) : Continuous (T k) := by
  unfold T
  exact (continuous_const.mul (continuous_const.sub (root_cont k))).div
    (continuous_const.mul (continuous_const.add (root_cont k)))
    (fun x => by have := root_nonneg k x; positivity)

theorem P_cont (k : ℕ) : Continuous (P k) := by
  unfold P
  exact (root_cont k).div ((continuous_const.add (root_cont k)).pow 2)
    (fun x => by have := root_nonneg k x; positivity)

theorem P_bound (k : ℕ) (t : ℝ) : P k t ≤ 1/4 := by
  unfold P
  have := root_nonneg k t
  apply (div_le_iff₀ (by positivity : 0 < (1 + root k t)^2)).mpr
  nlinarith [sq_nonneg (1-root k t)]

theorem T_pos (k : ℕ) {t : ℝ} (ht : UnitSeg t) : 0 ≤ T k t := by
  unfold T
  have hr := root_unit k ht
  have h0 := hr.1
  have h1 := sub_nonneg.mpr hr.2
  positivity

theorem T_pow {k : ℕ} (hk : k ≠ 0) {r : ℝ} (hr : UnitSeg r) :
    T k (r^k) = (k:ℝ)*(1-r)/(2*(1+r)) := by
  unfold T
  rw [root_pow hk hr]

theorem T_zero (t : ℝ) : T 0 t = 0 := by simp [T]
theorem T_at_one (k : ℕ) : T k 1 = 0 := by simp [T, root_one]
theorem T_one {t : ℝ} (ht : 0 ≤ t) : T 1 t = (1-t)/(2*(1+t)) := by
  have h : root 1 t = t := by
    unfold root
    rw [max_eq_right ht]
    by_cases hs : UnitSeg t
    · simpa using extRoot_pow (k := 1) one_ne_zero hs
    · exact extRoot_out hs
  simp [T, h]

theorem D_diag (k : ℕ) (c x : ℝ) : D k c x x = x/2 := by unfold D; ring
theorem D_anti (k : ℕ) (c x : ℝ) : D k c x (-x) = 2*x*(T k x-c) := by unfold D; ring

end
end Sharp

namespace Sharp
noncomputable section

theorem pow_diff_upper {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (k : ℕ) :
    (v^k-u^k)*(v+u) ≤ k*(v-u)*(v^k+u^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, Nat.cast_succ]
    have ha := mul_le_mul_of_nonneg_left ih (show 0 ≤ v+u by linarith)
    have hb : 0 ≤ ((k:ℝ)+1)*(v-u)^2*(v^k-u^k) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ hu h k))
    linarith only [ha,hb]

theorem pow_diff_lower {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (k : ℕ) :
    k*(v^2-u^2)*(v^k*u^k) ≤ u*v*((v^k)^2-(u^k)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hv := hu.trans h
    have ha := mul_le_mul_of_nonneg_left ih (mul_nonneg hu hv)
    have hb := mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hu hv) (sub_nonneg.mpr h))
        (sub_nonneg.mpr (pow_le_pow_left₀ hu h k)))
      (sub_nonneg.mpr (pow_le_pow_left₀ hu h (k+1)))
    simp only [pow_succ, Nat.cast_succ] at hb ⊢
    linarith only [ha,hb]

theorem T_sub (k : ℕ) (t s : ℝ) :
    T k t - T k s =
      k * (root k s-root k t)/((1+root k t)*(1+root k s)) := by
  have h := root_nonneg k s
  have h' := root_nonneg k t
  unfold T
  field_simp
  ring

theorem T_anti (k : ℕ) {t s : ℝ} (hs : t ≤ s) : T k s ≤ T k t := by
  rw [← sub_nonneg, T_sub]
  have h := root_nonneg k s
  have h' := root_nonneg k t
  have hh := sub_nonneg.mpr (root_mono k hs)
  positivity

theorem T_right {k : ℕ} (hk : k ≠ 0) {t s : ℝ} (ht : UnitSeg t)
    (hs : UnitSeg s) (h : t ≤ s) :
    2 * P k t * (s-t) ≤ (s+t)*(T k t - T k s) := by
  let r := root k t
  let v := root k s
  have hr : 0 ≤ r := (root_unit k ht).1
  have h1 : r ≤ 1 := (root_unit k ht).2
  have hrv : r ≤ v := root_mono k h
  have hv := hr.trans hrv
  have hp := pow_diff_upper hr hrv k
  rw [show r^k = t from pow_root hk ht, show v^k = s from pow_root hk hs] at hp
  have hq : 2*r*(1+v) ≤ (v+r)*(1+r) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrv) (sub_nonneg.mpr h1)]
  have ha := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h)
  have hb := mul_le_mul_of_nonneg_right hp (show 0 ≤ 1+r by linarith)
  rw [T_sub]
  unfold P
  change 2*(r/(1+r)^2)*(s-t) ≤ (s+t)*(k*(v-r)/((1+r)*(1+v)))
  field_simp
  linarith only [ha,hb]

theorem T_left_strict {k : ℕ} (hk : k ≠ 0) {t s : ℝ} (ht : UnitSeg t)
    (hs : UnitSeg s) (h : s < t) :
    2*t*s*(T k s - T k t) < (t+s)*P k t*(t-s) := by
  let r := root k t
  let v := root k s
  have ht0 := hs.1.trans_lt h
  have hr : 0 < r := root_pos hk ht ht0
  have h1 : r ≤ 1 := (root_unit k ht).2
  have hv : 0 ≤ v := (root_unit k hs).1
  have hvr : v < r := by
    apply lt_of_not_ge
    intro h'
    have he := pow_le_pow_left₀ hr.le h' k
    rw [show r^k = t from pow_root hk ht, show v^k = s from pow_root hk hs] at he
    exact h.not_ge he
  rcases eq_or_lt_of_le hs.1 with hs0|hs0
  · subst s
    rw [mul_zero, zero_mul, add_zero, sub_zero]
    have hpr : 0 < P k t := by
      change 0 < r / (1+r)^2
      positivity
    positivity
  have hv' : 0 < v := root_pos hk hs hs0
  have hp := pow_diff_lower hv hvr.le k
  rw [show r^k = t from pow_root hk ht, show v^k = s from pow_root hk hs] at hp
  have hq : 2*v*(1+r) < (r+v)*(1+v) := by
    nlinarith only [mul_pos (sub_pos.mpr hvr) (sub_pos.mpr (hvr.trans_le h1))]
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hd := sub_pos.mpr hvr
  have ha := mul_lt_mul_of_pos_right hq (show 0 < (k:ℝ)*(r-v)*t*s by positivity)
  have hb := mul_le_mul_of_nonneg_right hp (show 0 ≤ 1+v by positivity)
  rw [T_sub]
  unfold P
  change 2*t*s*(k*(r-v)/((1+v)*(1+r))) < (t+s)*(r/(1+r)^2)*(t-s)
  field_simp
  apply lt_of_mul_lt_mul_right _ hv'.le
  linarith only [ha,hb]

theorem T_boundary (k : ℕ) {t : ℝ} (ht : UnitSeg t) :
    8*t*T k t ≤ 1-t^2 := by
  by_cases hk : k = 0
  · rw [hk, T_zero, mul_zero]
    exact sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  rcases eq_or_lt_of_le ht.1 with ht0|ht0
  · subst t; simp
  let r := root k t
  have hr : 0 < r := root_pos hk ht ht0
  have h1 : r ≤ 1 := (root_unit k ht).2
  have hp := pow_diff_lower hr.le h1 k
  rw [show r^k = t from pow_root hk ht] at hp
  simp only [one_pow, one_mul, mul_one] at hp
  have ha := mul_nonneg
    (show 0 ≤ (k:ℝ)*t*(1-r) from mul_nonneg
      (mul_nonneg (Nat.cast_nonneg k) ht.1) (sub_nonneg.mpr h1))
    (sq_nonneg (1-r))
  have hb := mul_le_mul_of_nonneg_right hp (show 0 ≤ 1+r by positivity)
  change 8*t*((k:ℝ)*(1-r)/(2*(1+r))) ≤ 1-t^2
  field_simp
  apply le_of_mul_le_mul_left _ hr
  linarith only [ha,hb]

end
end Sharp

namespace Sharp
noncomputable section

def slope (k : ℕ) (c t z : ℝ) := 1/4 + (T k t - c) - (1-z/t)*P k t

theorem D_left {k : ℕ} {c t s z : ℝ} (hk : k ≠ 0)
    (ht : UnitSeg t) (hs : UnitSeg s) (h : s < t) (hz : |z| ≤ s) :
    D k c s z < D k c t z + slope k c t z * (s-t) := by
  have ht0 := hs.1.trans_lt h
  have hss := add_pos_of_pos_of_nonneg ht0 hs.1
  have hzz := abs_le.mp hz
  have hh : (s-z)*(t+s) ≤ 2*s*(t-z) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ s+z by linarith)]
  have hd := sub_nonneg.mpr (T_anti k h.le)
  have ha := mul_le_mul_of_nonneg_right hh (mul_nonneg ht.1 hd)
  have hb := mul_lt_mul_of_pos_right (T_left_strict hk ht hs h)
    (sub_pos.mpr (hzz.2.trans_lt h))
  unfold D slope
  field_simp
  apply lt_of_mul_lt_mul_right _ hss.le
  linarith only [ha,hb]

theorem D_right {k : ℕ} {c t s z : ℝ} (hk : k ≠ 0)
    (ht : UnitSeg t) (ht0 : 0 < t) (hs : UnitSeg s) (h : t ≤ s) (hz : |z| ≤ t) :
    D k c s z ≤ D k c t z + slope k c t z * (s-t) := by
  have hzz := abs_le.mp hz
  have hh : (t-z)*(s+t) ≤ 2*t*(s-z) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t+z by linarith)]
  have ha := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (T_anti k h))
  have hb := mul_le_mul_of_nonneg_right (T_right hk ht hs h) (sub_nonneg.mpr hzz.2)
  unfold D slope
  field_simp
  linarith only [ha,hb]

theorem D_tangent {k : ℕ} {c t s z : ℝ} (hk : k ≠ 0)
    (ht : UnitSeg t) (ht0 : 0 < t) (hs : UnitSeg s) (hz : |z| ≤ t) (hz' : |z| ≤ s) :
    D k c s z ≤ D k c t z + slope k c t z * (s-t) := by
  rcases lt_or_ge s t with h|h
  · exact (D_left hk ht hs h hz').le
  · exact D_right hk ht ht0 hs h hz

theorem mix_between {p a b lo hi : ℝ} (hp : UnitSeg p)
    (ha : lo ≤ a) (hb : lo ≤ b) (ha' : a ≤ hi) (hb' : b ≤ hi) :
    lo ≤ mix p a b ∧ mix p a b ≤ hi :=
  ⟨(mix_same p lo).symm.le.trans (mix_le hp.1 hp.2 ha hb),
   (mix_le hp.1 hp.2 ha' hb').trans_eq (mix_same p hi)⟩

theorem D_mix (k : ℕ) (c z : ℝ) {a b p : ℝ} (hp : UnitSeg p)
    (ha : |z| ≤ a) (hb : |z| ≤ b) (ha' : a ≤ 1) (hb' : b ≤ 1) :
    mix p (D k c a z) (D k c b z) ≤ D k c (mix p a b) z := by
  by_cases hk : k = 0
  · rw [hk]
    simp only [D, T_zero, mix]
    exact le_of_eq (by ring)
  let t := mix p a b
  have ht := mix_between hp ha hb ha' hb'
  have ht' : UnitSeg t := ⟨(abs_nonneg _).trans ht.1, ht.2⟩
  have ha0 := (abs_nonneg _).trans ha
  have hb0 := (abs_nonneg _).trans hb
  rcases eq_or_lt_of_le hp.1 with h0|h0
  · rw [← h0]; simp
  rcases eq_or_lt_of_le hp.2 with h1|h1
  · rw [h1]; simp
  rcases eq_or_lt_of_le ht'.1 with h|h
  · have ht0 : p*a + (1-p)*b = 0 := h.symm
    have hh := sub_pos.mpr h1
    have hha := mul_nonneg h0.le ha0
    have hhb := mul_nonneg hh.le hb0
    have ea := (mul_eq_zero.mp (show p*a = 0 by linarith)).resolve_left h0.ne'
    have eb := (mul_eq_zero.mp (show (1-p)*b = 0 by linarith)).resolve_left hh.ne'
    rw [ea,eb]; simp
  have hA := D_tangent (c := c) hk ht' h ⟨ha0,ha'⟩ ht.1 ha
  have hB := D_tangent (c := c) hk ht' h ⟨hb0,hb'⟩ ht.1 hb
  apply (mix_le hp.1 hp.2 hA hB).trans_eq
  change mix p _ _ = D k c t z
  have htEq : p*(a-t)+(1-p)*(b-t) = 0 := by unfold t mix; ring
  unfold mix
  linarith only [congrArg (fun x => slope k c t z * x) htEq]

theorem D_second_mix (k : ℕ) (c t p a b : ℝ) :
    mix p (D k c t a) (D k c t b) = D k c t (mix p a b) := by
  unfold D mix; ring

theorem D_increase {k j : ℕ} {c t z : ℝ}
    (hkj : T k t ≤ T j t) (hz : z ≤ t) : D k c t z ≤ D j c t z := by
  unfold D
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hz))

end
end Sharp

namespace Sharp
noncomputable section

def far (k : ℕ) (t : ℝ) := root (k+1) t ^ k

theorem far_mul (k : ℕ) {t : ℝ} (ht : UnitSeg t) :
    far k t * root (k+1) t = t := by
  rw [far, ← pow_succ, pow_root (Nat.succ_ne_zero k) ht]

theorem far_unit (k : ℕ) {t : ℝ} (ht : UnitSeg t) : UnitSeg (far k t) :=
  let h := root_unit (k+1) ht
  ⟨pow_nonneg h.1 k, pow_le_one₀ h.1 h.2⟩

theorem le_far (k : ℕ) {t : ℝ} (ht : UnitSeg t) : t ≤ far k t := by
  calc
    t = far k t * root (k+1) t := (far_mul k ht).symm
    _ ≤ far k t * 1 := mul_le_mul_of_nonneg_left (root_unit _ ht).2 (far_unit _ ht).1
    _ = _ := mul_one _

theorem lt_far (k : ℕ) {t : ℝ} (ht : UnitSeg t) (h0 : 0 < t) (h1 : t < 1) :
    t < far k t := by
  calc
    t = far k t * root (k+1) t := (far_mul k ht).symm
    _ < far k t * 1 := mul_lt_mul_of_pos_left
        (root_lt_one (Nat.succ_ne_zero k) ht h1) (h0.trans_le (le_far _ ht))
    _ = _ := mul_one _

theorem T_step (k : ℕ) {t : ℝ} (ht : UnitSeg t) :
    T (k+1) t = T k (far k t) + (1-root (k+1) t)/(2*(1+root (k+1) t)) := by
  by_cases hk : k = 0
  · simp [hk, T]
  rw [far, T_pow hk (root_unit _ ht)]
  unfold T
  rw [Nat.cast_succ]
  ring

theorem contact (k : ℕ) (c : ℝ) {t : ℝ} (ht : UnitSeg t) :
    D k c (far k t) (-t) = D (k+1) c t (-(far k t)) := by
  unfold D
  rw [T_step k ht]
  have hn := root_nonneg (k+1) t
  field_simp
  linarith only [far_mul k ht]

theorem contact_slope {k : ℕ} (hk : k ≠ 0) (c : ℝ) {t : ℝ} (ht : UnitSeg t)
    (ht' : 0 < t) :
    slope k c (far k t) (-t) = -1/4 + (T (k+1) t - c) := by
  unfold slope P
  rw [show root k (far k t) = root (k+1) t from root_pow hk (root_unit _ ht), T_step k ht]
  have hf := ht'.trans_le (le_far k ht)
  have hr := root_nonneg (k+1) t
  rw [neg_div, show t / far k t = root (k+1) t from
    (div_eq_iff hf.ne').mpr (by rw [mul_comm]; exact (far_mul k ht).symm)]
  field_simp
  ring

theorem contact_line {k : ℕ} (hk : k ≠ 0) (c b : ℝ) {t : ℝ} (ht : UnitSeg t)
    (ht' : 0 < t) :
    D k c (far k t) (-t) + slope k c (far k t) (-t) * (b - far k t)
      = D (k+1) c t (-b) := by
  rw [contact k c ht, contact_slope hk c ht ht']
  unfold D
  ring

theorem D_first_gap (c : ℝ) {b t : ℝ} (ht : 0 ≤ t) :
    D 1 c t (-b) - D 0 c b (-t) = t*(1-b)/(1+t) := by
  unfold D
  rw [T_one ht, T_zero]
  field_simp
  ring

theorem step_le (k : ℕ) (c : ℝ) {t b : ℝ} (ht : UnitSeg t) (hb : t ≤ b) (hb' : b ≤ 1) :
    D k c b (-t) ≤ D (k+1) c t (-b) := by
  by_cases hk : k = 0
  · rw [hk]
    exact sub_nonneg.mp (by
      rw [D_first_gap c ht.1]
      exact div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr hb')) (add_nonneg zero_le_one ht.1))
  rcases eq_or_lt_of_le ht.1 with h|h
  · rw [← h]
    have hA := T_anti k (ht.1.trans hb)
    have hB : T (k+1) 0 = T k 0 + 1/2 := by
      simp only [T, root_zero, Nat.cast_succ]
      ring
    unfold D
    rw [hB]
    linarith only [mul_le_mul_of_nonneg_left hA (ht.1.trans hb)]
  have hf := le_far k ht
  have hza : |-t| ≤ far k t := by rwa [abs_neg, abs_of_nonneg ht.1]
  have hzb : |-t| ≤ b := by rwa [abs_neg, abs_of_nonneg ht.1]
  exact (D_tangent hk (far_unit k ht) (h.trans_le hf) ⟨ht.1.trans hb,hb'⟩ hza hzb).trans_eq
    (contact_line hk c b ht h)

theorem anti_strict (k : ℕ) (c : ℝ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    D k c t (-t) < D (k+1) c t (-t) := by
  have ht : UnitSeg t := ⟨h0.le,h1.le⟩
  by_cases hk : k = 0
  · rw [hk]
    apply sub_pos.mp
    rw [D_first_gap c h0.le]
    exact div_pos (mul_pos h0 (sub_pos.mpr h1)) (by positivity)
  have hzf : |-t| ≤ t := by rw [abs_neg, abs_of_nonneg h0.le]
  exact (D_left hk (far_unit k ht) ht (lt_far k ht h0 h1) hzf).trans_eq
    (contact_line hk c t ht h0)

theorem T_next (k : ℕ) {t : ℝ} (ht : UnitSeg t) : T k t ≤ T (k+1) t := by
  rcases eq_or_lt_of_le ht.1 with h0|h0
  · rw [← h0]
    simp only [T, root_zero, Nat.cast_succ]
    linarith
  have h := step_le k 0 ht le_rfl ht.2
  rw [D_anti, D_anti] at h
  exact le_of_mul_le_mul_left (by simpa only [sub_zero] using h) (by positivity : 0 < 2*t)

theorem T_mono {i j : ℕ} {t : ℝ} (ht : UnitSeg t) (h : i ≤ j) :
    T i t ≤ T j t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (T_next _ ht)

theorem chord_upper (k : ℕ) (c : ℝ) {p t b : ℝ} (hp : UnitSeg p)
    (ht : UnitSeg t) (hb : t ≤ b) (hb' : b ≤ 1) :
    mix p (t/2) (D k c b (-t)) ≤ D (k+1) c t (mix p t (-b)) := by
  rw [← D_second_mix, D_diag]
  exact mix_le hp.1 hp.2 le_rfl (step_le k c ht hb hb')

theorem chord_eq (k : ℕ) (c p : ℝ) {t : ℝ} (ht : UnitSeg t) :
    mix p (t/2) (D k c (far k t) (-t)) = D (k+1) c t (mix p t (-(far k t))) := by
  rw [← D_second_mix, D_diag, contact k c ht]

theorem interp {a b t : ℝ} (hab : a < b) (hat : a ≤ t) (htb : t ≤ b) :
    ∃ p : ℝ, UnitSeg p ∧ mix p b a = t := by
  have hd := sub_pos.mpr hab
  refine ⟨(t-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr hat) hd.le,
    (div_le_iff₀ hd).mpr (by linarith)⟩, ?_⟩
  unfold mix
  field_simp
  ring

end
end Sharp

namespace Sharp
noncomputable section

def chord (i j : ℕ) (c y a b p : ℝ) : ℝ :=
  mix p (D i c a y) (D j c b (-y))

structure Cover (i j : ℕ) (c y h m : ℝ) : Prop where
  pos : ∀ a, |y| ≤ a → a ≤ 1 → D i c a y ≤ h + m*a
  neg : ∀ b, |y| ≤ b → b ≤ 1 → D j c b (-y) ≤ h + m*(-b)

def Bound (i j : ℕ) (c x y v : ℝ) : Prop :=
  ∀ a b p, |y| ≤ a → a ≤ 1 → |y| ≤ b → b ≤ 1 →
    UnitSeg p → mix p a (-b) = x → chord i j c y a b p ≤ v

theorem weak_interp {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    ∃ p : ℝ, UnitSeg p ∧ mix p b a = t := by
  rcases eq_or_lt_of_le (hat.trans htb) with he|hl
  · exact ⟨0, ⟨le_rfl,zero_le_one⟩, by rw [mix_right]; linarith⟩
  · exact interp hl hat htb

theorem mix_mirror (p a b : ℝ) : mix (1-p) b (-a) = -mix p a (-b) := by
  unfold mix
  ring

theorem unit_flip {p : ℝ} (h : UnitSeg p) : UnitSeg (1-p) :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem chord_mirror (i j : ℕ) (c y a b p : ℝ) :
    chord j i c (-y) b a (1-p) = chord i j c y a b p := by
  rw [chord, chord, neg_neg, mix_swap]

theorem Cover.mirror {i j : ℕ} {c y h m : ℝ} (H : Cover i j c y h m) :
    Cover j i c (-y) h (-m) := by
  constructor
  · intro a ha ha'
    rw [abs_neg] at ha
    simpa only [neg_mul, mul_neg] using H.neg a ha ha'
  · intro b hb hb'
    rw [abs_neg] at hb
    simpa only [neg_neg, neg_mul_neg] using H.pos b hb hb'

theorem Bound.mirror {i j : ℕ} {c x y v : ℝ} (H : Bound i j c x y v) :
    Bound j i c (-x) (-y) v := by
  intro a b p ha ha' hb hb' hp he
  rw [abs_neg] at ha hb
  have he' : mix (1-p) b (-a) = x := by rw [mix_mirror, he, neg_neg]
  have hh := H b a (1-p) hb hb' ha ha' (unit_flip hp) he'
  rw [← neg_neg y, chord_mirror] at hh
  exact hh

theorem Cover.bound {i j : ℕ} {c y h m : ℝ} (H : Cover i j c y h m) (x : ℝ) :
    Bound i j c x y (h+m*x) := by
  intro a b p ha ha' hb hb' hp he
  apply (mix_le hp.1 hp.2 (H.pos _ ha ha') (H.neg _ hb hb')).trans_eq
  rw [mix_affine, he]

theorem Bound.weaken {i j : ℕ} {c x y v w : ℝ} (H : Bound i j c x y v)
    (h : v ≤ w) : Bound i j c x y w :=
  fun a b p ha ha' hb hb' hp he => (H a b p ha ha' hb hb' hp he).trans h

theorem Bound.pos {i j : ℕ} {c x y v : ℝ} (H : Bound i j c x y v)
    (hx : |y| ≤ x) (hx' : x ≤ 1) : D i c x y ≤ v := by
  simpa [chord] using H x x 1 hx hx' hx hx' ⟨zero_le_one, le_rfl⟩ (mix_left _ _)

theorem Bound.neg {i j : ℕ} {c x y v : ℝ} (H : Bound i j c (-x) y v)
    (hx : |y| ≤ x) (hx' : x ≤ 1) : D j c x (-y) ≤ v := by
  simpa [chord] using H x x 0 hx hx' hx hx' ⟨le_rfl, zero_le_one⟩ (mix_right _ _)

theorem Bound.inner_pos {i j : ℕ} {c x t v : ℝ} (H : Bound i j c x t v)
    (ht : UnitSeg t) (hx : |x| ≤ t) :
    D (j+1) c t x ≤ v := by
  have hx' := abs_le.mp hx
  have hf := le_far j ht
  obtain ⟨p,hp,he⟩ := weak_interp ((neg_le_neg hf).trans hx'.1) hx'.2
  have hh := H t (far j t) p (by rw [abs_of_nonneg ht.1]) ht.2
    (by rw [abs_of_nonneg ht.1]; exact hf) (far_unit _ ht).2 hp he
  rwa [chord, D_diag, chord_eq j c p ht, he] at hh

theorem Cover.inner_pos {i j : ℕ} {c t h m x : ℝ} (H : Cover i j c t h m)
    (ht : UnitSeg t) (hx : |x| ≤ t) : D (j+1) c t x ≤ h+m*x :=
  (H.bound x).inner_pos ht hx

theorem Cover.inner_neg {i j : ℕ} {c t h m x : ℝ} (H : Cover i j c (-t) h m)
    (ht : UnitSeg t) (hx : |x| ≤ t) : D (i+1) c t (-x) ≤ h+m*x := by
  have hh := H.mirror
  rw [neg_neg] at hh
  simpa only [neg_mul_neg] using hh.inner_pos ht
    (show |-x| ≤ t by rwa [abs_neg])

theorem Cover.no_anti {i j : ℕ} {c t h m : ℝ} (H : Cover i j c t h m)
    (h0 : 0 < t) (h1 : t < 1) : D j c t (-t) < h+m*(-t) :=
  (anti_strict j c h0 h1).trans_le
    (H.inner_pos ⟨h0.le,h1.le⟩ (by rw [abs_neg, abs_of_pos h0]))

theorem tail_cover (i j : ℕ) {c y : ℝ} (hc : 0 ≤ c) (hy : |y| ≤ 1) :
    Cover i j c y (D i c 1 y - (y/4-c)) (y/4-c) := by
  constructor
  · intro a ha ha'
    by_cases hi : i = 0
    · simp only [hi, D, T_zero]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha')
        (sub_nonneg.mpr ((le_abs_self y).trans hy))]
    have h := D_tangent (k := i) (c := c) hi ⟨zero_le_one,le_rfl⟩ zero_lt_one
      ⟨(abs_nonneg _).trans ha,ha'⟩ hy ha
    have he : slope i c 1 y = y/4-c := by
      simp only [slope, T_at_one, P, root_one]
      ring
    rw [he] at h
    linarith
  · intro b hb hb'
    have hb0 := (abs_nonneg y).trans hb
    have hz := abs_le.mp hb
    have hc' := mul_nonneg hc (show 0 ≤ b+y by linarith)
    simp only [D, T_at_one]
    rcases eq_or_lt_of_le hb0 with h0|h0
    · have hy0 : y = 0 := by linarith
      rw [← h0, hy0]
      linarith
    have hh := mul_le_mul_of_nonneg_left (T_boundary j ⟨hb0,hb'⟩)
      (show 0 ≤ b+y by linarith)
    have he : 0 ≤ (1-b)^2 * (b-y) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.2)
    have hh' : (b+y)*T j b ≤ (1+y)*(1-b)/4 := by
      apply le_of_mul_le_mul_left _ h0
      linarith only [hh, he]
    linarith

end
end Sharp

namespace Sharp
noncomputable section

inductive Raw (i j : ℕ) (c y : ℝ) : ℝ → ℝ → Prop
| pos {a : ℝ} (h : |y| ≤ a) (h' : a ≤ 1) : Raw i j c y a (D i c a y)
| neg {b : ℝ} (h : |y| ≤ b) (h' : b ≤ 1) : Raw i j c y (-b) (D j c b (-y))

theorem Bound.point {i j : ℕ} {c x y v u : ℝ} (H : Bound i j c x y v)
    (hr : Raw i j c y x u) : u ≤ v := by
  cases hr with
  | pos hx hx' => exact H.pos hx hx'
  | neg hx hx' => exact H.neg hx hx'

theorem Bound.pair {i j : ℕ} {c x y v p t u r w : ℝ} (H : Bound i j c x y v)
    (ht : Raw i j c y t u) (hr : Raw i j c y r w) (hp : UnitSeg p)
    (hx : mix p t r = x) : mix p u w ≤ v := by
  cases ht with
  | @pos a ha ha' =>
    cases hr with
    | @pos b hb hb' =>
      rw [← hx] at H
      have hs := mix_between hp ha hb ha' hb'
      exact (D_mix i c y hp ha hb ha' hb').trans (H.pos hs.1 hs.2)
    | @neg b hb hb' => exact H t b p ha ha' hb hb' hp hx
  | @neg a ha ha' =>
    cases hr with
    | @pos b hb hb' =>
      rw [← mix_swap]
      exact H r a (1-p) hb hb' ha ha' (unit_flip hp) (by rw [mix_swap]; exact hx)
    | @neg b hb hb' =>
      rw [show x = -mix p a b by rw [← hx]; unfold mix; ring] at H
      have hs := mix_between hp ha hb ha' hb'
      exact (D_mix j c (-y) hp (by rwa [abs_neg]) (by rwa [abs_neg]) ha' hb').trans
        (H.neg hs.1 hs.2)

theorem Bound.secant {i j : ℕ} {c x y v l u r w : ℝ} (H : Bound i j c x y v)
    (hl : Raw i j c y l u) (hr : Raw i j c y r w) (hl' : l < x) (hr' : x < r) :
    (w-v)/(r-x) ≤ (v-u)/(x-l) := by
  have hd := sub_pos.mpr (hl'.trans hr')
  have hp : UnitSeg ((x-l)/(r-l)) :=
    ⟨div_nonneg (sub_nonneg.mpr hl'.le) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
  have h := H.pair hr hl hp (by unfold mix; field_simp; ring)
  unfold mix at h
  field_simp at h
  rw [div_le_div_iff₀ (sub_pos.mpr hr') (sub_pos.mpr hl')]
  linarith only [h]

theorem Bound.separate {i j : ℕ} {c x y v : ℝ} (H : Bound i j c x y v)
    (hx : -1 < x) (hx' : x < 1) (hy : |y| ≤ 1) :
    ∃ h m, Cover i j c y h m ∧ h + m*x = v := by
  let S := {s : ℝ | ∃ r w, Raw i j c y r w ∧ x < r ∧ s = (w-v)/(r-x)}
  have hn : S.Nonempty := ⟨_, 1, _, Raw.pos hy le_rfl, hx', rfl⟩
  have hb : BddAbove S := by
    rw [bddAbove_def]
    refine ⟨(v - D j c 1 (-y))/(x - (-1)), ?_⟩
    rintro _ ⟨r,w,hr,hr',rfl⟩
    exact H.secant (Raw.neg hy le_rfl) hr hx hr'
  let m := sSup S
  have hs : ∀ t u, Raw i j c y t u → u ≤ v-m*x + m*t := by
    intro t u hr
    rcases lt_trichotomy t x with ht|ht|ht
    · have hm : m ≤ (v-u)/(x-t) := by
        apply csSup_le hn
        rintro _ ⟨r,w,hr',hr'',rfl⟩
        exact H.secant hr hr' ht hr''
      have he := (le_div_iff₀ (sub_pos.mpr ht)).mp hm
      linarith
    · subst t
      linarith only [H.point hr]
    · have hm : (u-v)/(t-x) ≤ m := le_csSup hb ⟨t,u,hr,ht,rfl⟩
      have he := (div_le_iff₀ (sub_pos.mpr ht)).mp hm
      linarith
  exact ⟨v-m*x,m,
    ⟨fun _ ha ha' => hs _ _ (Raw.pos ha ha'), fun _ hb hb' => hs _ _ (Raw.neg hb hb')⟩,
    by ring⟩

theorem Bound.support {i j : ℕ} {c x y v : ℝ} (H : Bound i j c x y v)
    (hc : 0 ≤ c) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ∃ h m, Cover i j c y h m ∧ h + m*x ≤ v ∧ y/4-c ≤ m := by
  have hh := abs_le.mp hx
  rcases eq_or_lt_of_le hh.1 with he|hl
  · subst x
    have h := (tail_cover j i hc (show |-y| ≤ 1 by rwa [abs_neg])).mirror
    rw [neg_neg] at h
    exact ⟨_,_,h,by linarith only [H.neg hy le_rfl],by linarith⟩
  rcases eq_or_lt_of_le hh.2 with he|hr
  · subst x
    exact ⟨_,_,tail_cover i j hc hy,by linarith only [H.pos hy le_rfl],le_rfl⟩
  obtain ⟨h,m,hs,he⟩ := H.separate hl hr hy
  rcases le_total (y/4-c) m with hm|hm
  · exact ⟨h,m,hs,he.le,hm⟩
  · refine ⟨_,_,tail_cover i j hc hy,?_,le_rfl⟩
    linarith only [he,hs.pos 1 hy le_rfl,
      mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hr.le)]

end
end Sharp

namespace Sharp
noncomputable section
open Set

abbrev Quad := ℝ × ℝ × ℝ × ℝ

def Feasible (y x a b p : ℝ) : Prop :=
  |x| ≤ a ∧ a ≤ 1 ∧ |x| ≤ b ∧ b ≤ 1 ∧ UnitSeg p ∧ mix p a (-b) = y

def candidates (y : ℝ) : Set Quad :=
  {u | Feasible y u.1 u.2.1 u.2.2.1 u.2.2.2}

def score (i j : ℕ) (c h m x a b p : ℝ) :=
  chord i j c x a b p - (h + m*x)

def scoreQ (i j : ℕ) (c h m : ℝ) (u : Quad) :=
  score i j c h m u.1 u.2.1 u.2.2.1 u.2.2.2

theorem cont_mix {X : Type} [TopologicalSpace X] {p a b : X → ℝ}
    (hp : Continuous p) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t => mix (p t) (a t) (b t) :=
  (hp.mul ha).add ((continuous_const.sub hp).mul hb)

theorem cont_D {X : Type} [TopologicalSpace X] {t z : X → ℝ}
    (k : ℕ) (c : ℝ) (ht : Continuous t) (hz : Continuous z) :
    Continuous fun u => D k c (t u) (z u) :=
  ((ht.add hz).div_const _).add
    ((ht.sub hz).mul (((T_cont k).comp ht).sub continuous_const))

theorem candidates_compact (y : ℝ) : IsCompact (candidates y) := by
  have hx : Continuous (fun u : Quad => u.1) := continuous_fst
  have ha : Continuous (fun u : Quad => u.2.1) := continuous_fst.comp continuous_snd
  have hb : Continuous (fun u : Quad => u.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hp : Continuous (fun u : Quad => u.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hclosed : IsClosed (candidates y) := by
    exact (isClosed_le hx.abs ha).inter
      ((isClosed_le ha continuous_const).inter
      ((isClosed_le hx.abs hb).inter
      ((isClosed_le hb continuous_const).inter
      (((isClosed_le continuous_const hp).inter (isClosed_le hp continuous_const)).inter
        (isClosed_eq (cont_mix hp ha hb.neg) continuous_const)))))
  have hbox : IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  apply hbox.of_isClosed_subset hclosed
  rintro ⟨x,a,b,p⟩ ⟨h1,h2,h3,h4,h5,_⟩
  exact ⟨abs_le.mp (h1.trans h2), ⟨(abs_nonneg _).trans h1,h2⟩,
    ⟨(abs_nonneg _).trans h3,h4⟩,h5⟩

theorem score_cont (i j : ℕ) (c h m : ℝ) : Continuous (scoreQ i j c h m) := by
  have hx : Continuous (fun u : Quad => u.1) := continuous_fst
  have ha : Continuous (fun u : Quad => u.2.1) := continuous_fst.comp continuous_snd
  have hb : Continuous (fun u : Quad => u.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hp : Continuous (fun u : Quad => u.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact (cont_mix hp (cont_D i c ha hx) (cont_D j c hb hx.neg)).sub
    (continuous_const.add (continuous_const.mul hx))

theorem score_endpoint (i j : ℕ) (c h m a b p : ℝ) {x t : ℝ} (ht : |x| ≤ t) :
    ∃ u, |u| = t ∧ score i j c h m x a b p ≤ score i j c h m u a b p := by
  have h0 := (abs_nonneg x).trans ht
  have h1 := abs_le.mp ht
  let s := p*(1/4-(T i a-c))+(1-p)*(-1/4+(T j b-c))-m
  have he (u : ℝ) : score i j c h m u a b p - score i j c h m x a b p = (u-x)*s := by
    unfold score chord mix D s
    ring
  rcases le_total 0 s with hs|hs
  · exact ⟨t, abs_of_nonneg h0, sub_nonneg.mp (by
      rw [he]; exact mul_nonneg (sub_nonneg.mpr h1.2) hs)⟩
  · exact ⟨-t, by rw [abs_neg,abs_of_nonneg h0], sub_nonneg.mp (by
      rw [he]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1.1) hs)⟩

theorem worst_chord {i j : ℕ} {c h m x y a b p : ℝ}
    (hf : Feasible y x a b p) (hv : h + m*x < chord i j c x a b p) :
    ∃ u A B P, Feasible y u A B P ∧ (|u| = A ∨ |u| = B) ∧
      h + m*u < chord i j c u A B P ∧
      Bound i j c y u (chord i j c u A B P) := by
  have hmem : (x,a,b,p) ∈ candidates y := hf
  obtain ⟨⟨w,A,B,q⟩,hQ,hmax⟩ := (candidates_compact y).exists_isMaxOn
    (show (candidates y).Nonempty from ⟨_, hmem⟩) (score_cont i j c h m).continuousOn
  change Feasible y w A B q at hQ
  obtain ⟨ha,ha',hb,hb',hp,he⟩ := hQ
  obtain ⟨u,hu,hs⟩ := score_endpoint i j c h m A B q (le_min ha hb)
  have huA : |u| ≤ A := hu.le.trans (min_le_left _ _)
  have huB : |u| ≤ B := hu.le.trans (min_le_right _ _)
  have hm : ∀ x' a' b' p', Feasible y x' a' b' p' →
      score i j c h m x' a' b' p' ≤ score i j c h m u A B q := by
    intro x' a' b' p' h'
    exact (hmax (show (x',a',b',p') ∈ candidates y from h')).trans hs
  have heq : |u| = A ∨ |u| = B := by
    rcases le_total A B with h1|h1
    · exact Or.inl (hu.trans (min_eq_left h1))
    · exact Or.inr (hu.trans (min_eq_right h1))
  refine ⟨u,A,B,q,⟨huA,ha',huB,hb',hp,he⟩,heq,?_,?_⟩
  · exact sub_pos.mp ((sub_pos.mpr hv).trans_le (hm _ _ _ _ hf))
  · intro a' b' p' h1 h2 h3 h4 h5 h6
    have hh := hm u a' b' p' ⟨h1,h2,h3,h4,h5,h6⟩
    unfold score at hh
    linarith only [hh]

end
end Sharp

namespace Sharp
noncomputable section

theorem Feasible.mirror {x y a b p : ℝ} (H : Feasible y x a b p) :
    Feasible (-y) (-x) b a (1-p) := by
  obtain ⟨ha,ha',hb,hb',hp,he⟩ := H
  exact ⟨by rwa [abs_neg],hb',by rwa [abs_neg],ha',unit_flip hp,
    by rw [mix_mirror,he]⟩

theorem chord_beyond (j : ℕ) (c : ℝ) {t b p y : ℝ}
    (ht : UnitSeg t) (hb : t ≤ b) (hb' : b ≤ 1) (hp : UnitSeg p)
    (he : mix p t (-b) = y) (hy : y < -t) :
    mix p (t/2) (D j c b (-t)) ≤ D (j+2) c (-y) (-t) := by
  have h0 := ht.1
  have hbt : -b ≤ t := by linarith
  have hby : -b ≤ y := by
    rw [← he]
    exact (mix_between hp hbt le_rfl le_rfl hbt).1
  have hd : 0 < t+b := by linarith
  obtain ⟨p0,hp0,he0⟩ := weak_interp (neg_le_neg hb) (by linarith : -t ≤ t)
  obtain ⟨q,hq,heq⟩ := weak_interp (by linarith : t ≤ -y) (by linarith : -y ≤ b)
  have hmid := chord_upper j c hp0 ht hb hb'
  rw [he0] at hmid
  have hmt := D_increase (c := c) (T_next (j+1) ht) (show -t ≤ t by linarith)
  have hmb := D_increase (c := c) (T_mono (i := j) (j := j+2) ⟨h0.trans hb,hb'⟩ (by omega))
    (show -t ≤ b by linarith)
  have hcoef : p = (1-q)*p0 := by
    apply mul_right_cancel₀ hd.ne'
    have haux := congrArg (fun x => (1-q)*x) he0
    unfold mix at haux he heq
    linarith only [haux,he,heq]
  have hm := (mix_le hq.1 hq.2 hmb (hmid.trans hmt)).trans
    (D_mix (j+2) c (-t) hq (by rwa [abs_neg,abs_of_nonneg h0])
      (by rw [abs_neg,abs_of_nonneg h0]) hb' ht.2)
  rw [heq] at hm
  apply le_trans _ hm
  rw [hcoef]
  exact le_of_eq (by unfold mix; ring)

theorem Cover.diagonal {i j : ℕ} {c y h m t b p : ℝ}
    (H : Cover (j+1) (i+1) c y h m) (hf : Feasible y t t b p) :
    chord i j c t t b p ≤ h+m*t := by
  obtain ⟨ha,ha',hb,hb',hp,he⟩ := hf
  have ht0 := (abs_nonneg _).trans ha
  have ht : UnitSeg t := ⟨ht0,ha'⟩
  rw [abs_of_nonneg ht0] at hb
  rw [chord,D_diag]
  rcases le_or_gt (-t) y with hy|hy
  · have ht' : -b ≤ t := by linarith
    have hh := mix_between hp ht' le_rfl le_rfl ht'
    rw [he] at hh
    have hu := chord_upper j c hp ht hb hb'
    rw [he] at hu
    exact hu.trans (H.pos t (abs_le.mpr ⟨hy,hh.2⟩) ha')
  · have hbt : -b ≤ t := by linarith
    have hh := mix_between hp hbt le_rfl le_rfl hbt
    rw [he] at hh
    have hy' : UnitSeg (-y) := ⟨by linarith,by linarith⟩
    have hh' : Cover (j+1) (i+1) c (-(-y)) h m := by rwa [neg_neg]
    exact (chord_beyond j c ht hb hb' hp he hy).trans
      (hh'.inner_neg hy' (by rw [abs_of_nonneg ht0]; linarith))

theorem Cover.diagonal_neg {i j : ℕ} {c y h m a b p : ℝ}
    (H : Cover (j+1) (i+1) c y h m) (hf : Feasible y (-b) a b p) :
    chord i j c (-b) a b p ≤ h+m*(-b) := by
  have hm := hf.mirror
  rw [neg_neg] at hm
  have hd := H.mirror.diagonal hm
  rw [← neg_neg b, chord_mirror] at hd
  simpa only [neg_neg,neg_mul,mul_neg] using hd

theorem Cover.strict_endpoint {i j : ℕ} {c y h m a b p : ℝ}
    (H : Cover i j c b h m) (hf : Feasible y b a b p)
    (hp' : p < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    chord i j c b a b p < h+m*y := by
  obtain ⟨ha,ha',_,_,hp,he⟩ := hf
  have h1 := mul_le_mul_of_nonneg_left (H.pos a ha ha') hp.1
  have h2 := mul_lt_mul_of_pos_left (H.no_anti hb0 hb1) (sub_pos.mpr hp')
  rw [← he, ← mix_affine]
  exact add_lt_add_of_le_of_lt h1 h2

theorem Cover.endpoint_neg {i j : ℕ} {c y h m x a b p : ℝ}
    (H : Cover (j+1) (i+1) c y h m) (hc : 0 ≤ c)
    (hf : Feasible y x a b p) (hxb : |x| = b)
    (Hopt : Bound i j c y x (chord i j c x a b p)) :
    chord i j c x a b p ≤ h+m*x := by
  have hs := hf
  obtain ⟨ha,ha',hb,hb',hp,he⟩ := hs
  rcases (abs_eq ((abs_nonneg _).trans hb)).mp hxb with hx|hx
  · subst x
    have hb0 := (abs_nonneg _).trans hb
    rcases eq_or_lt_of_le hb0 with h0|h0
    · have heq : -b = b := by linarith
      have hf' : Feasible y (-b) a b p := by rwa [heq]
      simpa only [heq] using H.diagonal_neg hf'
    have hba := (le_abs_self b).trans ha
    rcases eq_or_lt_of_le hba with heq|hlt
    · subst a
      exact H.diagonal hf
    rcases eq_or_lt_of_le hp.2 with hp1|hp1
    · rw [hp1,mix_left] at he
      subst y
      rw [chord,hp1,mix_left]
      have ht : UnitSeg a := ⟨hb0.trans hba,ha'⟩
      exact (D_increase (T_mono (i := i) (j := i+2) ht (by omega)) hba).trans
        (H.inner_pos ht ha)
    have hy : |y| ≤ 1 := by
      have h1 := mix_between hp (show -1 ≤ a by linarith) (show -1 ≤ -b by linarith)
        ha' (show -b ≤ 1 by linarith)
      rw [he] at h1
      exact abs_le.mpr h1
    obtain ⟨u,s,L,hs',_⟩ := Hopt.support hc hy (hb.trans hb')
    exact False.elim ((L.strict_endpoint hf hp1 h0 (hlt.trans_le ha')).not_ge hs')
  · subst x
    exact H.diagonal_neg hf

theorem Cover.previous {i j : ℕ} {c y h m : ℝ}
    (H : Cover (j+1) (i+1) c y h m) (hc : 0 ≤ c) (x : ℝ) :
    Bound i j c y x (h+m*x) := by
  intro a b p ha ha' hb hb' hp he
  apply le_of_not_gt
  intro hv
  obtain ⟨u,A,B,q,hf,hcases,hbad,hopt⟩ :=
    worst_chord (show Feasible y x a b p from ⟨ha,ha',hb,hb',hp,he⟩) hv
  rcases hcases with hA|hB
  · have hm := hopt.mirror
    rw [← chord_mirror i j c u A B q] at hm
    have hh := H.mirror.endpoint_neg hc hf.mirror (by rwa [abs_neg]) hm
    rw [chord_mirror,neg_mul_neg] at hh
    exact hbad.not_ge hh
  · exact hbad.not_ge (H.endpoint_neg hc hf hB hopt)

theorem Bound.previous {i j : ℕ} {c x y v : ℝ}
    (H : Bound (j+1) (i+1) c x y v) (hc : 0 ≤ c)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : Bound i j c y x v := by
  obtain ⟨h,m,H',he,_⟩ := H.support hc hx hy
  exact (H'.previous hc x).weaken he

end
end Sharp

namespace Sharp
noncomputable section

def outer (c x y : ℝ) := D 1 c (max x y) (min x y)

def Cert (i j : ℕ) (c x y v : ℝ) :=
  if x ≤ 1 ∧ y ≤ 1 then Bound i j c x y v else outer c x y ≤ v

theorem outer_swap (c x y : ℝ) : outer c x y = outer c y x := by
  rw [outer,outer,max_comm,min_comm]

theorem outer_right {c x y : ℝ} (h : y ≤ x) : outer c x y = D 1 c x y := by
  rw [outer, max_eq_left h, min_eq_right h]

theorem outer_left {c x y : ℝ} (h : x ≤ y) : outer c x y = D 1 c y x := by
  rw [outer, max_eq_right h, min_eq_left h]

theorem Cert.previous {i j : ℕ} {c x y v : ℝ}
    (H : Cert (j+1) (i+1) c x y v) (hc : 0 ≤ c)
    (hx : -1 ≤ x) (hy : -1 ≤ y) : Cert i j c y x v := by
  unfold Cert at H ⊢
  by_cases h : x ≤ 1 ∧ y ≤ 1
  · rw [ite_eq_left h] at H
    rw [ite_eq_left h.symm]
    exact H.previous hc (abs_le.mpr ⟨hx,h.1⟩) (abs_le.mpr ⟨hy,h.2⟩)
  · rw [ite_eq_right h] at H
    rw [ite_eq_right (fun g => h g.symm)]
    rwa [outer_swap]

def tailSlope (c x y : ℝ) := (1+y)/(1+x)^2 - 1/4 - c
def innerSlope (c y : ℝ) := 1/4 - T 1 y + c

theorem tailSlope_floor {c x y : ℝ} (hy : -1 ≤ y) :
    0 ≤ tailSlope c x y + c + 1/4 := by
  have h := div_nonneg (show 0 ≤ 1+y by linarith) (sq_nonneg (1+x))
  unfold tailSlope
  linarith

theorem tailSlope_at_one (c y : ℝ) : tailSlope c 1 y = y/4-c := by
  unfold tailSlope
  ring

theorem T_one_neg {y : ℝ} (hy : 1 ≤ y) : T 1 y ≤ 0 := by
  rw [T_one (by linarith : 0 ≤ y)]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem D_one_shift {t : ℝ} (c z : ℝ) (ht : 0 ≤ t) :
    shift c t z + D 1 c t z = (1+z)*(1+2*c-1/(1+t)) := by
  unfold shift D
  rw [T_one ht]
  field_simp
  ring

theorem outer_tangent {x y t : ℝ} (c : ℝ) (hx : 1 ≤ x) (hy : -1 ≤ y) (ht : 1 ≤ t) :
    D 1 c t y ≤ D 1 c x y + tailSlope c x y * (t-x) := by
  have h1 : 0 < 1+x := by linarith
  have h2 : 0 < 1+t := by linarith
  have h3 : 0 ≤ (1+y)*(t-x)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have he : D 1 c x y + tailSlope c x y * (t-x) - D 1 c t y =
      (1+y)*(t-x)^2 / ((1+x)^2*(1+t)) := by
    unfold D tailSlope
    rw [T_one (show 0 ≤ x by linarith), T_one (show 0 ≤ t by linarith)]
    field_simp
    ring
  exact sub_nonneg.mp (he.ge.trans' (div_nonneg h3 (by positivity)))

theorem outer_inner_line {c y : ℝ} (hc : 0 ≤ c) (hy : 1 ≤ y) (t : ℝ) :
    outer c t y ≤ D 1 c y 0 + innerSlope c y * t := by
  have he : D 1 c y 0 + innerSlope c y*t = D 1 c y t := by
    unfold D innerSlope; ring
  rw [he]
  rcases le_total t y with h|h
  · exact (outer_left h).le
  rw [outer_right h]
  have hh := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 2*c - T 1 y - T 1 t by linarith [T_one_neg hy,T_one_neg (hy.trans h)])
  unfold D
  linarith

theorem tangent_beyond {c x y t : ℝ} (hc : 0 ≤ c) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hyx : y ≤ x) :
    outer c t y ≤ D 1 c x y + tailSlope c x y*(t-x) := by
  have hy0 : -1 ≤ y := by linarith
  rcases le_total y t with h|h
  · rw [outer_right h]
    exact outer_tangent c hx hy0 (hy.trans h)
  have hs : tailSlope c x y ≤ innerSlope c y := by
    have hd : (1+y)/(1+x)^2 ≤ 1/2 := by
      rw [div_le_iff₀ (sq_pos_of_pos (show 0 < 1+x by linarith))]
      nlinarith only [hyx,hx,sq_nonneg (x-1)]
    unfold tailSlope innerSlope
    linarith [T_one_neg hy]
  have h0 := outer_tangent c hx hy0 hy
  have h1 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)
  rw [outer_left h]
  unfold innerSlope at h1
  unfold D at h0 ⊢
  linarith only [h0,h1]

theorem Cover.all {i j : ℕ} {c y h m : ℝ}
    (H : Cover i j c y h m) (hy : |y| ≤ 1) (hm : y/4-c ≤ m) (t : ℝ) :
    Cert i j c t y (h+m*t) := by
  have hy' := abs_le.mp hy
  unfold Cert
  by_cases ht : t ≤ 1
  · rw [ite_eq_left ⟨ht,hy'.2⟩]
    exact H.bound _
  have ht' := le_of_not_ge ht
  rw [ite_eq_right (fun ha => ht ha.1), outer_right (hy'.2.trans ht')]
  have h0 := outer_tangent c le_rfl hy'.1 ht'
  rw [tailSlope_at_one] at h0
  have h1 := H.pos 1 hy le_rfl
  have h2 := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr ht')
  have he : D i c 1 y = D 1 c 1 y := by simp [D,T_at_one]
  rw [he] at h1
  linarith

theorem tangent_square {i j : ℕ} {c x y t : ℝ} (hc : 0 ≤ c)
    (hx : 1 ≤ x) (hy : |y| ≤ 1) :
    Cert i j c t y (D 1 c x y + tailSlope c x y * (t-x)) := by
  have hy' := abs_le.mp hy
  unfold Cert
  by_cases ht : t ≤ 1
  · rw [ite_eq_left ⟨ht,hy'.2⟩]
    apply ((tail_cover i j hc hy).bound t).weaken
    have hs : tailSlope c x y ≤ y/4-c := by
      unfold tailSlope
      have hd : (1+y)/(1+x)^2 ≤ (1+y)/(1+1)^2 := by
        apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
        nlinarith [sq_nonneg (x-1)]
      linarith
    have h0 := outer_tangent c hx hy'.1 le_rfl
    have h1 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ht)
    have he : D i c 1 y = D 1 c 1 y := by simp [D,T_at_one]
    rw [he]
    linarith only [h0,h1]
  · have ht' := le_of_not_ge ht
    rw [ite_eq_right (fun ha => ht ha.1), outer_right (hy'.2.trans ht')]
    exact outer_tangent c hx hy'.1 ht'

theorem Cert.support {i j : ℕ} {c x y v : ℝ} (H : Cert i j c x y v)
    (hc : 0 ≤ c) (hx : -1 ≤ x) (hy : -1 ≤ y) :
    ∃ h m, h+m*x ≤ v ∧ 0 ≤ m+c+1/4 ∧ ∀ t, Cert i j c t y (h+m*t) := by
  unfold Cert at H
  by_cases hy' : y ≤ 1
  · have hyt := abs_le.mpr ⟨hy,hy'⟩
    by_cases hx' : x ≤ 1
    · rw [ite_eq_left ⟨hx',hy'⟩] at H
      obtain ⟨h,m,L,he,hm⟩ := H.support hc (abs_le.mpr ⟨hx,hx'⟩) hyt
      exact ⟨h,m,he,by linarith, L.all hyt hm⟩
    · have h0 := le_of_not_ge hx'
      rw [ite_eq_right (fun ha => hx' ha.1), outer_right (hy'.trans h0)] at H
      refine ⟨D 1 c x y-tailSlope c x y*x, tailSlope c x y, by linarith,
        tailSlope_floor hy, ?_⟩
      intro t
      rw [show D 1 c x y-tailSlope c x y*x + tailSlope c x y*t =
        D 1 c x y + tailSlope c x y*(t-x) by ring]
      exact tangent_square hc h0 hyt
  rw [ite_eq_right (fun ha => hy' ha.2)] at H
  have h0 := le_of_not_ge hy'
  rcases le_total x y with h1|h1
  · rw [outer_left h1] at H
    refine ⟨D 1 c y 0,innerSlope c y,?_,?_,?_⟩
    · unfold D innerSlope at *
      linarith
    · unfold innerSlope
      linarith [T_one_neg h0]
    · intro t
      rw [Cert, ite_eq_right (fun ha => hy' ha.2)]
      exact outer_inner_line hc h0 t
  · rw [outer_right h1] at H
    refine ⟨D 1 c x y-tailSlope c x y*x, tailSlope c x y, by linarith,
      tailSlope_floor hy, ?_⟩
    intro t
    rw [Cert, ite_eq_right (fun ha => hy' ha.2)]
    linarith only [tangent_beyond (t := t) hc (h0.trans h1) h0 h1]

end
end Sharp

namespace Sharp
noncomputable section

theorem last_le_outer {x y : ℝ} (c : ℝ) (hx : -1 ≤ x) (hy : -1 ≤ y)
    (hm : 0 ≤ max x y) :
    last c (1+y) (1+x) ≤ shift c x y + outer c x y := by
  have h1 : 1 ≤ max 1 (1+x) := le_max_left _ _
  have h2 : max 1 (1+x) ≤ 1+max x y :=
    max_le (by linarith) (by linarith [le_max_left x y])
  have h3 := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 from zero_le_one)
    (show 0 < max 1 (1+x) by linarith) h2
  have h4 : min (1+y) (1+x) = 1 + min x y := by
    rcases le_total x y with h|h
    · rw [min_eq_right (by linarith : 1+x ≤ 1+y), min_eq_left h]
    · rw [min_eq_left (by linarith : 1+y ≤ 1+x), min_eq_right h]
  have he : shift c x y = shift c (max x y) (min x y) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,min_eq_left h,shift_swap]
    · rw [max_eq_left h,min_eq_right h]
  rw [last,h4,he,outer,D_one_shift _ _ hm]
  apply mul_le_mul_of_nonneg_left (by linarith)
  rw [← h4]
  exact le_min (by linarith) (by linarith)

theorem last_negative {x y : ℝ} (c : ℝ) (hx : x ≤ 0) (h : x ≤ y) :
    last c (1+y) (1+x) = shift c x y + D 0 c (-x) (-y) := by
  rw [last, min_eq_right (by linarith : 1+x ≤ 1+y),
    max_eq_left (by linarith : 1+x ≤ 1)]
  unfold shift D
  rw [T_zero]
  ring

theorem T_two_form {t : ℝ} (ht : UnitSeg t) :
    T 2 t = (1-t)/(1+root 2 t)^2 := by
  have h := root_nonneg 2 t
  unfold T
  norm_num
  field_simp
  linarith only [pow_root (show 2 ≠ 0 by decide) ht]

theorem last_inner_neg {t x : ℝ} (c : ℝ) (ht : UnitSeg t) (hx : |x| ≤ t) :
    last c (1+(-t)) (1+x) ≤ shift c x (-t) + D 2 c t (-x) := by
  have hxx := abs_le.mp hx
  rw [last,min_eq_left (by linarith : 1 + -t ≤ 1+x)]
  unfold shift D
  rcases le_total x 0 with h0|h0
  · rw [max_eq_left (by linarith : 1+x ≤ 1),div_one]
    linarith only [mul_nonneg (show 0 ≤ t+x by linarith) (T_pos 2 ht)]
  · rw [max_eq_right (by linarith : 1 ≤ 1+x), T_two_form ht]
    have hr := root_nonneg 2 t
    have hh : 0 ≤ (1-t)*(x-root 2 t)^2 :=
      mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
    have hr2 := pow_root (show 2 ≠ 0 by decide) ht
    field_simp
    linarith only [hh,congrArg (fun u => (1-t)*(1+x)*u) hr2]

theorem Cert.base {c x y v : ℝ} (H : Cert 1 0 c x y v)
    (hx : -1 ≤ x) (hy : -1 ≤ y) :
    last c (1+y) (1+x) ≤ shift c x y + v := by
  unfold Cert at H
  by_cases hh : x ≤ 1 ∧ y ≤ 1
  · rw [ite_eq_left hh] at H
    rcases le_total |y| |x| with h|h
    · rcases le_total 0 x with h0|h0
      · rw [abs_of_nonneg h0] at h
        apply (last_le_outer c hx hy (h0.trans (le_max_left _ _))).trans
        rw [outer_right ((le_abs_self y).trans h)]
        exact add_le_add le_rfl (H.pos h hh.1)
      · rw [abs_of_nonpos h0] at h
        have H' : Bound 1 0 c (-(-x)) y v := by rwa [neg_neg]
        rw [last_negative c h0 (by linarith [(abs_le.mp h).1])]
        exact add_le_add le_rfl (H'.neg h (by linarith))
    · rcases le_total 0 y with h0|h0
      · rw [abs_of_nonneg h0] at h
        apply (last_le_outer c hx hy (h0.trans (le_max_right _ _))).trans
        rw [outer_left ((le_abs_self x).trans h)]
        exact add_le_add le_rfl (H.inner_pos ⟨h0,hh.2⟩ h)
      · rw [abs_of_nonpos h0] at h
        have ht : UnitSeg (-y) := ⟨by linarith,by linarith⟩
        have hu := H.mirror.inner_pos ht (show |-x| ≤ -y by rwa [abs_neg])
        have hl := last_inner_neg c ht h
        rw [neg_neg] at hl
        exact hl.trans (add_le_add le_rfl hu)
  · rw [ite_eq_right hh] at H
    have hmax : 0 ≤ max x y := by
      apply le_of_not_gt
      intro h
      exact hh ⟨by linarith [le_max_left x y],by linarith [le_max_right x y]⟩
    exact (last_le_outer c hx hy hmax).trans (add_le_add le_rfl H)

end
end Sharp

namespace Sharp
noncomputable section

theorem Game.move {i j n : ℕ} {x y a b c v : ℝ} (g : Game (n+1) x y a b)
    (hc : 0 ≤ c) (H : Cert i j c (x-1) (y-1) v)
    (child : ∀ z A B w, Game n y z A B → Cert i j c (z-1) (y-1) w →
      (1+2*c)*A - B ≤ shift c (z-1) (y-1) + w) :
    (1+2*c)*a - b ≤ shift c (x-1) (y-1) + v := by
  obtain ⟨hx,hy⟩ := g.pos
  obtain ⟨h,m,he,hm,hl⟩ := H.support hc (by linarith) (by linarith)
  cases g with
  | node μ z A B _ _ hu step =>
    have hs : (1+2*c)*μ.avg A - μ.avg B ≤
        (shift c (-1) (y-1) + h - m) + (m+c+1/4) * μ.avg z := by
      apply Law.lin
      intro i hi
      apply (child (z i) _ _ _ (step i hi) (hl (z i-1))).trans_eq
      unfold shift
      ring
    unfold shift at hs ⊢
    linarith only [he, hs, mul_le_mul_of_nonneg_left hu hm]

theorem Game.bound {n : ℕ} {x y a b c v : ℝ} (g : Game (n+2) x y a b)
    (hc : 0 ≤ c) (H : Cert (plus n) (minus n) c (x-1) (y-1) v) :
    (1+2*c)*a - b ≤ shift c (x-1) (y-1) + v := by
  induction n generalizing x y a b v with
  | zero =>
    apply g.move hc H
    intro z A B w child hw
    obtain ⟨hy,hz⟩ := child.pos
    have hh := Cert.base (c := c) (x := z-1) (y := y-1) (v := w) hw
      (by linarith) (by linarith)
    rw [show 1+(y-1) = y by ring, show 1+(z-1) = z by ring] at hh
    exact (child.one hc).trans hh
  | succ n ih =>
    rw [plus_next,minus_next] at H
    apply g.move hc H
    intro z A B w child hw
    obtain ⟨hy,hz⟩ := child.pos
    rw [shift_swap]
    exact ih child (hw.previous hc (by linarith) (by linarith))

theorem Achieves.dual {n : ℕ} {v V c q m : ℝ} (g : Achieves (n+2) v V)
    (hc : 0 ≤ c) (H : Cover (plus n) (minus n) c 0 q m) :
    V-(1+2*c)*v ≤ q := by
  have h0 : Cert (plus n) (minus n) c (1-1) (1-1) q := by
    rw [sub_self, Cert, ite_eq_left ⟨zero_le_one,zero_le_one⟩]
    simpa using H.bound 0
  unfold Achieves at g
  have hb := g.bound hc h0
  unfold shift at hb
  linarith only [hb]

theorem one_branch {v V : ℝ} (g : Achieves 1 v V) : V = v := by
  unfold Achieves at g
  have h : ∀ a b, Game 1 1 1 a b → a = b := by
    intro a b gg
    cases gg with
    | node μ z a b _ _ _ step =>
      unfold Law.avg
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨ha,hb⟩ := (step i hi).zero
      rw [ha,hb]
  linarith only [h _ _ g]

end
end Sharp

namespace Sharp
noncomputable section
open Set

structure Pair (v a b : ℝ) : Prop where
  apos : 0 < a
  amax : a ≤ 1
  bpos : 0 < b
  bmax : b ≤ 1
  harmonic : 1/a + 1/b = 1/v

def value (i j : ℕ) (v a b : ℝ) := v * (3/2 + T i a + T j b)

def intercept (i : ℕ) (a : ℝ) := a * P i a

def price (i j : ℕ) (a b : ℝ) := (1/2 + T i a + T j b - P i a - P j b)/2

theorem Pair.swap {v a b : ℝ} (H : Pair v a b) : Pair v b a :=
  ⟨H.bpos,H.bmax,H.apos,H.amax,by rw [add_comm]; exact H.harmonic⟩

theorem value_swap (i j : ℕ) (v a b : ℝ) :
    value i j v a b = value j i v b a := by unfold value; ring

theorem Pair.split {v a b : ℝ} (H : Pair v a b) (hv : 0 < v) :
    ∃ p, UnitSeg p ∧ p*a = v ∧ (1-p)*b = v := by
  have ha := H.apos
  have hb := H.bpos
  have he : v/a + v/b = 1 := by
    have h := congrArg (fun t => v*t) H.harmonic
    simp only [mul_add,mul_one_div_cancel hv.ne',mul_one_div] at h
    exact h
  have hp : 0 ≤ v/b := by positivity
  exact ⟨v/a,⟨by positivity,by linarith⟩,div_mul_cancel₀ _ ha.ne',
    by rw [show 1-v/a = v/b by linarith, div_mul_cancel₀ _ hb.ne']⟩

theorem intercept_cont (k : ℕ) : Continuous (intercept k) :=
  continuous_id.mul (P_cont k)

theorem intercept_one (k : ℕ) : intercept k 1 = 1/4 := by
  simp only [intercept, P, root_one]
  norm_num

theorem intercept_bound (k : ℕ) {x : ℝ} (h : UnitSeg x) :
    intercept k x ≤ 1/4 := by
  unfold intercept
  linarith only [mul_le_mul_of_nonneg_left (P_bound k x) h.1,h.2]

theorem exists_matching (i j : ℕ) {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) :
    ∃ a b, Pair v a b ∧ intercept i a = intercept j b := by
  have hle : v ≤ 1-v := by linarith
  have hlt : 0 < 1-v := hv.trans_le hle
  have ht : UnitSeg (v/(1-v)) :=
    ⟨(div_pos hv hlt).le, (div_le_iff₀ hlt).mpr (by linarith)⟩
  let f := fun p : ℝ => intercept j (v/(1-p)) - intercept i (v/p)
  have hca : ContinuousOn (fun p : ℝ => v/p) (Icc v (1-v)) :=
    continuous_const.continuousOn.div continuous_id.continuousOn
      (fun _ hp => (hv.trans_le hp.1).ne')
  have hcb : ContinuousOn (fun p : ℝ => v/(1-p)) (Icc v (1-v)) :=
    continuous_const.continuousOn.div (continuous_const.sub continuous_id).continuousOn
      (fun p hp => (show 0 < 1-p by linarith [hp.2]).ne')
  have hf : ContinuousOn f (Icc v (1-v)) :=
    ((intercept_cont j).comp_continuousOn hcb).sub ((intercept_cont i).comp_continuousOn hca)
  have h1 : f v ≤ 0 := by
    unfold f
    rw [div_self hv.ne', intercept_one]
    exact sub_nonpos.mpr (intercept_bound j ht)
  have h2 : 0 ≤ f (1-v) := by
    unfold f
    rw [show 1 - (1-v) = v by ring, div_self hv.ne', intercept_one]
    exact sub_nonneg.mpr (intercept_bound i ht)
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc hle hf (show (0:ℝ) ∈ Icc (f v) (f (1-v))
    from ⟨h1,h2⟩)
  have hp0 := hv.trans_le hp.1
  have hp1 : 0 < 1-p := by linarith [hp.2]
  refine ⟨v/p, v/(1-p), ⟨div_pos hv hp0, (div_le_iff₀ hp0).mpr (by linarith [hp.1]),
    div_pos hv hp1, (div_le_iff₀ hp1).mpr (by linarith [hp.2]), ?_⟩, ?_⟩
  · field_simp
    ring
  · exact (sub_eq_zero.mp he).symm

theorem price_nonneg (i j : ℕ) {v a b : ℝ} (H : Pair v a b) :
    0 ≤ price i j a b := by
  unfold price
  linarith only [P_bound i a,P_bound j b,T_pos i ⟨H.apos.le,H.amax⟩,T_pos j ⟨H.bpos.le,H.bmax⟩]

theorem D_intercept (i : ℕ) (c a : ℝ) :
    D i c a 0 = intercept i a + slope i c a 0 * a := by
  unfold D slope intercept
  rw [zero_div]
  ring

theorem matched_cover {i j : ℕ} {v a b : ℝ} (hi : i ≠ 0) (hj : j ≠ 0)
    (H : Pair v a b) (he : intercept i a = intercept j b) :
    Cover i j (price i j a b) 0 (intercept i a) (slope i (price i j a b) a 0) := by
  let c := price i j a b
  have hm : slope i c a 0 = -slope j c b 0 := by
    simp only [slope,c,price,zero_div]; ring
  constructor
  · intro x hx hx'
    have h := D_tangent (c := c) hi ⟨H.apos.le,H.amax⟩ H.apos
      ⟨(abs_nonneg _).trans hx,hx'⟩ ((abs_zero : |(0:ℝ)| = 0).le.trans H.apos.le) hx
    rw [D_intercept i c a] at h
    apply h.trans_eq
    unfold c; ring
  · intro y hy hy'
    have h := D_tangent (c := c) hj ⟨H.bpos.le,H.bmax⟩ H.bpos
      ⟨(abs_nonneg _).trans hy,hy'⟩ ((abs_zero : |(0:ℝ)| = 0).le.trans H.bpos.le) hy
    rw [D_intercept j c b] at h
    rw [neg_zero, he, hm]
    apply h.trans_eq
    ring

theorem match_value {i j : ℕ} {v a b : ℝ} (hv : 0 < v) (H : Pair v a b)
    (he : intercept i a = intercept j b) :
    intercept i a + (1+2*price i j a b)*v = value i j v a b := by
  obtain ⟨p,_,h1,h2⟩ := H.split hv
  unfold intercept at he
  unfold intercept price value
  linarith only [congrArg (fun t => (1-p)*t) he,
    congrArg (fun t => t*P i a) h1,congrArg (fun t => t*P j b) h2]

theorem matching_upper {n : ℕ} {v a b w W : ℝ} (hn : 0 < n)
    (hv : 0 < v) (H : Pair v a b) (he : intercept (plus n) a = intercept (minus n) b)
    (g : Achieves (n+2) w W) (hw : w ≤ v) :
    W ≤ value (plus n) (minus n) v a b := by
  have hi : plus n ≠ 0 := (plus_pos n).ne'
  have hj : minus n ≠ 0 := by
    rcases level_cases n with hh|hh <;> omega
  have hc := price_nonneg (plus n) (minus n) H
  have hd := g.dual hc (matched_cover hi hj H he)
  rw [← match_value hv H he]
  linarith only [hd,mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 1 + 2*price (plus n) (minus n) a b by positivity)]

end
end Sharp

namespace Sharp
noncomputable section

def atTwo (u v : ℝ) (i : ℕ) := if i = 0 then u else v

def Law.both {p : ℝ} (hp : UnitSeg p) : Law where
  supp := {0,1}
  w := atTwo p (1-p)
  pos := by
    intro i hi
    unfold atTwo
    split
    · exact hp.1
    · exact sub_nonneg.mpr hp.2
  total := by
    rw [Finset.sum_pair (by decide : (0:ℕ) ≠ 1)]
    simp [atTwo]

theorem Law.avg_both {p : ℝ} (hp : UnitSeg p) (u v : ℝ) :
    (Law.both hp).avg (atTwo u v) = mix p u v := by
  unfold Law.avg Law.both
  dsimp only
  rw [Finset.sum_pair (by decide : (0:ℕ) ≠ 1)]
  simp [atTwo,mix]

theorem Game.join {n : ℕ} {x y u w A B a b p : ℝ} (hp : UnitSeg p)
    (g1 : Game n y u a b) (g2 : Game n y w A B) (he : mix p u w ≤ x) :
    Game (n+1) x y (mix p a A) (mix p b B) := by
  have hx := ((mix_same p 0).symm.le.trans (mix_le hp.1 hp.2 g1.pos.2 g2.pos.2)).trans he
  rw [← Law.avg_both hp, ← Law.avg_both hp]
  apply Game.node (Law.both hp) (atTwo u w) _ _ hx g1.pos.1
  · rwa [Law.avg_both]
  · intro i _
    by_cases hi : i = 0
    · simpa only [atTwo, hi, ite_eq_left] using g1
    · simp only [atTwo,ite_eq_right hi]
      exact g2

theorem Game.defer {n : ℕ} {x y z a b : ℝ} (g : Game n y z a b) (hz : z ≤ x) :
    Game (n+1) x y a b := by
  simpa only [mix_same] using Game.join (p := 1) ⟨zero_le_one,le_rfl⟩ g g
    ((mix_same 1 z).le.trans hz)

theorem Achieves.pad {n d : ℕ} {v V : ℝ} (h : Achieves n v V) (hd : n ≤ d) :
    Achieves d v V := by
  induction hd with
  | refl => exact h
  | step _ ih => exact Game.defer ih le_rfl

inductive BinaryGame : ℕ → ℝ → ℝ → ℝ → ℝ → Prop
| leaf {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    BinaryGame 0 Y X (min X Y) (min X 1)
| defer {n : ℕ} {x y z a b : ℝ} (g : BinaryGame n y z a b) (hz : z ≤ x) :
    BinaryGame (n+1) x y a b
| join {n : ℕ} {x y u w A B a b p : ℝ} (hp : UnitSeg p)
    (g1 : BinaryGame n y u a b) (g2 : BinaryGame n y w A B)
    (he : mix p u w = x) :
    BinaryGame (n+1) x y (mix p a A) (mix p b B)

def BinaryAchieves (n : ℕ) (v V : ℝ) := BinaryGame n 1 1 (1-v) (1-V)

theorem BinaryGame.toGame {n : ℕ} {x y a b : ℝ} (g : BinaryGame n x y a b) :
    Game n x y a b := by
  induction g with
  | leaf hx hy => exact Game.leaf hx hy
  | defer _ hz ih => exact ih.defer hz
  | join hp _ _ he h1 h2 => exact Game.join hp h1 h2 he.le

theorem BinaryAchieves.ordinary {n : ℕ} {v V : ℝ} (g : BinaryAchieves n v V) :
    Achieves n v V := BinaryGame.toGame g

theorem BinaryAchieves.pad {n d : ℕ} {v V : ℝ} (h : BinaryAchieves n v V) (hd : n ≤ d) :
    BinaryAchieves d v V := by
  induction hd with
  | refl => exact h
  | step _ ih => exact BinaryGame.defer ih le_rfl

def Witness (n : ℕ) (x y : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a b, BinaryGame n (1+x) (1+y) a b ∧
    ∀ c : ℝ, (1+2*c)*a-b = shift c x y + f c

theorem Witness.rename {n : ℕ} {x y : ℝ} {f g : ℝ → ℝ}
    (w : Witness n x y f) (he : ∀ c, f c = g c) : Witness n x y g :=
  (funext he : f = g) ▸ w

theorem Witness.join {n : ℕ} {p y u w : ℝ} {f g : ℝ → ℝ} (hp : UnitSeg p)
    (s : Witness n y u f) (t : Witness n y w g) :
    Witness (n+1) (mix p u w) y (fun c => mix p (f c) (g c)) := by
  obtain ⟨a,b,G,hs⟩ := s
  obtain ⟨A,B,H,ht⟩ := t
  have he : mix p (1+u) (1+w) = 1+mix p u w := by
    unfold mix; ring
  refine ⟨_,_,BinaryGame.join hp G H he,?_⟩
  intro c
  have h1 := congrArg (fun r => p*r) (hs c)
  have h2 := congrArg (fun r => (1-p)*r) (ht c)
  unfold shift mix at *
  linarith only [h1,h2]

theorem one_pos {x t : ℝ} (hx : -1 ≤ x) (ht : 0 ≤ t) (hxt : x ≤ t) :
    Witness 1 x t (fun c => D 1 c t x) := by
  have hX : 0 ≤ 1+x := by linarith
  have hY : 0 < 1+t := by linarith
  let p := (1+x)/(1+t)
  have hp : UnitSeg p :=
    ⟨div_nonneg hX hY.le,(div_le_iff₀ hY).mpr (by linarith)⟩
  have h1 : BinaryGame 0 (1+t) (1+t) (1+t) 1 := by
    simpa only [min_self, min_eq_right (show 1 ≤ 1+t by linarith)] using BinaryGame.leaf hY.le hY.le
  have h2 : BinaryGame 0 (1+t) 0 0 0 := by
    simpa only [min_eq_left hY.le, min_eq_left zero_le_one] using
      BinaryGame.leaf (show (0:ℝ) ≤ 0 from le_rfl) hY.le
  have he : mix p (1+t) 0 = 1+x := by
    rw [mix,mul_zero,add_zero]
    exact div_mul_cancel₀ _ hY.ne'
  refine ⟨_,_,BinaryGame.join hp h1 h2 he,?_⟩
  intro c
  rw [he,shift_swap,D_one_shift c x ht]
  unfold mix p
  ring

theorem one_neg {x t : ℝ} (ht : UnitSeg t) (hxt : -t ≤ x) :
    Witness 1 x (-t) (fun c => D 0 c t (-x)) := by
  have hY : 0 ≤ 1 + -t := by linarith [ht.2]
  have hY' : 1 + -t ≤ 1 := by linarith [ht.1]
  have h1 : BinaryGame 0 (1 + -t) (1 + -t) (1 + -t) (1 + -t) := by
    simpa only [min_self,min_eq_left hY'] using BinaryGame.leaf hY hY
  refine ⟨_,_,h1.defer (show 1 + -t ≤ 1+x by linarith),?_⟩
  intro c
  unfold shift D
  rw [T_zero]
  ring

theorem inner_witness (n : ℕ) : ∀ t x : ℝ, UnitSeg t → |x| ≤ t →
    Witness (n+1) x t (fun c => D (plus n) c t x) ∧
    Witness (n+1) x (-t) (fun c => D (minus n) c t (-x)) := by
  induction n with
  | zero =>
    intro t x ht hx
    have hh := abs_le.mp hx
    exact ⟨one_pos (by linarith [ht.2]) ht.1 hh.2,one_neg ht hh.1⟩
  | succ n ih =>
    intro t x ht hx
    have hh := abs_le.mp hx
    have ht' : |t| ≤ t := (abs_of_nonneg ht.1).le
    have ht'' : |-t| ≤ t := by rwa [abs_neg]
    constructor
    · let k := minus n
      have hf := le_far k ht
      obtain ⟨p,hp,he⟩ := weak_interp ((neg_le_neg hf).trans hh.1) hh.2
      have h1 := (ih t t ht ht').1
      have h2 := (ih (far k t) t (far_unit k ht) (ht'.trans hf)).2
      have h := Witness.join hp h1 h2
      rw [he] at h
      apply h.rename
      intro c
      rw [plus_next,D_diag,chord_eq (minus n) c p ht,he]
    · let k := plus n
      have hf := le_far k ht
      have h1' : -far k t ≤ -x := neg_le_neg (hh.2.trans hf)
      obtain ⟨p,hp,he⟩ := weak_interp h1' (show -x ≤ t by linarith)
      have h1 := (ih t (-t) ht ht'').2
      have h2 := (ih (far k t) (-t) (far_unit k ht) (ht''.trans hf)).1
      have h := Witness.join hp h1 h2
      have he' : mix p (-t) (far k t) = x := by unfold mix at he ⊢; linarith
      rw [he'] at h
      apply h.rename
      intro c
      rw [minus_next,neg_neg,D_diag,chord_eq (plus n) c p ht,he]

theorem root_join {n i j : ℕ} {v p a b : ℝ}
    (hp : UnitSeg p) (ha : p*a = v) (hb : (1-p)*b = v)
    (wa : Witness (n+1) 0 a (fun c => D i c a 0))
    (wb : Witness (n+1) 0 (-b) (fun c => D j c b (-0))) :
    BinaryAchieves (n+2) v (value i j v a b) := by
  have hx : mix p a (-b) = 0 := by unfold mix; linarith
  have h := Witness.join hp wa wb
  rw [hx] at h
  obtain ⟨A,B,G,he⟩ := h
  have h0 := he 0
  have h1 := he 1
  unfold shift mix D at h0 h1
  have hA : A = 1-v := by linarith only [h0,h1,ha,hb]
  have hB : B = 1-value i j v a b := by
    unfold value
    linarith only [h0,hA,ha,hb,congrArg (fun r => r*T i a) ha,congrArg (fun r => r*T j b) hb]
  rw [hA,hB,add_zero] at G
  exact G

theorem binary_attainable {v a b : ℝ} (n : ℕ) (hv : 0 < v) (H : Pair v a b) :
    BinaryAchieves (n+2) v (value (plus n) (minus n) v a b) := by
  obtain ⟨p,hp,h1,h2⟩ := H.split hv
  apply root_join hp h1 h2
  · exact (inner_witness n a 0 ⟨H.apos.le,H.amax⟩ (by rw [abs_zero]; exact H.apos.le)).1
  · exact (inner_witness n b 0 ⟨H.bpos.le,H.bmax⟩ (by rw [abs_zero]; exact H.bpos.le)).2

theorem attainable {v a b : ℝ} (n : ℕ) (hv : 0 < v) (H : Pair v a b) :
    Achieves (n+2) v (value (plus n) (minus n) v a b) :=
  (binary_attainable n hv H).ordinary

end
end Sharp

namespace Sharp
noncomputable section

def Under (d : ℕ) (v V : ℝ) : Prop := ∃ n w, n ≤ d ∧ w ≤ v ∧ Achieves n w V

def Peak (d : ℕ) (v V : ℝ) : Prop :=
  Achieves d v V ∧ ∀ W, Under d v W → W ≤ V

theorem Achieves.under {d : ℕ} {v V : ℝ} (g : Achieves d v V) : Under d v V :=
  ⟨d,v,le_rfl,le_rfl,g⟩

theorem binary_one {v : ℝ} (hv : UnitSeg v) : BinaryAchieves 1 v v := by
  have hx : 0 ≤ 1-v := by linarith [hv.2]
  have hx' : 1-v ≤ 1 := by linarith [hv.1]
  have h : BinaryGame 0 1 (1-v) (1-v) (1-v) := by
    simpa only [min_eq_left hx'] using BinaryGame.leaf hx zero_le_one
  exact BinaryGame.defer h hx'

theorem one_attains {v : ℝ} (hv : UnitSeg v) : Achieves 1 v v :=
  (binary_one hv).ordinary

theorem exact_one {v : ℝ} (hv : UnitSeg v) : Peak 1 v v := by
  refine ⟨one_attains hv, ?_⟩
  rintro W ⟨n,w,hn,hw,g⟩
  exact (one_branch (g.pad hn)).le.trans hw

theorem exact_no_moves {v : ℝ} (hv : 0 ≤ v) :
    Under 0 v 0 ∧ ∀ W, Under 0 v W → W ≤ 0 := by
  refine ⟨⟨0,0,le_rfl,hv,?_⟩,?_⟩
  · unfold Achieves
    simpa only [sub_zero,min_self] using
      Game.leaf (show (0:ℝ) ≤ 1 from zero_le_one) zero_le_one
  · rintro W ⟨n,w,hn,hw,g⟩
    have h := g.pad hn
    unfold Achieves at h
    have he := h.zero.2
    rw [min_self] at he
    linarith

theorem binary_two {v : ℝ} (hv : UnitSeg v) : BinaryAchieves 2 v (2*v-v^2) := by
  rcases eq_or_lt_of_le hv.2 with h|h
  · rw [h,show 2*(1:ℝ)-1^2 = 1 by ring]
    exact (binary_one ⟨zero_le_one,le_rfl⟩).pad (by decide)
  have hv0 := hv.1
  have hp := sub_pos.mpr h
  let a := v/(1-v)
  have ha : 0 ≤ a := div_nonneg hv0 hp.le
  have he : (1-v)*a = v := mul_div_cancel₀ _ hp.ne'
  have h1 := one_pos (x := 0) (by norm_num) ha ha
  have h2 := one_neg (x := 0) (t := 1) ⟨zero_le_one,le_rfl⟩ (by norm_num)
  have h3 := root_join (n := 0) (p := 1-v) (unit_flip hv) he
    (show (1-(1-v))*1 = v by ring) h1 h2
  have h4 : value 1 0 v a 1 = 2*v-v^2 := by
    rw [value,T_one ha,T_zero]
    have ht : (1-a)/(2*(1+a)) = (1-2*v)/2 := by
      field_simp
      linarith only [he]
    rw [ht]; ring
  rw [h4] at h3
  exact h3

theorem two_attains {v : ℝ} (hv : UnitSeg v) : Achieves 2 v (2*v-v^2) :=
  (binary_two hv).ordinary

theorem exact_two {v : ℝ} (hv : UnitSeg v) : Peak 2 v (2*v-v^2) := by
  refine ⟨two_attains hv, ?_⟩
  rintro W ⟨n,w,hn,hw,g⟩
  apply (two_branch (g.pad hn)).trans
  linarith only [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 2-v-w by linarith [hv.2])]

theorem exact_high {d : ℕ} {v : ℝ} (hd : 2 ≤ d) (hv : 1/2 ≤ v) (hv1 : v ≤ 1) :
    Peak d v (2*v-v^2) := by
  refine ⟨(two_attains ⟨by linarith,hv1⟩).pad hd, ?_⟩
  rintro W ⟨n,w,hn,hw,g⟩
  unfold Achieves at g
  have hl : 0 ≤ 2*(1-v) := by linarith
  have h := g.large (l := 2*(1-v)) hl (by linarith)
  linarith only [h,mul_le_mul_of_nonneg_left hw hl]

theorem zero_arm {c : ℝ} {i : ℕ} (h : 1/4 + T i 0 ≤ c) {a : ℝ} (ha : 0 ≤ a) :
    D i c a 0 ≤ 0 := by
  unfold D
  have h1 := (T_anti i ha)
  linarith only [mul_le_mul_of_nonneg_left (show 1/4 + T i a ≤ c by linarith) ha]

theorem exact_zero {d : ℕ} (hd : 1 ≤ d) : Peak d 0 0 := by
  refine ⟨(one_attains ⟨le_rfl,zero_le_one⟩).pad hd, ?_⟩
  rintro W ⟨e,w,he,hw,g⟩
  rcases eq_or_lt_of_le hd with h|h
  · subst d
    exact (one_branch (g.pad he)).le.trans hw
  obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2, by omega⟩
  let c := 1 + T (plus n) 0 + T (minus n) 0
  have h1 := T_pos (plus n) (t := 0) ⟨le_rfl,zero_le_one⟩
  have h2 := T_pos (minus n) (t := 0) ⟨le_rfl,zero_le_one⟩
  have hc : 0 ≤ c := by unfold c; linarith
  have H : Cover (plus n) (minus n) c 0 0 0 := by
    constructor
    · intro a ha _
      rw [abs_zero] at ha
      rw [zero_mul,add_zero]
      exact zero_arm (by unfold c; linarith) ha
    · intro b hb _
      rw [abs_zero] at hb
      rw [neg_zero,zero_mul,add_zero]
      exact zero_arm (by unfold c; linarith) hb
  have hb := (g.pad he).dual hc H
  linarith only [hb,mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+2*c by positivity)]

theorem binary_family (n : ℕ) {v a b : ℝ} (hv : 0 < v) (H : Pair v a b) :
    BinaryAchieves (n+3) v (value (n+2) (n+1) v a b) := by
  rcases level_cases (n+1) with hh|hh
  · have h := binary_attainable (n+1) hv H
    rwa [hh.1,hh.2] at h
  · have h := binary_attainable (n+1) hv H.swap
    rwa [hh.1,hh.2,value_swap] at h

theorem family (n : ℕ) {v a b : ℝ} (hv : 0 < v) (H : Pair v a b) :
    Achieves (n+3) v (value (n+2) (n+1) v a b) := (binary_family n hv H).ordinary

theorem peak_matching {n : ℕ} (hn : 0 < n) {v a b : ℝ} (hv : 0 < v)
    (H : Pair v a b) (he : intercept (plus n) a = intercept (minus n) b) :
    Peak (n+2) v (value (plus n) (minus n) v a b) := by
  refine ⟨attainable n hv H,?_⟩
  rintro W ⟨e,w,hd,hw,g⟩
  exact matching_upper hn hv H he (g.pad hd) hw

theorem exact_low (n : ℕ) {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) :
    ∃ a b, Pair v a b ∧ Peak (n+3) v (value (n+2) (n+1) v a b) ∧
      ∀ a' b', Pair v a' b' → value (n+2) (n+1) v a' b' ≤ value (n+2) (n+1) v a b := by
  obtain ⟨a,b,H,he⟩ := exists_matching (plus (n+1)) (minus (n+1)) hv hv'
  have hk := peak_matching (Nat.succ_pos n) hv H he
  rcases level_cases (n+1) with hh|hh
  · rw [hh.1,hh.2] at hk
    exact ⟨a,b,H,hk,fun _ _ h => hk.2 _ (family n hv h).under⟩
  · rw [hh.1,hh.2,value_swap] at hk
    exact ⟨b,a,H.swap,hk,fun _ _ h => hk.2 _ (family n hv h).under⟩

end
end Sharp

namespace Sharp
noncomputable section

namespace Law

theorem nonempty (μ : Law) : μ.supp.Nonempty := by
  apply Finset.nonempty_of_ne_empty
  intro hh
  have ht := μ.total
  rw [hh,Finset.sum_empty] at ht
  exact zero_ne_one ht

def pair : (Σ _ : ℕ, ℕ) ↪ ℕ where
  toFun u := Nat.pair u.1 u.2
  inj' := by
    rintro ⟨i,j⟩ ⟨a,b⟩ h
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (show Nat.pair i j = Nat.pair a b from h)
    rfl

def together (f : ℕ → ℕ → ℝ) (k : ℕ) := f k.unpair.1 k.unpair.2

theorem together_pair (f : ℕ → ℕ → ℝ) (i j : ℕ) :
    together f (pair ⟨i,j⟩) = f i j := by
  change f (Nat.pair i j).unpair.1 (Nat.pair i j).unpair.2 = f i j
  rw [Nat.unpair_pair]

def bind (μ : Law) (ν : ℕ → Law) : Law where
  supp := (μ.supp.sigma (fun i => (ν i).supp)).map pair
  w := together (fun i j => μ.w i * (ν i).w j)
  pos := by
    intro k hk
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp hij
    rw [together_pair]
    exact mul_nonneg (μ.pos _ hi) ((ν _).pos _ hj)
  total := by
    rw [Finset.sum_map,Finset.sum_sigma]
    simp only [together_pair,← Finset.mul_sum,Law.total,mul_one]

theorem avg_bind (μ : Law) (ν : ℕ → Law) (f : ℕ → ℕ → ℝ) :
    (μ.bind ν).avg (together f) = μ.avg (fun i => (ν i).avg (f i)) := by
  unfold avg bind
  dsimp only
  rw [Finset.sum_map,Finset.sum_sigma]
  simp only [together_pair,mul_assoc,Finset.mul_sum]

theorem bind_mem {μ : Law} {ν : ℕ → Law} {k : ℕ} (h : k ∈ (μ.bind ν).supp) :
    ∃ i j, i ∈ μ.supp ∧ j ∈ (ν i).supp ∧ k = pair ⟨i,j⟩ := by
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_map.mp h
  obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp hij
  exact ⟨i,j,hi,hj,rfl⟩

end Law

theorem Game.expose {n : ℕ} {x y a b : ℝ} (g : Game (n+1) x y a b) :
    ∃ (ν : Law) (u A B : ℕ → ℝ), ν.avg u ≤ x ∧ ν.avg A = a ∧ ν.avg B = b ∧
      ∀ j ∈ ν.supp, Game n y (u j) (A j) (B j) := by
  cases g with
  | node ν u A B _ _ hm step => exact ⟨ν,u,A,B,hm,rfl,rfl,step⟩

theorem Game.flatten {n : ℕ} {x y : ℝ} (μ : Law) (z a b : ℕ → ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : μ.avg z ≤ x)
    (step : ∀ i ∈ μ.supp, Game (n+1) (z i) y (a i) (b i)) :
    Game (n+1) x y (μ.avg a) (μ.avg b) := by
  let : Nonempty Law := ⟨μ⟩
  have hs := fun i hi => (step i hi).expose
  choose! ν u A B h using hs
  have avgA : (μ.bind ν).avg (Law.together A) = μ.avg a := by
    rw [Law.avg_bind]
    unfold Law.avg
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (μ.w i * ·) (h i hi).2.1
  have avgB : (μ.bind ν).avg (Law.together B) = μ.avg b := by
    rw [Law.avg_bind]
    unfold Law.avg
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (μ.w i * ·) (h i hi).2.2.1
  rw [← avgA,← avgB]
  apply Game.node (μ.bind ν) (Law.together u) _ _ hx hy
  · rw [Law.avg_bind]
    exact (μ.mono (fun i hi => (h i hi).1)).trans hm
  · intro k hk
    obtain ⟨i,j,hi,hj,rfl⟩ := Law.bind_mem hk
    rw [Law.together_pair,Law.together_pair,Law.together_pair]
    exact (h i hi).2.2.2 j hj

end
end Sharp

namespace Sharp
noncomputable section

def pick (s : Bool) (u v : ℝ) := if s then u else v

structure Row where
  μ : Law
  alt : ℕ → ℝ
  pos : ∀ i ∈ μ.supp, 0 ≤ alt i
  total : ∑ i ∈ μ.supp, alt i = 1

namespace Row

def p (r : Row) (s : Bool) (i : ℕ) := pick s (r.alt i) (r.μ.w i)
def q (r : Row) (s : Bool) (i : ℕ) := pick s (r.μ.w i) (r.alt i)

theorem p_pos (r : Row) (s : Bool) {i : ℕ} (hi : i ∈ r.μ.supp) : 0 ≤ r.p s i := by
  cases s
  · exact r.μ.pos i hi
  · exact r.pos i hi

theorem q_pos (r : Row) (s : Bool) {i : ℕ} (hi : i ∈ r.μ.supp) : 0 ≤ r.q s i := by
  cases s
  · exact r.pos i hi
  · exact r.μ.pos i hi

theorem p_total (r : Row) (s : Bool) : ∑ i ∈ r.μ.supp, r.p s i = 1 := by
  cases s
  · exact r.μ.total
  · exact r.total

theorem q_total (r : Row) (s : Bool) : ∑ i ∈ r.μ.supp, r.q s i = 1 := by
  cases s
  · exact r.total
  · exact r.μ.total

def increment (r : Row) (x : ℝ) (i : ℕ) := x*r.alt i / r.μ.w i

theorem inc_pos (r : Row) {x : ℝ} (hx : 0 ≤ x) {i : ℕ} (hi : i ∈ r.μ.supp) :
    0 ≤ r.increment x i :=
  div_nonneg (mul_nonneg hx (r.pos _ hi)) (r.μ.pos _ hi)

theorem inc_mean (r : Row) {x : ℝ} (hx : 0 ≤ x) : r.μ.avg (r.increment x) ≤ x := by
  calc
    _ ≤ ∑ i ∈ r.μ.supp, x*r.alt i := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : r.μ.w i = 0
      · rw [h,zero_mul]; exact mul_nonneg hx (r.pos _ hi)
      · exact (mul_div_cancel₀ _ h).le
    _ = x := by rw [← Finset.mul_sum,r.total,mul_one]

end Row

inductive Tree : Type
| leaf
| node (s : Bool) (r : Row) (next : ℕ → Tree)

namespace Tree

def eval (F : ℝ → ℝ → ℝ → ℝ) : Tree → ℝ → ℝ → ℝ → ℝ
| leaf, P, Q, R => F P Q R
| node e r t, P, Q, R => ∑ i ∈ r.μ.supp,
    (t i).eval F (P*r.p e i) (Q*r.q e i) (R*r.μ.w i)

def cap (s : Bool) (P Q R : ℝ) := min P (pick s Q R)
def gap (s : Bool) (P Q R : ℝ) := |P - pick s Q R|

def tv (t : Tree) (s : Bool) := t.eval (gap s) 1 1 1 / 2

def obs (t : Tree) (s e : Bool) (x y : ℝ) :=
  t.eval (cap s) (pick e x y) (pick e y x) 1

theorem obs_swap (t : Tree) (s e : Bool) (x y : ℝ) :
    t.obs s (!e) y x = t.obs s e x y := by
  cases e <;> rfl

theorem identity (t : Tree) (s : Bool) (P Q R : ℝ) :
    t.eval (gap s) P Q R + 2*t.eval (cap s) P Q R = P + pick s Q R := by
  induction t generalizing P Q R with
  | leaf =>
    unfold eval gap cap
    rcases le_total P (pick s Q R) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  | node e r t ih =>
    rw [eval,eval,Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ i ∈ r.μ.supp, (P*r.p e i + pick s (Q*r.q e i) (R*r.μ.w i)) :=
        Finset.sum_congr rfl fun i _ => ih i _ _ _
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,r.p_total,mul_one]
        cases s
        · change P + ∑ i ∈ r.μ.supp, R*r.μ.w i = P + R
          rw [← Finset.mul_sum,r.μ.total,mul_one]
        · change P + ∑ i ∈ r.μ.supp, Q*r.q e i = P + Q
          rw [← Finset.mul_sum,r.q_total,mul_one]

theorem obs_initial (t : Tree) (s e : Bool) : t.obs s e 1 1 = 1 - t.tv s := by
  have he : pick e 1 1 = 1 := by cases e <;> rfl
  have hs : pick s 1 1 = 1 := by cases s <;> rfl
  rw [obs, he, tv]
  have hh := t.identity s 1 1 1
  rw [hs] at hh
  linarith

theorem scale (t : Tree) (s : Bool) {m : ℝ} (hm : 0 ≤ m) (P Q R : ℝ) :
    t.eval (cap s) (m*P) (m*Q) (m*R) = m*t.eval (cap s) P Q R := by
  induction t generalizing P Q R with
  | leaf =>
    rw [eval,eval,cap,cap,mul_min_of_nonneg _ _ hm]
    cases s <;> rfl
  | node e r t ih =>
    rw [eval,eval,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc,mul_assoc m Q,mul_assoc m R]
    exact ih i _ _ _

theorem vanished (t : Tree) (s k : Bool) {x : ℝ} (hx : 0 ≤ x) :
    t.eval (cap s) (pick k x 0) (pick k 0 x) 0 = 0 := by
  induction t generalizing x with
  | leaf =>
    cases k <;> cases s <;> simp [eval,cap,pick,hx]
  | node e r t ih =>
    rw [eval]
    apply Finset.sum_eq_zero
    intro i hi
    cases k
    · simpa [pick] using
        ih i (mul_nonneg hx (r.q_pos e hi))
    · simpa [pick] using
        ih i (mul_nonneg hx (r.p_pos e hi))

theorem obs_node {e : Bool} {r : Row} {t : ℕ → Tree} {x y : ℝ}
    (s : Bool) (hx : 0 ≤ x) (z : ℕ → ℝ)
    (hz : ∀ i ∈ r.μ.supp, r.μ.w i ≠ 0 → x*r.alt i = r.μ.w i*z i) :
    (node e r t).obs s e x y = r.μ.avg (fun i => (t i).obs s e (z i) y) := by
  rw [obs,eval,Law.avg]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hm : r.μ.w i = 0
  · rw [hm,zero_mul,one_mul]
    have hv := (t i).vanished s e (mul_nonneg hx (r.pos _ hi))
    cases e
    · change (t i).eval (cap s) (y*r.μ.w i) (x*r.alt i) 0 = 0
      rw [hm,mul_zero]; exact hv
    · change (t i).eval (cap s) (x*r.alt i) (y*r.μ.w i) 0 = 0
      rw [hm,mul_zero]; exact hv
  · rw [obs, ← scale _ _ (r.μ.pos i hi), one_mul,mul_one]
    have he := hz i hi hm
    cases e <;> simp [Row.p,Row.q,pick,
      he,mul_comm y]

theorem obs_increment (e : Bool) (r : Row) (t : ℕ → Tree) {x : ℝ} (y : ℝ)
    (s : Bool) (hx : 0 ≤ x) :
    (node e r t).obs s e x y =
      r.μ.avg (fun i => (t i).obs s e (r.increment x i) y) := by
  apply obs_node s hx
  intro i _ hi
  exact (mul_div_cancel₀ _ hi).symm

end Tree
end
end Sharp

namespace Sharp
noncomputable section

def mode : ℕ → Bool
| 0 => false
| n+1 => !mode n

namespace Tree

def cost : Tree → Bool → ℕ
| leaf, s => if s then 1 else 0
| node e r t, s =>
    r.μ.supp.sup (fun i => (t i).cost e) + if e = s then 0 else 1

def changes : Tree → ℕ
| leaf => 0
| node e r t => r.μ.supp.sup (fun i => (t i).cost e)

theorem turn_cost (t : Tree) (s : Bool) : mode (t.cost s) = s := by
  induction t generalizing s with
  | leaf => cases s <;> rfl
  | node e r t ih =>
    obtain ⟨i,_,he⟩ := r.μ.supp.exists_mem_eq_sup r.μ.nonempty (fun i => (t i).cost e)
    rw [cost, he]
    by_cases h : e = s
    · rw [ite_eq_left h, Nat.add_zero,ih,h]
    · rw [ite_eq_right h,mode,ih,Bool.eq_not_of_ne h,Bool.not_not]

theorem start_cost (t : Tree) {d : ℕ} (h : t.changes ≤ d) : t.cost (mode d) ≤ d := by
  cases t with
  | leaf =>
    cases d with
    | zero => exact le_rfl
    | succ d =>
      rw [cost]; split <;> omega
  | node e r t =>
    rw [changes] at h
    rw [cost]
    by_cases he : e = mode d
    · rwa [ite_eq_left he,Nat.add_zero]
    · rw [ite_eq_right he]
      have hne : r.μ.supp.sup (fun i => (t i).cost e) ≠ d := by
        intro heq
        apply he
        rw [← heq]
        obtain ⟨i,_,hh⟩ := r.μ.supp.exists_mem_eq_sup r.μ.nonempty (fun i => (t i).cost e)
        rw [hh,turn_cost]
      omega

def Regular : ℕ → Tree → Prop
| 0, leaf => True
| n+1, node e r t => e = mode (n+1) ∧ ∀ i ∈ r.μ.supp, Regular n (t i)
| _, _ => False

theorem Regular.cost_eq {n : ℕ} {t : Tree} (h : Regular n t) (s : Bool) :
    t.cost s = n + if mode n = s then 0 else 1 := by
  induction n generalizing t s with
  | zero =>
    cases t with
    | leaf => cases s <;> rfl
    | node e r t => exact False.elim h
  | succ n ih =>
    cases t with
    | leaf => exact False.elim h
    | node e r t =>
      obtain ⟨he,hc⟩ := h
      subst e
      obtain ⟨i,hi,hh⟩ := r.μ.supp.exists_mem_eq_sup r.μ.nonempty
        (fun i => (t i).cost (mode (n+1)))
      have hne : mode n ≠ mode (n+1) := by rw [mode]; cases mode n <;> decide
      rw [cost,hh,ih (hc i hi),ite_eq_right hne]

theorem Regular.changes_eq {n : ℕ} {t : Tree} (h : Regular n t) : t.changes = n := by
  have hc := h.cost_eq (mode n)
  rw [ite_eq_left rfl,Nat.add_zero] at hc
  cases n with
  | zero =>
    cases t with
    | leaf => rfl
    | node e r t => exact False.elim h
  | succ n =>
    cases t with
    | leaf => exact False.elim h
    | node e r t =>
      obtain ⟨he,_⟩ := h
      subst e
      rwa [cost,ite_eq_left rfl,Nat.add_zero] at hc

end Tree
end
end Sharp

namespace Sharp
noncomputable section
namespace Tree

def Reduced (d : ℕ) (t : Tree) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → ∃ a, t.obs true (mode d) x y ≤ a ∧
    Game d x y a (t.obs false (mode d) x y)

theorem Reduced.skip {d : ℕ} {t : Tree} (h : Reduced d t) : Reduced (d+1) t := by
  intro x y hx hy
  obtain ⟨a,ha,g⟩ := h y x hy hx
  rw [mode, obs_swap, obs_swap]
  exact ⟨a,ha,g.defer le_rfl⟩

theorem reduced_leaf (d : ℕ) : Reduced d leaf := by
  induction d with
  | zero =>
    intro x y hx hy
    exact ⟨min y x,le_rfl,Game.leaf hy hx⟩
  | succ d ih => exact ih.skip

theorem reduced_node (d : ℕ) (r : Row) (t : ℕ → Tree)
    (h : ∀ i ∈ r.μ.supp, Reduced d (t i)) :
    Reduced d (node (mode d) r t) := by
  intro x y hx hy
  let z := r.increment x
  let A := fun i => (t i).obs true (mode d) (z i) y
  let B := fun i => (t i).obs false (mode d) (z i) y
  have hs : ∀ i ∈ r.μ.supp, ∃ a, A i ≤ a ∧ Game d (z i) y a (B i) :=
    fun i hi => h i hi _ _ (r.inc_pos hx hi) hy
  choose! a ha using hs
  rw [obs_increment _ _ _ _ _ hx, obs_increment _ _ _ _ _ hx]
  change ∃ u, r.μ.avg A ≤ u ∧ Game d x y u (r.μ.avg B)
  have hu : r.μ.avg A ≤ r.μ.avg a := r.μ.mono fun i hi => (ha i hi).1
  cases d with
  | zero =>
    have hz : r.μ.avg a ≤ min y x := by
      apply le_min
      · have hm : r.μ.avg a ≤ r.μ.avg (fun _ => y) :=
          r.μ.mono fun i hi => (ha i hi).2.overlaps.2.2.1
        rwa [Law.const] at hm
      · exact (r.μ.mono (g := z) fun i hi => (ha i hi).2.overlaps.2.1).trans (r.inc_mean hx)
    have hb : r.μ.avg B = min y 1 := by
      rw [← r.μ.const (min y 1)]
      unfold Law.avg
      exact Finset.sum_congr rfl fun i hi => congrArg (r.μ.w i * ·) (ha i hi).2.zero.2
    rw [hb]
    exact ⟨_,hu.trans hz,Game.leaf hy hx⟩
  | succ n =>
    exact ⟨_,hu,Game.flatten r.μ z a B hx hy (r.inc_mean hx) (fun i hi => (ha i hi).2)⟩

theorem compress (t : Tree) : ∀ d, t.cost (mode d) ≤ d → Reduced d t := by
  induction t with
  | leaf => exact fun d _ => reduced_leaf d
  | node e r t ih =>
    intro d hd
    rw [cost] at hd
    by_cases he : e = mode d
    · subst e
      rw [ite_eq_left rfl, Nat.add_zero] at hd
      exact reduced_node d r t (fun i hi => ih i d (Finset.sup_le_iff.mp hd _ hi))
    rw [ite_eq_right he] at hd
    cases d with
    | zero => omega
    | succ n =>
      have hh : e = mode n := by
        have h' := Bool.eq_not_of_ne he
        rwa [mode,Bool.not_not] at h'
      subst e
      apply Reduced.skip
      exact reduced_node n r t (fun i hi =>
        ih i n (Finset.sup_le_iff.mp (Nat.le_of_succ_le_succ hd) _ hi))

theorem under (t : Tree) {d : ℕ} (hd : t.changes ≤ d) :
    Under d (t.tv true) (t.tv false) := by
  obtain ⟨a,ha,g⟩ := t.compress d (t.start_cost hd) 1 1 zero_le_one zero_le_one
  rw [obs_initial] at ha g
  refine ⟨d,1-a,le_rfl,by linarith,?_⟩
  rw [Achieves,sub_sub_cancel]
  exact g

end Tree
end
end Sharp

namespace Sharp
noncomputable section

namespace Law

def fresh (μ : Law) := μ.supp.sup id + 1

theorem fresh_out (μ : Law) : μ.fresh ∉ μ.supp := by
  intro h
  have hm := Finset.le_sup (f := id) h
  exact Nat.not_succ_le_self _ hm

theorem not_fresh (μ : Law) {i : ℕ} (hi : i ∈ μ.supp) : i ≠ μ.fresh := by
  intro he; subst i; exact μ.fresh_out hi

def addNull (μ : Law) : Law where
  supp := insert μ.fresh μ.supp
  w := fun i => if i = μ.fresh then 0 else μ.w i
  pos := by
    intro i hi
    rcases Finset.mem_insert.mp hi with h|h
    · rw [ite_eq_left h]
    · rw [ite_eq_right (μ.not_fresh h)]
      exact μ.pos i h
  total := by
    rw [Finset.sum_insert μ.fresh_out,ite_eq_left rfl,zero_add,← μ.total]
    exact Finset.sum_congr rfl fun i hi => ite_eq_right (μ.not_fresh hi)

theorem avg_addNull (μ : Law) (f : ℕ → ℝ) : μ.addNull.avg f = μ.avg f := by
  unfold avg addNull
  dsimp only
  rw [Finset.sum_insert μ.fresh_out,ite_eq_left rfl,zero_mul,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ite_eq_right (μ.not_fresh hi)]

def tilt (μ : Law) (x : ℝ) (z : ℕ → ℝ) (hx : 0 ≤ x) (hz : ∀ i ∈ μ.supp, 0 ≤ z i)
    (hm : μ.avg z ≤ x) : Row where
  μ := μ.addNull
  alt := fun i => if i = μ.fresh then 1-μ.avg z/x else μ.w i*z i/x
  pos := by
    intro i hi
    rcases Finset.mem_insert.mp hi with h|h
    · rw [ite_eq_left h]
      rcases eq_or_lt_of_le hx with h0|h0
      · rw [← h0,div_zero,sub_zero]; exact zero_le_one
      · exact sub_nonneg.mpr ((div_le_iff₀ h0).mpr (by simpa using hm))
    · rw [ite_eq_right (μ.not_fresh h)]
      exact div_nonneg (mul_nonneg (μ.pos _ h) (hz _ h)) hx
  total := by
    change ∑ i ∈ insert μ.fresh μ.supp, _ = 1
    rw [Finset.sum_insert μ.fresh_out,ite_eq_left rfl]
    have h : ∑ i ∈ μ.supp, (if i = μ.fresh then 1-μ.avg z/x else μ.w i*z i/x) = μ.avg z/x := by
      rw [avg,div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_right (μ.not_fresh hi),div_eq_mul_inv]
    rw [h,sub_add_cancel]

theorem tilt_ratio (μ : Law) (x : ℝ) (z : ℕ → ℝ) (hx : 0 ≤ x)
    (hz : ∀ i ∈ μ.supp, 0 ≤ z i) (hm : μ.avg z ≤ x)
    (i : ℕ) (hi : i ∈ μ.addNull.supp) (hi' : μ.addNull.w i ≠ 0) :
    x*(μ.tilt x z hx hz hm).alt i = μ.addNull.w i*z i := by
  rcases Finset.mem_insert.mp hi with h|h
  · exact False.elim (hi' (ite_eq_left h))
  change x*(if i = μ.fresh then 1-μ.avg z/x else μ.w i*z i/x) =
    (if i = μ.fresh then 0 else μ.w i)*z i
  rw [ite_eq_right (μ.not_fresh h),ite_eq_right (μ.not_fresh h)]
  rcases eq_or_lt_of_le hx with h0|h0
  · have hs : μ.w i*z i ≤ μ.avg z :=
      Finset.single_le_sum (f := fun j => μ.w j*z j)
        (fun j hj => mul_nonneg (μ.pos _ hj) (hz _ hj)) h
    rw [← h0,zero_mul]
    exact le_antisymm (mul_nonneg (μ.pos _ h) (hz _ h)) (hs.trans (hm.trans_eq h0.symm))
  · exact mul_div_cancel₀ _ h0.ne'

end Law

theorem realize_step {n : ℕ} (μ : Law) (z : ℕ → ℝ) {x y : ℝ} (hx : 0 ≤ x)
    (hz : ∀ i ∈ μ.supp, 0 ≤ z i) (hm : μ.avg z ≤ x)
    (t : ℕ → Tree) {i0 : ℕ} (_hi0 : i0 ∈ μ.supp) (s : Bool) :
    (Tree.node (mode (n+1)) (μ.tilt x z hx hz hm)
      (fun i => if i = μ.fresh then t i0 else t i)).obs s (mode (n+1)) x y =
      μ.avg (fun i => (t i).obs s (mode n) y (z i)) := by
  rw [Tree.obs_node s hx z (μ.tilt_ratio x z hx hz hm)]
  change μ.addNull.avg _ = μ.avg _
  rw [Law.avg_addNull]
  unfold Law.avg
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [ite_eq_right (μ.not_fresh hi),mode,Tree.obs_swap]

theorem Game.realize {n : ℕ} {x y a b : ℝ} (g : Game n x y a b) :
    ∃ t : Tree, Tree.Regular n t ∧
      t.obs true (mode n) x y = a ∧ t.obs false (mode n) x y = b := by
  induction g with
  | leaf hx hy => exact ⟨Tree.leaf,True.intro,rfl,rfl⟩
  | @node n x y μ z a b hx hy hm step ih =>
    let : Nonempty Tree := ⟨Tree.leaf⟩
    choose! t ht using ih
    obtain ⟨i0,hi0⟩ := μ.nonempty
    have hz : ∀ i ∈ μ.supp, 0 ≤ z i := fun i hi => (step i hi).pos.2
    let r := μ.tilt x z hx hz hm
    let next := fun i => if i = μ.fresh then t i0 else t i
    refine ⟨Tree.node (mode (n+1)) r next, ⟨rfl,?_⟩,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with he|he
      · unfold next
        rw [ite_eq_left he]
        exact (ht i0 hi0).1
      · unfold next
        rw [ite_eq_right (μ.not_fresh he)]
        exact (ht i he).1
    · apply (realize_step μ z hx hz hm t hi0 true).trans
      unfold Law.avg
      exact Finset.sum_congr rfl fun i hi => congrArg (μ.w i * ·) (ht _ hi).2.1
    · apply (realize_step μ z hx hz hm t hi0 false).trans
      unfold Law.avg
      exact Finset.sum_congr rfl fun i hi => congrArg (μ.w i * ·) (ht _ hi).2.2

theorem Achieves.realize {d : ℕ} {v V : ℝ} (g : Achieves d v V) :
    ∃ t : Tree, Tree.Regular d t ∧ t.tv true = v ∧ t.tv false = V := by
  unfold Achieves at g
  obtain ⟨t,ht,ha,hb⟩ := g.realize
  rw [Tree.obs_initial] at ha hb
  exact ⟨t,ht,by linarith,by linarith⟩

end
end Sharp

namespace Sharp
noncomputable section

def Row.two {p q : ℝ} (hp : UnitSeg p) (hq : UnitSeg q) : Row where
  μ := Law.both hp
  alt := (Law.both hq).w
  pos := (Law.both hq).pos
  total := (Law.both hq).total

theorem binary_ratio {x p u w : ℝ} (hp : UnitSeg p) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hm : mix p u w ≤ x) (hfull : p = 1 ∨ mix p u w = x) :
    ∃ q, UnitSeg q ∧ x*q = p*u ∧ (1-p ≠ 0 → x*(1-q) = (1-p)*w) := by
  have hn := mul_nonneg hp.1 hu
  have hn' := mul_nonneg (sub_nonneg.mpr hp.2) hw
  have hl : p*u ≤ x := (le_add_of_nonneg_right hn').trans hm
  have hx := hn.trans hl
  have he : x*(p*u/x) = p*u := by
    rcases eq_or_lt_of_le hx with h|h
    · rw [← h,zero_mul]
      linarith only [hn,hl,h]
    · exact mul_div_cancel₀ _ h.ne'
  refine ⟨p*u/x,⟨div_nonneg hn hx,?_⟩,he,?_⟩
  · rcases eq_or_lt_of_le hx with h|h
    · rw [← h,div_zero]; exact zero_le_one
    · exact (div_le_iff₀ h).mpr (by linarith)
  · intro h
    rcases hfull with h1|h1
    · exact False.elim (h (by rw [h1,sub_self]))
    · rw [mul_sub,mul_one,he]
      unfold mix at h1
      linarith

namespace Tree

def Binary : Tree → Prop
| leaf => True
| node _ r t => r.μ.supp = {0,1} ∧ ∀ i ∈ r.μ.supp, Binary (t i)

def branch {p q : ℝ} (n : ℕ) (hp : UnitSeg p) (hq : UnitSeg q) (l r : Tree) : Tree :=
  node (mode (n+1)) (Row.two hp hq) (fun i => if i=0 then l else r)

theorem branch_obs {n : ℕ} {p q u w x y : ℝ} (hp : UnitSeg p) (hq : UnitSeg q)
    (l r : Tree) (s : Bool) (hx : 0 ≤ x)
    (h1 : x*q = p*u) (h2 : 1-p ≠ 0 → x*(1-q) = (1-p)*w) :
    (branch n hp hq l r).obs s (mode (n+1)) x y =
      mix p (l.obs s (mode n) y u) (r.obs s (mode n) y w) := by
  have he : ∀ i ∈ (Row.two hp hq).μ.supp, (Row.two hp hq).μ.w i ≠ 0 →
      x*(Row.two hp hq).alt i = (Row.two hp hq).μ.w i * atTwo u w i := by
    intro i _ h
    change atTwo p (1-p) i ≠ 0 at h
    change x * atTwo q (1-q) i = atTwo p (1-p) i * atTwo u w i
    by_cases hi : i = 0
    · simpa [atTwo,hi] using h1
    · simp only [atTwo,ite_eq_right hi] at h ⊢
      exact h2 h
  rw [branch, obs_node s hx _ he]
  change (Law.both hp).avg _ = _
  rw [← Law.avg_both hp]
  apply congrArg (Law.both hp).avg
  funext i
  by_cases hi : i = 0
  · simp only [atTwo,hi,ite_eq_left,mode,obs_swap]
  · simp only [atTwo,ite_eq_right hi,mode,obs_swap]

end Tree

def Implements (n : ℕ) (x y a b : ℝ) : Prop :=
  ∃ t : Tree, Tree.Regular n t ∧ t.Binary ∧
    t.obs true (mode n) x y = a ∧ t.obs false (mode n) x y = b

theorem Implements.join {n : ℕ} {x y p u w a b A B : ℝ}
    (hp : UnitSeg p) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hm : mix p u w ≤ x) (hfull : p = 1 ∨ mix p u w = x)
    (gl : Implements n y u a b) (gr : Implements n y w A B) :
    Implements (n+1) x y (mix p a A) (mix p b B) := by
  obtain ⟨q,hq,h1,h2⟩ := binary_ratio hp hu hw hm hfull
  obtain ⟨l,hl,hbl,hla,hlb⟩ := gl
  obtain ⟨r,hr,hbr,hra,hrb⟩ := gr
  have hx := ((mix_same p 0).symm.le.trans (mix_le hp.1 hp.2 hu hw)).trans hm
  refine ⟨Tree.branch n hp hq l r,⟨rfl,?_⟩,⟨rfl,?_⟩,?_,?_⟩
  · intro i _
    dsimp only
    split
    · exact hl
    · exact hr
  · intro i _
    dsimp only
    split
    · exact hbl
    · exact hbr
  · rw [Tree.branch_obs hp hq l r true hx h1 h2,hla,hra]
  · rw [Tree.branch_obs hp hq l r false hx h1 h2,hlb,hrb]

theorem BinaryGame.realize {n : ℕ} {x y a b : ℝ} (g : BinaryGame n x y a b) :
    Implements n x y a b := by
  induction g with
  | leaf hx hy => exact ⟨Tree.leaf,True.intro,True.intro,rfl,rfl⟩
  | @defer n x y z a b g h ih =>
    have hz := g.toGame.pos.2
    simpa only [mix_same] using Implements.join (p := 1)
      ⟨zero_le_one,le_rfl⟩ hz hz ((mix_same 1 z).le.trans h) (Or.inl rfl) ih ih
  | join hp g1 g2 he h1 h2 =>
    exact Implements.join hp g1.toGame.pos.2 g2.toGame.pos.2 he.le (Or.inr he) h1 h2

theorem BinaryAchieves.realize {d : ℕ} {v V : ℝ} (g : BinaryAchieves d v V) :
    ∃ t : Tree, Tree.Regular d t ∧ t.Binary ∧ t.tv true = v ∧ t.tv false = V := by
  obtain ⟨t,ht,hb,ha,hc⟩ := BinaryGame.realize g
  rw [Tree.obs_initial] at ha hc
  exact ⟨t,ht,hb,by linarith,by linarith⟩

end
end Sharp

namespace Sharp
noncomputable section

namespace Tree

theorem gap_nonneg (t : Tree) (s : Bool) (P Q R : ℝ) :
    0 ≤ t.eval (gap s) P Q R := by
  induction t generalizing P Q R with
  | leaf => exact abs_nonneg _
  | node e r t ih =>
    rw [eval]
    exact Finset.sum_nonneg fun i _ => ih i _ _ _

theorem cap_nonneg (t : Tree) (s : Bool) {P Q R : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hr : 0 ≤ R) : 0 ≤ t.eval (cap s) P Q R := by
  induction t generalizing P Q R with
  | leaf =>
    cases s
    · exact le_min hp hr
    · exact le_min hp hq
  | node e r t ih =>
    rw [eval]
    exact Finset.sum_nonneg fun i hi => ih i (mul_nonneg hp (r.p_pos e hi))
      (mul_nonneg hq (r.q_pos e hi)) (mul_nonneg hr (r.μ.pos _ hi))

theorem tv_unit (t : Tree) (s : Bool) : UnitSeg (t.tv s) := by
  have hh := t.identity s 1 1 1
  have hs : pick s 1 1 = 1 := by cases s <;> rfl
  rw [hs] at hh
  rw [tv]
  have hn := t.cap_nonneg s zero_le_one zero_le_one zero_le_one
  exact ⟨div_nonneg (t.gap_nonneg s 1 1 1) (by norm_num), by linarith⟩

theorem no_change_witness {v : ℝ} (hv : UnitSeg v) :
    ∃ t : Tree, t.Binary ∧ t.changes = 0 ∧ t.tv true = v ∧ t.tv false = 0 := by
  let r := Row.two (p := 1) ⟨zero_le_one,le_rfl⟩ (unit_flip hv)
  let t := Tree.node false r (fun _ => leaf)
  refine ⟨t,⟨rfl,fun _ _ => True.intro⟩,?_,?_,?_⟩
  · change r.μ.supp.sup (fun _ => leaf.cost false) = 0
    exact Nat.eq_zero_of_le_zero (Finset.sup_le (fun _ _ => le_rfl))
  · unfold t tv
    rw [eval]
    change (∑ i ∈ ({0,1} : Finset ℕ), _) / 2 = v
    rw [Finset.sum_pair (by decide : (0:ℕ) ≠ 1)]
    simp [eval,gap,r,Row.two,Row.p,Row.q,Law.both,pick,atTwo,abs_of_nonneg hv.1]
  · unfold t tv
    rw [eval]
    change (∑ i ∈ ({0,1} : Finset ℕ), _) / 2 = 0
    rw [Finset.sum_pair (by decide : (0:ℕ) ≠ 1)]
    simp [eval,gap,r,Row.two,Row.p,Law.both,pick,atTwo]

end Tree

def Formula (d : ℕ) (v V : ℝ) : Prop :=
  match d with
  | 0 => V = 0
  | 1 => V = v
  | 2 => V = 2*v-v^2
  | n+3 =>
    if v = 0 then V = 0
    else if 1/2 ≤ v then V = 2*v-v^2
    else ∃ a b, Pair v a b ∧ V = value (n+2) (n+1) v a b ∧
      ∀ a' b', Pair v a' b' → value (n+2) (n+1) v a' b' ≤ V

def KernelPeak (d : ℕ) (v V : ℝ) : Prop :=
  (∀ t : Tree, t.changes ≤ d → t.tv true ≤ v → t.tv false ≤ V) ∧
  ∃ t : Tree, t.Binary ∧ t.changes = d ∧ (d = 0 ∨ Tree.Regular d t) ∧
    t.tv true = v ∧ t.tv false = V

theorem Peak.kernel {d : ℕ} {v V : ℝ} (H : Peak d v V) (g : BinaryAchieves d v V) :
    KernelPeak d v V := by
  obtain ⟨t,ht,hb,hv,hV⟩ := g.realize
  refine ⟨?_,t,hb,ht.changes_eq,Or.inr ht,hv,hV⟩
  intro u hu hv'
  obtain ⟨n,w,hn,hw,gg⟩ := u.under hu
  exact H.2 _ ⟨n,w,hn,hw.trans hv',gg⟩

theorem kernel_none {v : ℝ} (hv : UnitSeg v) : KernelPeak 0 v 0 := by
  obtain ⟨t,hb,hd,hv',hV⟩ := Tree.no_change_witness hv
  refine ⟨?_,t,hb,hd,Or.inl rfl,hv',hV⟩
  intro u hu hg
  obtain ⟨n,w,hn,hw,gg⟩ := u.under hu
  exact (exact_no_moves hv.1).2 _ ⟨n,w,hn,hw.trans hg,gg⟩

theorem finite_switch (d : ℕ) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ∃ V, Formula d v V ∧ KernelPeak d v V := by
  have H : UnitSeg v := ⟨hv,hv'⟩
  match d with
  | 0 => exact ⟨0,rfl,kernel_none H⟩
  | 1 => exact ⟨v,rfl,(exact_one H).kernel (binary_one H)⟩
  | 2 => exact ⟨_,rfl,(exact_two H).kernel (binary_two H)⟩
  | n + 3 =>
    by_cases hz : v = 0
    · subst v
      exact ⟨0,by simp [Formula],(exact_zero (by omega)).kernel
        ((binary_one ⟨le_rfl,zero_le_one⟩).pad (by omega))⟩
    by_cases hh : 1/2 ≤ v
    · exact ⟨2*v-v^2,by rw [Formula,ite_eq_right hz,ite_eq_left hh],
        (exact_high (by omega) hh hv').kernel ((binary_two H).pad (by omega))⟩
    have hv0 : 0 < v := lt_of_le_of_ne hv (Ne.symm hz)
    obtain ⟨a,b,hp,hs,hmax⟩ := exact_low n hv0 (le_of_not_ge hh)
    refine ⟨_,?_,hs.kernel (binary_family n hv0 hp)⟩
    rw [Formula,ite_eq_right hz,ite_eq_right hh]
    exact ⟨a,b,hp,rfl,hmax⟩

def frontier (d : ℕ) (v : ℝ) :=
  if h : 0 ≤ v ∧ v ≤ 1 then Classical.choose (finite_switch d v h.1 h.2) else 0

theorem frontier_spec (d : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Formula d v (frontier d v) ∧ KernelPeak d v (frontier d v) := by
  rw [frontier,dite_eq_left (show 0 ≤ v ∧ v ≤ 1 from ⟨hv,hv'⟩)]
  exact Classical.choose_spec (finite_switch d v hv hv')

theorem tv_bound (t : Tree) (d : ℕ) (hd : t.changes ≤ d) :
    t.tv false ≤ frontier d (t.tv true) :=
  (frontier_spec d (t.tv_unit true).1 (t.tv_unit true).2).2.1 t hd le_rfl

theorem binary_attains (d : ℕ) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ∃ t : Tree, t.Binary ∧ t.changes = d ∧ (d = 0 ∨ Tree.Regular d t) ∧
      t.tv true = v ∧ t.tv false = frontier d v :=
  (frontier_spec d hv hv').2.2

end
end Sharp

namespace Sharp
noncomputable section

def first : List Bool → Bool
| [] => false
| e :: _ => e

def count : List Bool → ℕ
| [] => 0
| e :: es => count es + if e = first es then 0 else 1

theorem count_mode (es : List Bool) : mode (count es) = first es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [count,first]
    by_cases he : e = first es
    · rwa [ite_eq_left he,Nat.add_zero,he]
    · rw [ite_eq_right he,mode,ih]
      exact (Bool.eq_not_of_ne he).symm

namespace Tree

def Follows : List Bool → Tree → Prop
| [], leaf => True
| e :: es, node s r t => s = e ∧ ∀ i ∈ r.μ.supp, Follows es (t i)
| _, _ => False

theorem Follows.cost_eq {es : List Bool} {t : Tree} (h : Follows es t) (s : Bool) :
    t.cost s = count es + if first es = s then 0 else 1 := by
  induction es generalizing t s with
  | nil =>
    cases t with
    | leaf => cases s <;> rfl
    | node e r t => exact False.elim h
  | cons e es ih =>
    cases t with
    | leaf => exact False.elim h
    | node b r t =>
      obtain ⟨he,ht⟩ := h
      subst b
      obtain ⟨i,hi,hh⟩ := r.μ.supp.exists_mem_eq_sup r.μ.nonempty (fun i => (t i).cost e)
      rw [cost,hh,ih (ht i hi),count,first]
      simp only [eq_comm (a := first es) (b := e)]

theorem Follows.changes_eq {es : List Bool} {t : Tree} (h : Follows es t) :
    t.changes = count es := by
  have hc := h.cost_eq (first es)
  rw [ite_eq_left rfl,Nat.add_zero] at hc
  cases es with
  | nil =>
    cases t with
    | leaf => rfl
    | node _ _ _ => exact False.elim h
  | cons e es =>
    cases t with
    | leaf => exact False.elim h
    | node b r t =>
      obtain ⟨he,_⟩ := h
      subst b
      rwa [first,cost,ite_eq_left rfl,Nat.add_zero] at hc

def EquivGap (u t : Tree) : Prop :=
  ∀ (s : Bool) (P Q R : ℝ), u.eval (gap s) P Q R = t.eval (gap s) P Q R

theorem EquivGap.tv_eq {u t : Tree} (h : EquivGap u t) (s : Bool) : u.tv s = t.tv s := by
  rw [tv,tv,h]

theorem EquivGap.node {e : Bool} {r : Row} {u t : ℕ → Tree}
    (h : ∀ i ∈ r.μ.supp, EquivGap (u i) (t i)) :
    EquivGap (Tree.node e r u) (Tree.node e r t) := by
  intro s P Q R
  rw [eval,eval]
  exact Finset.sum_congr rfl fun i hi => h i hi s _ _ _

theorem gap_zero (t : Tree) (s : Bool) : t.eval (gap s) 0 0 0 = 0 := by
  induction t with
  | leaf => cases s <;> simp [eval,gap,pick]
  | node e r t ih =>
    rw [eval]
    exact Finset.sum_eq_zero fun i _ => by simp only [zero_mul,ih]

def blank := Row.two (p := 1) (q := 1) ⟨zero_le_one,le_rfl⟩ ⟨zero_le_one,le_rfl⟩

theorem blank_insert (u : Tree) (e : Bool) :
    EquivGap (node e blank (fun _ => u)) u := by
  intro s P Q R
  rw [eval]
  change (∑ i ∈ ({0,1} : Finset ℕ), _) = _
  rw [Finset.sum_pair (by decide : (0:ℕ) ≠ 1)]
  cases e <;> simp [blank,Row.two,Row.p,Row.q,Law.both,pick,atTwo,gap_zero]

theorem embed (es : List Bool) : ∀ t : Tree, Regular (count es) t → t.Binary →
    ∃ u, Follows es u ∧ u.Binary ∧ EquivGap u t := by
  induction es with
  | nil =>
    intro t h hb
    cases t with
    | leaf => exact ⟨leaf,True.intro,hb,fun _ _ _ _ => rfl⟩
    | node _ _ _ => exact False.elim h
  | cons e es ih =>
    intro t h hb
    have he := count_mode (e :: es)
    rw [count] at h he
    by_cases h1 : e = first es
    · rw [ite_eq_left h1,Nat.add_zero] at h
      obtain ⟨u,hu,hb',hg⟩ := ih t h hb
      exact ⟨node e blank (fun _ => u),⟨rfl,fun _ _ => hu⟩,⟨rfl,fun _ _ => hb'⟩,
        fun s P Q R => (blank_insert u e s P Q R).trans (hg s P Q R)⟩
    · rw [ite_eq_right h1] at h he
      cases t with
      | leaf => exact False.elim h
      | node b r t =>
        obtain ⟨hm,ht⟩ := h
        obtain ⟨hr,hbt⟩ := hb
        let : Nonempty Tree := ⟨leaf⟩
        have hi := fun i hmem => ih (t i) (ht i hmem) (hbt i hmem)
        choose! u hu using hi
        exact ⟨node b r u,⟨hm.trans he,fun i hmem => (hu i hmem).1⟩,
          ⟨hr,fun i hmem => (hu i hmem).2.1⟩,
          EquivGap.node (fun i hmem => (hu i hmem).2.2)⟩

theorem prescribed_zero {es : List Bool} {e : Bool} {v : ℝ}
    (h0 : count (e :: es) = 0) (hv : UnitSeg v) :
    ∃ t : Tree, Follows (e :: es) t ∧ t.Binary ∧ t.tv true = v ∧ t.tv false = 0 := by
  have he : e = false := by
    have hm := count_mode (e :: es)
    rw [h0] at hm
    exact hm.symm
  subst e
  rw [count] at h0
  have hs : count es = 0 := by omega
  obtain ⟨u,hu,hb,hg⟩ := embed es leaf (by rw [hs]; exact True.intro) True.intro
  let r := Row.two (p := 1) ⟨zero_le_one,le_rfl⟩ (unit_flip hv)
  let t := node false r (fun _ => leaf)
  have hh : EquivGap (node false r (fun _ => u)) t := EquivGap.node fun _ _ => hg
  refine ⟨node false r (fun _ => u),⟨rfl,fun _ _ => hu⟩,⟨rfl,fun _ _ => hb⟩,?_,?_⟩
  · rw [hh.tv_eq]
    unfold t tv
    rw [eval]
    change (∑ i ∈ ({0,1} : Finset ℕ), _) / 2 = v
    rw [Finset.sum_pair (by decide : (0:ℕ) ≠ 1)]
    simp [eval,gap,r,Row.two,Row.p,Row.q,Law.both,pick,atTwo,abs_of_nonneg hv.1]
  · rw [hh.tv_eq]
    unfold t tv
    rw [eval]
    change (∑ i ∈ ({0,1} : Finset ℕ), _) / 2 = 0
    rw [Finset.sum_pair (by decide : (0:ℕ) ≠ 1)]
    simp [eval,gap,r,Row.two,Row.p,Law.both,pick,atTwo]

end Tree

theorem fixed_mask (es : List Bool) (hne : es ≠ []) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (∀ t : Tree, Tree.Follows es t → t.tv true ≤ v → t.tv false ≤ frontier (count es) v) ∧
    ∃ t : Tree, Tree.Follows es t ∧ t.Binary ∧
      t.tv true = v ∧ t.tv false = frontier (count es) v := by
  have h := frontier_spec (count es) hv hv'
  refine ⟨fun t ht hv0 => h.2.1 t ht.changes_eq.le hv0,?_⟩
  obtain ⟨t,hb,_,hreg,ht,hV⟩ := h.2.2
  rcases hreg with h0|hr
  · have hf := h.1
    rw [h0] at hf
    change frontier 0 v = 0 at hf
    rw [h0,hf]
    cases es with
    | nil => exact False.elim (hne rfl)
    | cons e es => exact Tree.prescribed_zero h0 ⟨hv,hv'⟩
  · obtain ⟨u,hu,hbu,hg⟩ := Tree.embed es t hr hb
    exact ⟨u,hu,hbu,(hg.tv_eq true).trans ht,(hg.tv_eq false).trans hV⟩

end
end Sharp

namespace Sharp
noncomputable section

theorem frontier_mono {e d : ℕ} {w v : ℝ} (he : e ≤ d)
    (hw : 0 ≤ w) (hwv : w ≤ v) (hv : v ≤ 1) :
    frontier e w ≤ frontier d v := by
  obtain ⟨t,_,ht,_,h1,h2⟩ := binary_attains e w hw (hwv.trans hv)
  exact h2.ge.trans ((frontier_spec d (hw.trans hwv) hv).2.1 t
    (ht.le.trans he) (h1.le.trans hwv))

theorem quarter (t : Tree) : t.tv false ≤ t.tv true + 1/4 := by
  obtain ⟨d,w,_,hw,g⟩ := t.under (le_refl _)
  unfold Achieves at g
  have h := g.large (l := 1) zero_le_one le_rfl
  linarith only [h,hw]

theorem quarter_sharp :
    ∃ t : Tree, t.Binary ∧ Tree.Regular 2 t ∧ t.tv false - t.tv true = 1/4 := by
  obtain ⟨t,hr,hb,h1,h2⟩ := (binary_two (v := 1/2) ⟨by norm_num,by norm_num⟩).realize
  exact ⟨t,hb,hr,by linarith⟩

theorem T_upper (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : T k t ≤ k/2 := by
  apply (T_anti k ht).trans_eq
  simp [T,root_zero]

theorem frontier_linear (d : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    frontier d v ≤ d*v := by
  have h := (frontier_spec d hv hv').1
  match d with
  | 0 =>
    rw [Formula] at h
    simp [h]
  | 1 =>
    rw [Formula] at h
    simp [h]
  | 2 =>
    rw [Formula] at h
    rw [h]
    norm_num
    linarith [sq_nonneg v]
  | n+3 =>
    rw [Formula] at h
    by_cases hz : v = 0
    · rw [ite_eq_left hz] at h
      rw [h]
      positivity
    rw [ite_eq_right hz] at h
    by_cases hh : 1/2 ≤ v
    · rw [ite_eq_left hh] at h
      rw [h,Nat.cast_add]
      have hn : 0 ≤ (n:ℝ)*v := by positivity
      norm_num
      linarith [sq_nonneg v]
    rw [ite_eq_right hh] at h
    obtain ⟨a,b,H,he,_⟩ := h
    rw [he,value,mul_comm v]
    apply mul_le_mul_of_nonneg_right _ hv
    have ha := T_upper (n+2) H.apos.le
    have hb := T_upper (n+1) H.bpos.le
    push_cast at ha hb ⊢
    linarith

theorem tv_linear (t : Tree) : t.tv false ≤ t.changes*t.tv true :=
  (tv_bound t _ le_rfl).trans (frontier_linear _ (t.tv_unit true).1 (t.tv_unit true).2)

end
end Sharp

namespace Sharp
noncomputable section

structure Mean (I : Type) where
  live : I → Prop
  dom : (I → ℝ) → Prop
  avg : (I → ℝ) → ℝ
  const : ∀ a, dom (fun _ => a) ∧ avg (fun _ => a) = a
  add : ∀ {f g}, dom f → dom g →
    dom (fun i => f i + g i) ∧ avg (fun i => f i + g i) = avg f + avg g
  scale : ∀ (a : ℝ) {f}, dom f →
    dom (fun i => a * f i) ∧ avg (fun i => a * f i) = a * avg f
  mono : ∀ {f g}, dom f → dom g → (∀ i, live i → f i ≤ g i) → avg f ≤ avg g

namespace Mean

def point : Mean Unit where
  live _ := True
  dom _ := True
  avg f := f ()
  const _ := ⟨True.intro,rfl⟩
  add _ _ := ⟨True.intro,rfl⟩
  scale _ {_} _ := ⟨True.intro,rfl⟩
  mono _ _ h := h () True.intro

def finite (μ : Law) : Mean ℕ where
  live i := i ∈ μ.supp
  dom _ := True
  avg f := μ.avg f
  const a := ⟨True.intro,μ.const a⟩
  add _ _ := ⟨True.intro,μ.add _ _⟩
  scale _ {_} _ := ⟨True.intro,μ.scale _ _⟩
  mono _ _ h := μ.mono h

theorem lin {I : Type} {μ : Mean I} {f g u : I → ℝ} {l m b : ℝ}
    (hf : μ.dom f) (hg : μ.dom g) (hu : μ.dom u)
    (h : ∀ i, μ.live i → l*f i - g i ≤ b + m*u i) :
    l*μ.avg f - μ.avg g ≤ b + m*μ.avg u := by
  obtain ⟨ha,ea⟩ := μ.scale l hf
  obtain ⟨hb,eb⟩ := μ.scale (-1) hg
  obtain ⟨hc,ec⟩ := μ.scale m hu
  obtain ⟨hd,ed⟩ := μ.const b
  obtain ⟨hl,el⟩ := μ.add ha hb
  obtain ⟨hr,er⟩ := μ.add hd hc
  have H := μ.mono hl hr (fun i hi => by simpa only [neg_one_mul,← sub_eq_add_neg] using h i hi)
  rw [el,er,ea,eb,ec,ed] at H
  linarith

end Mean

inductive AnyGame : ℕ → ℝ → ℝ → ℝ → ℝ → Prop
| leaf {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    AnyGame 0 Y X (min X Y) (min X 1)
| node {I : Type} {n : ℕ} {x y : ℝ} (μ : Mean I) (z a b : I → ℝ)
    (hz : μ.dom z) (ha : μ.dom a) (hb : μ.dom b)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (mean : μ.avg z ≤ x)
    (step : ∀ i, μ.live i → AnyGame n y (z i) (a i) (b i)) :
    AnyGame (n+1) x y (μ.avg a) (μ.avg b)

def AnyAchieves (d : ℕ) (v V : ℝ) := AnyGame d 1 1 (1-v) (1-V)

theorem Game.arbitrary {n : ℕ} {x y a b : ℝ} (g : Game n x y a b) :
    AnyGame n x y a b := by
  induction g with
  | leaf hx hy => exact AnyGame.leaf hx hy
  | node μ z a b hx hy hm _ ih =>
    exact AnyGame.node (Mean.finite μ) z a b True.intro True.intro True.intro hx hy hm ih

theorem AnyAchieves.pad {n d : ℕ} {v V : ℝ} (h : AnyAchieves n v V) (hd : n ≤ d) :
    AnyAchieves d v V := by
  induction hd with
  | refl => exact h
  | step _ ih =>
    exact AnyGame.node Mean.point (fun _ => 1) (fun _ => 1-v) (fun _ => 1-V)
      True.intro True.intro True.intro zero_le_one zero_le_one le_rfl (fun _ _ => ih)

namespace AnyGame

theorem pos {n : ℕ} {x y a b : ℝ} (g : AnyGame n x y a b) : 0 ≤ x ∧ 0 ≤ y := by
  cases g with
  | leaf hx hy => exact ⟨hy,hx⟩
  | node _ _ _ _ _ _ _ hx hy _ _ => exact ⟨hx,hy⟩

theorem zero {x y a b : ℝ} (g : AnyGame 0 x y a b) :
    a = min y x ∧ b = min y 1 := by
  cases g
  exact ⟨rfl,rfl⟩

theorem large {l x y a b : ℝ} {n : ℕ}
    (g : AnyGame n x y a b) (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    l*a-b ≤ l^2/4*x*y := by
  induction g with
  | leaf hx hy => exact Game.leaf_large hl hl1 hx hy
  | @node I n x y μ z a b hz ha hb hx hy hm step ih =>
    have hs : l*μ.avg a-μ.avg b ≤ 0 + (l^2/4*y)*μ.avg z :=
      Mean.lin ha hb hz fun i hi => by simpa only [zero_add] using ih i hi
    have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ l^2/4*y by positivity)
    linarith

theorem one {x y a b c : ℝ} (g : AnyGame 1 x y a b) (hc : 0 ≤ c) :
    (1+2*c)*a-b ≤ last c x y := by
  cases g with
  | @node I n x y μ z a b hz ha hb hx hy hm step =>
    have hh : ∀ i, μ.live i → (1+2*c)*a i-b i ≤ last c (z i) y := by
      intro i hi
      have gi := step i hi
      rw [gi.zero.1,gi.zero.2]
      exact Game.leaf_last gi.pos.2 gi.pos.1
    let k := 1+2*c-1/max 1 y
    have hk : 0 ≤ k := Game.last_factor_nonneg hc
    rcases le_total x y with h|h
    · have hl : (1+2*c)*μ.avg a-μ.avg b ≤ 0 + k*μ.avg z := by
        apply Mean.lin ha hb hz
        intro i hi
        apply (hh i hi).trans
        rw [last,zero_add,mul_comm k]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) hk
      rw [last,min_eq_left h,mul_comm x]
      rw [zero_add] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left hm hk)
    · have hl : (1+2*c)*μ.avg a-μ.avg b ≤ y*k + 0*μ.avg z := by
        apply Mean.lin ha hb hz
        intro i hi
        apply (hh i hi).trans
        rw [last,zero_mul,add_zero]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) hk
      rw [last,min_eq_right h]
      simpa only [zero_mul,add_zero] using hl

theorem two {a b r : ℝ} (g : AnyGame 2 1 1 a b) (hr : 1/2 ≤ r) :
    (2*r)*a-b ≤ r^2 := by
  cases g with
  | node μ z a b hz ha hb hx hy hm step =>
    have hl : (2*r)*μ.avg a-μ.avg b ≤ 0 + r^2*μ.avg z := by
      apply Mean.lin ha hb hz
      intro i hi
      have h := (step i hi).one (c := r-1/2) (by linarith)
      rw [show 1 + 2*(r-1/2) = 2*r by ring] at h
      apply h.trans
      have hz0 := (step i hi).pos.2
      rw [last,show 1 + 2*(r-1/2) = 2*r by ring,zero_add]
      rcases le_total (z i) 1 with h1|h1
      · rw [min_eq_right h1,max_eq_left h1,div_one]
        nlinarith only [mul_nonneg hz0 (sq_nonneg (r-1))]
      · rw [min_eq_left h1,max_eq_right h1,one_mul]
        have hz' : 0 < z i := by linarith
        field_simp
        nlinarith only [sq_nonneg (r*z i-1)]
    linarith only [hl,mul_le_mul_of_nonneg_left hm (sq_nonneg r)]

theorem move {i j n : ℕ} {x y a b c v : ℝ} (g : AnyGame (n+1) x y a b)
    (hc : 0 ≤ c) (H : Cert i j c (x-1) (y-1) v)
    (child : ∀ z A B w, AnyGame n y z A B → Cert i j c (z-1) (y-1) w →
      (1+2*c)*A-B ≤ shift c (z-1) (y-1)+w) :
    (1+2*c)*a-b ≤ shift c (x-1) (y-1)+v := by
  obtain ⟨hx,hy⟩ := g.pos
  obtain ⟨h,m,he,hm,hl⟩ := H.support hc (by linarith) (by linarith)
  cases g with
  | node μ z A B hz hA hB _ _ hu step =>
    have hs : (1+2*c)*μ.avg A-μ.avg B ≤
        (shift c (-1) (y-1)+h-m) + (m+c+1/4)*μ.avg z := by
      apply Mean.lin hA hB hz
      intro i hi
      apply (child (z i) _ _ _ (step i hi) (hl (z i-1))).trans_eq
      unfold shift; ring
    unfold shift at hs ⊢
    linarith only [he,hs,mul_le_mul_of_nonneg_left hu hm]

theorem bound {n : ℕ} {x y a b c v : ℝ} (g : AnyGame (n+2) x y a b)
    (hc : 0 ≤ c) (H : Cert (plus n) (minus n) c (x-1) (y-1) v) :
    (1+2*c)*a-b ≤ shift c (x-1) (y-1)+v := by
  induction n generalizing x y a b v with
  | zero =>
    apply g.move hc H
    intro z A B w child hw
    obtain ⟨hy,hz⟩ := child.pos
    have hh := Cert.base (c := c) (x := z-1) (y := y-1) (v := w) hw
      (by linarith) (by linarith)
    rw [show 1+(y-1) = y by ring,show 1+(z-1) = z by ring] at hh
    exact (child.one hc).trans hh
  | succ n ih =>
    rw [plus_next,minus_next] at H
    apply g.move hc H
    intro z A B w child hw
    obtain ⟨hy,hz⟩ := child.pos
    rw [shift_swap]
    exact ih child (hw.previous hc (by linarith) (by linarith))

end AnyGame

theorem AnyAchieves.dual {n : ℕ} {v V c q m : ℝ} (g : AnyAchieves (n+2) v V)
    (hc : 0 ≤ c) (H : Cover (plus n) (minus n) c 0 q m) :
    V-(1+2*c)*v ≤ q := by
  have h0 : Cert (plus n) (minus n) c (1-1) (1-1) q := by
    rw [sub_self,Cert,ite_eq_left ⟨zero_le_one,zero_le_one⟩]
    simpa using H.bound 0
  unfold AnyAchieves at g
  have hb := g.bound hc h0
  unfold shift at hb
  linarith only [hb]

end
end Sharp

namespace Sharp
noncomputable section

theorem AnyAchieves.parabola {d : ℕ} {v w W : ℝ} (g : AnyAchieves d w W)
    (hv : v ≤ 1) (h : d = 2 ∨ 1/2 ≤ v) :
    W ≤ 2*v-v^2 + 2*(1-v)*(w-v) := by
  unfold AnyAchieves at g
  rcases le_total (1/2) v with hh|hh
  · have hs := g.large (l := 2*(1-v)) (by linarith) (by linarith)
    linarith only [hs]
  rcases h with h|h
  · subst d
    have hs := g.two (r := 1-v) (by linarith)
    linarith only [hs]
  · have hs := g.large (l := 2*(1-v)) (by linarith) (by linarith)
    linarith only [hs]

theorem level_sum (n : ℕ) :
    ((plus n : ℕ):ℝ) + ((minus n : ℕ):ℝ) = 2*(n:ℝ)+1 := by
  rcases level_cases n with hh|hh <;> rw [hh.1,hh.2] <;> push_cast <;> ring

theorem T_at_zero (n : ℕ) : T n 0 = n/2 := by simp [T,root_zero]

theorem zero_cover (n : ℕ) :
    Cover (plus n) (minus n) (((n:ℝ)+1)/2) 0 0 (1/4+T (plus n) 0-((n:ℝ)+1)/2) := by
  have he : T (plus n) 0 + T (minus n) 0 = (n:ℝ)+1/2 := by
    rw [T_at_zero,T_at_zero]
    linarith only [level_sum n]
  constructor
  · intro a ha _
    rw [abs_zero] at ha
    unfold D
    linarith only [mul_le_mul_of_nonneg_right (T_anti (plus n) ha) ha]
  · intro b hb _
    rw [abs_zero] at hb
    unfold D
    linarith only [mul_le_mul_of_nonneg_right (T_anti (minus n) hb) hb,
      congrArg (fun x => b*x) he]

theorem price_le {n : ℕ} {v a b : ℝ} (hp : Pair v a b) :
    1+2*price (plus n) (minus n) a b ≤ ((n+2:ℕ):ℝ) := by
  have ha : 0 ≤ P (plus n) a := div_nonneg (root_nonneg _ _) (sq_nonneg _)
  have hb : 0 ≤ P (minus n) b := div_nonneg (root_nonneg _ _) (sq_nonneg _)
  unfold price
  push_cast
  linarith only [ha,hb,level_sum n,T_upper (plus n) hp.apos.le,T_upper (minus n) hp.bpos.le]

theorem finite_le_frontier {d : ℕ} {v V : ℝ} (hv : UnitSeg v) (g : Achieves d v V) :
    V ≤ frontier d v := by
  obtain ⟨t,ht,h1,h2⟩ := g.realize
  exact h2.ge.trans ((frontier_spec d hv.1 hv.2).2.1 t ht.changes_eq.le h1.le)

theorem supporting_line (d : ℕ) {v : ℝ} (hv : UnitSeg v) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ d ∧ ∀ w W, AnyAchieves d w W →
      W ≤ frontier d v + l*(w-v) := by
  have hs := (frontier_spec d hv.1 hv.2).1
  match d with
  | 0 =>
    refine ⟨0,le_rfl,by simp,?_⟩
    intro w W g
    unfold AnyAchieves at g
    have h := g.zero.2
    rw [min_self] at h
    rw [Formula] at hs
    linarith
  | 1 =>
    refine ⟨1,zero_le_one,by simp,?_⟩
    intro w W g
    unfold AnyAchieves at g
    have h := g.one (c := 0) le_rfl
    norm_num [last] at h
    rw [Formula] at hs
    linarith
  | 2 =>
    refine ⟨2*(1-v),by linarith [hv.2],by norm_num; linarith [hv.1],?_⟩
    intro w W g
    rw [Formula] at hs
    rw [hs]
    exact g.parabola hv.2 (Or.inl rfl)
  | n+3 =>
    rw [Formula] at hs
    by_cases hz : v = 0
    · rw [ite_eq_left hz] at hs
      refine ⟨((n+3:ℕ):ℝ),by positivity,le_rfl,?_⟩
      intro w W g
      have h := g.dual (by positivity) (zero_cover (n+1))
      rw [hs,hz]
      push_cast at h ⊢
      linarith only [h]
    rw [ite_eq_right hz] at hs
    by_cases hh : 1/2 ≤ v
    · rw [ite_eq_left hh] at hs
      refine ⟨2*(1-v),by linarith [hv.2],?_,?_⟩
      · push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · intro w W g
        rw [hs]
        exact g.parabola hv.2 (Or.inr hh)
    have h0 := lt_of_le_of_ne hv.1 (Ne.symm hz)
    obtain ⟨a,b,hp,he⟩ := exists_matching (plus (n+1)) (minus (n+1)) h0 (le_of_not_ge hh)
    have hi : plus (n+1) ≠ 0 := (plus_pos _).ne'
    have hj : minus (n+1) ≠ 0 := by rw [minus_next]; omega
    have hc := price_nonneg (plus (n+1)) (minus (n+1)) hp
    refine ⟨1+2*price (plus (n+1)) (minus (n+1)) a b,by positivity,price_le hp,?_⟩
    intro w W g
    have hd := g.dual hc (matched_cover hi hj hp he)
    have hbound := finite_le_frontier hv (attainable (n+1) h0 hp)
    linarith only [hbound,hd,match_value h0 hp he]

theorem any_upper {e d : ℕ} {v w W : ℝ} (g : AnyAchieves e w W)
    (hd : e ≤ d) (hw : w ≤ v) (hv : UnitSeg v) : W ≤ frontier d v := by
  obtain ⟨l,hl,_,hs⟩ := supporting_line d hv
  linarith only [hs w W (g.pad hd),mul_le_mul_of_nonneg_left hw hl]

theorem attain_frontier {d : ℕ} {v : ℝ} (hd : 1 ≤ d) (hv : UnitSeg v) :
    BinaryAchieves d v (frontier d v) := by
  have hs := (frontier_spec d hv.1 hv.2).1
  match d with
  | 0 => omega
  | 1 =>
    rw [Formula] at hs
    rw [hs]; exact binary_one hv
  | 2 =>
    rw [Formula] at hs
    rw [hs]; exact binary_two hv
  | n+3 =>
    rw [Formula] at hs
    by_cases hz : v = 0
    · rw [ite_eq_left hz] at hs
      rw [hs,hz]
      exact (binary_one ⟨le_rfl,zero_le_one⟩).pad (by omega)
    rw [ite_eq_right hz] at hs
    by_cases hh : 1/2 ≤ v
    · rw [ite_eq_left hh] at hs
      rw [hs]; exact (binary_two hv).pad (by omega)
    rw [ite_eq_right hh] at hs
    obtain ⟨a,b,hp,he,_⟩ := hs
    rw [he]
    exact binary_family n (lt_of_le_of_ne hv.1 (Ne.symm hz)) hp

theorem any_game_exact {d : ℕ} {v : ℝ} (hd : 1 ≤ d) (hv : UnitSeg v) :
    AnyAchieves d v (frontier d v) ∧
    ∀ n w W, n ≤ d → w ≤ v → AnyAchieves n w W → W ≤ frontier d v :=
  ⟨Game.arbitrary (attain_frontier hd hv).ordinary,fun _ _ _ hn hw g => any_upper g hn hw hv⟩

theorem scalar_support (d : ℕ) {v : ℝ} (hv : UnitSeg v) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ d ∧ ∀ w, UnitSeg w →
      frontier d w ≤ frontier d v + l*(w-v) := by
  obtain ⟨l,hl,hl',hs⟩ := supporting_line d hv
  refine ⟨l,hl,hl',?_⟩
  intro w hw
  obtain ⟨t,_,ht,_,h1,h2⟩ := binary_attains d w hw.1 hw.2
  obtain ⟨n,u,hn,hu,g⟩ := t.under ht.le
  have hh : AnyAchieves n u (t.tv false) := Game.arbitrary g
  have h := hs u _ (hh.pad hn)
  rw [h2] at h
  linarith only [h,mul_le_mul_of_nonneg_left (hu.trans h1.le) hl]

theorem frontier_concave (d : ℕ) {p v w : ℝ} (hp : UnitSeg p)
    (hv : UnitSeg v) (hw : UnitSeg w) :
    mix p (frontier d v) (frontier d w) ≤ frontier d (mix p v w) := by
  obtain ⟨l,_,_,h⟩ := scalar_support d
    (show UnitSeg (mix p v w) from mix_between hp hv.1 hw.1 hv.2 hw.2)
  apply (mix_le hp.1 hp.2 (h v hv) (h w hw)).trans_eq
  unfold mix; ring

theorem frontier_lipschitz (d : ℕ) {w v : ℝ} (hw : 0 ≤ w) (h : w ≤ v) (hv : v ≤ 1) :
    frontier d v - frontier d w ≤ d*(v-w) := by
  obtain ⟨l,_,hl,hs⟩ := scalar_support d (v := w) ⟨hw,h.trans hv⟩
  linarith only [hs v ⟨hw.trans h,hv⟩,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h)]

end
end Sharp

namespace Sharp
noncomputable section

theorem T_support {i : ℕ} {t s : ℝ} (hi : i ≠ 0)
    (ht : UnitSeg t) (hs : UnitSeg s) (ht0 : 0 < t) (hs0 : 0 < s) :
    T i s ≤ T i t + intercept i t*(1/s-1/t) := by
  have h := D_tangent (c := 0) (z := 0) hi ht ht0 hs
    (by rw [abs_zero]; exact ht.1) (by rw [abs_zero]; exact hs.1)
  unfold D slope at h
  rw [zero_div] at h
  have he : s*(intercept i t*(1/s-1/t)) = P i t*(t-s) := by
    unfold intercept; field_simp
  apply le_of_mul_le_mul_left _ hs0
  linarith only [he,h]

theorem T_support_strict {i : ℕ} {t s : ℝ} (hi : i ≠ 0)
    (ht : UnitSeg t) (hs : UnitSeg s) (h' : s < t) (hs0 : 0 < s) :
    T i s < T i t + intercept i t*(1/s-1/t) := by
  have ht0 := hs0.trans h'
  have h := D_left (c := 0) (z := 0) hi ht hs h' (by rw [abs_zero]; exact hs.1)
  unfold D slope at h
  rw [zero_div] at h
  have he : s*(intercept i t*(1/s-1/t)) = P i t*(t-s) := by
    unfold intercept; field_simp
  apply lt_of_mul_lt_mul_left _ hs0.le
  linarith only [he,h]

theorem optimizer_unique (i j : ℕ) (hi : i ≠ 0) (hj : j ≠ 0)
    {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) :
    ∃! p : ℝ × ℝ, Pair v p.1 p.2 ∧
      ∀ a b, Pair v a b → value i j v a b ≤ value i j v p.1 p.2 := by
  obtain ⟨a,b,hp,he⟩ := exists_matching i j hv hv'
  have ha : UnitSeg a := ⟨hp.apos.le,hp.amax⟩
  have hb : UnitSeg b := ⟨hp.bpos.le,hp.bmax⟩
  have hu {u w : ℝ} (h : Pair v u w) :
      T i u ≤ T i a + intercept i a*(1/u-1/a) ∧
      T j w ≤ T j b + intercept i a*(1/w-1/b) ∧
      intercept i a*(1/u+1/w) = intercept i a*(1/a+1/b) := by
    refine ⟨T_support hi ha ⟨h.apos.le,h.amax⟩ hp.apos h.apos,?_,?_⟩
    · rw [he]
      exact T_support hj hb ⟨h.bpos.le,h.bmax⟩ hp.bpos h.bpos
    · rw [h.harmonic,hp.harmonic]
  refine ⟨(a,b),⟨hp,?_⟩,?_⟩
  · intro u w h
    obtain ⟨hh1,hh2,hh3⟩ := hu h
    exact mul_le_mul_of_nonneg_left (by dsimp; linarith only [hh1,hh2,hh3]) hv.le
  · rintro ⟨u,w⟩ ⟨h,hmax⟩
    change Pair v u w at h
    obtain ⟨hh1,hh2,hh3⟩ := hu h
    have heq := le_of_mul_le_mul_left (hmax a b hp) hv
    change 3/2 + T i a + T j b ≤ 3/2 + T i u + T j w at heq
    have hua : a ≤ u := by
      apply le_of_not_gt
      intro hx
      have hs := T_support_strict hi ha ⟨h.apos.le,h.amax⟩ hx h.apos
      linarith only [hs,hh2,hh3,heq]
    have hwb : b ≤ w := by
      apply le_of_not_gt
      intro hx
      have hs := T_support_strict hj hb ⟨h.bpos.le,h.bmax⟩ hx h.bpos
      rw [← he] at hs
      linarith only [hs,hh1,hh3,heq]
    have ha' := div_le_div_of_nonneg_left zero_le_one hp.apos hua
    have hb' := div_le_div_of_nonneg_left zero_le_one hp.bpos hwb
    apply Prod.ext
    · apply le_antisymm _ hua
      have hr : 1/a ≤ 1/u := by linarith only [hp.harmonic,h.harmonic,hb']
      simpa only [one_mul] using (div_le_div_iff₀ hp.apos h.apos).mp hr
    · apply le_antisymm _ hwb
      have hr : 1/b ≤ 1/w := by linarith only [hp.harmonic,h.harmonic,ha']
      simpa only [one_mul] using (div_le_div_iff₀ hp.bpos h.bpos).mp hr

def floorRatio (d : ℕ) (v : ℝ) :=
  match d with
  | 0 => (0:ℝ)
  | 1 => 1
  | 2 => 2-v
  | n+3 => 3/2 + T (n+2) (2*v) + T (n+1) (2*v)

theorem floorRatio_cont (d : ℕ) : Continuous (floorRatio d) := by
  match d with
  | 0 => exact continuous_const
  | 1 => exact continuous_const
  | 2 => exact continuous_const.sub continuous_id
  | n+3 =>
    have h : Continuous (fun v : ℝ => 2*v) := continuous_const.mul continuous_id
    exact (continuous_const.add ((T_cont (n+2)).comp h)).add ((T_cont (n+1)).comp h)

theorem floorRatio_zero (d : ℕ) : floorRatio d 0 = d := by
  match d with
  | 0 => simp [floorRatio]
  | 1 => simp [floorRatio]
  | 2 => simp [floorRatio]
  | n+3 =>
    simp only [floorRatio,mul_zero,T_at_zero]
    push_cast
    ring

theorem floorRatio_le (d : ℕ) {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) :
    floorRatio d v ≤ frontier d v/v := by
  have ht : UnitSeg v := ⟨hv.le, by linarith⟩
  have h := (frontier_spec d ht.1 ht.2).1
  rw [le_div_iff₀ hv]
  match d with
  | 0 => rw [Formula] at h; simp [floorRatio,h]
  | 1 => rw [Formula] at h; simp [floorRatio,h]
  | 2 => rw [Formula] at h; rw [floorRatio,h]; exact le_of_eq (by ring)
  | n+3 =>
    have hp : Pair v (2*v) (2*v) :=
      ⟨by positivity,by linarith,by positivity,by linarith,by field_simp; ring⟩
    rw [mul_comm,floorRatio]
    exact finite_le_frontier ht (family n hv hp)

open Filter Set
open scoped Topology

theorem ratio_limit (d : ℕ) :
    Tendsto (fun v : ℝ => frontier d v / v) (𝓝[>] 0) (𝓝 (d:ℝ)) := by
  have hf := (floorRatio_cont d).tendsto 0
  rw [floorRatio_zero] at hf
  have hs : Ioc 0 (1/2:ℝ) ∈ 𝓝[>] 0 := Ioc_mem_nhdsGT (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hf.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds
  · exact eventually_of_mem hs fun _ h => floorRatio_le d h.1 h.2
  · exact eventually_of_mem hs fun _ h => (div_le_iff₀ h.1).mpr
      (frontier_linear d h.1.le (by linarith [h.2]))

theorem small_tv_sharp (d : ℕ) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ t : Tree, t.Binary ∧ t.changes = d ∧ 0 < t.tv true ∧ t.tv true < δ ∧
      ((d:ℝ)-ε)*t.tv true < t.tv false := by
  have h := (ratio_limit d).eventually_const_lt (show (d:ℝ)-ε < d by linarith)
  have hm : Ioo 0 (min δ 1) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (lt_min hd zero_lt_one)
  obtain ⟨v,hv,h0,h'⟩ := (h.and (eventually_mem_set.mpr hm)).exists
  obtain ⟨t,hb,ht,_,h1,h2⟩ := binary_attains d v h0.le (h'.le.trans (min_le_right _ _))
  refine ⟨t,hb,ht,?_⟩
  rw [h1,h2]
  exact ⟨h0,h'.trans_le (min_le_left _ _),(lt_div_iff₀ h0).mp hv⟩

end
end Sharp

#check Sharp.finite_switch
#check Sharp.tv_bound
#check Sharp.fixed_mask
#check Sharp.any_game_exact
#check Sharp.optimizer_unique
#check Sharp.ratio_limit

#print axioms Sharp.finite_switch
#print axioms Sharp.tv_bound
#print axioms Sharp.binary_attains
#print axioms Sharp.fixed_mask
#print axioms Sharp.any_game_exact
#print axioms Sharp.exact_low
#print axioms Sharp.optimizer_unique
#print axioms Sharp.supporting_line
#print axioms Sharp.ratio_limit
#print axioms Sharp.small_tv_sharp
#print axioms Sharp.frontier_concave
#print axioms Sharp.frontier_lipschitz
#print axioms Sharp.quarter
#print axioms Sharp.quarter_sharp
#print axioms Sharp.Game.realize
#print axioms Sharp.Tree.compress
#print axioms Sharp.Game.bound
#print axioms Sharp.Cover.previous
#print axioms Sharp.Cover.no_anti
#print axioms Sharp.contact
