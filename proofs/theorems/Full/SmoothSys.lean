import Full.Bump
import Full.World
import Full.Rates

open MeasureTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

variable {m : ℕ}

theorem SmoothFun.compl {Λ : ℝ} {g : Cub m → ℝ} (h : SmoothFun m Λ g) : SmoothFun m Λ fun x => 1 - g x := by
  obtain ⟨⟨G, hG, e⟩, hl⟩ := h
  refine ⟨⟨fun z => 1 - G z, contDiff_const.sub hG, fun x => congrArg (1 - ·) (e x)⟩, fun x y => ?_⟩
  have : 1 - g x - (1 - g y) = -(g x - g y) := by ring
  rw [this, abs_neg]; exact hl x y

theorem bn_smooth {P : Cub m → ℝ} (hP : SmoothFun m (10 * m / 3) P) (i : Fin 2) : SmoothFun m (10 * m / 3) fun x => bn (P x) i := by
  fin_cases i
  · exact hP.compl
  · exact hP

theorem obs_entries {P : Cub m → ℝ} {v : Cub m → Fin 2 → Fin 2 → ℝ} (hP : SmoothFun m (10 * m / 3) P)
    (hv : ∀ o a, SmoothFun m (10 * m / 3) fun x => v x o a) :
    Entries (SmoothFun m (10 * m / 3)) Single fun x => obsS (P x) (v x) :=
  ⟨fun i => bn_smooth hP i, fun o => ⟨fun _ => smooth_const 0, fun a => ⟨fun i => bn_smooth (hv o a) i, fun _ => trivial⟩⟩⟩

theorem act_entries {e : Cub m → Fin 2 → ℝ} (he : ∀ o, SmoothFun m (10 * m / 3) fun x => e x o) :
    Entries (SmoothFun m (10 * m / 3)) Single fun x => actS (e x) :=
  ⟨fun _ => smooth_const 0, fun o => ⟨fun i => bn_smooth (he o) i, fun _ => ⟨fun _ => smooth_const 0, fun _ => trivial⟩⟩⟩

theorem bn_meas {Y : Type*} [MeasurableSpace Y] {P : Y → ℝ} (hP : Measurable P) : Measurable fun y => bn (P y) := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact measurable_const.sub hP
  · exact hP

theorem obsS_meas {Y : Type*} [MeasurableSpace Y] {P : Y → ℝ} {v : Y → Fin 2 → Fin 2 → ℝ} (hP : Measurable P)
    (hv : ∀ o a, Measurable fun y => v y o a) : Measurable fun y => obsS (P y) (v y) := by
  refine (bn_meas hP).prodMk (Measurable.of_eval fun o => ?_)
  refine (measurable_const (a := (0 : Fin 2 → ℝ))).prodMk (Measurable.of_eval fun a => ?_)
  exact (bn_meas (hv o a)).prodMk measurable_const

theorem actS_meas {Y : Type*} [MeasurableSpace Y] {e : Y → Fin 2 → ℝ} (he : ∀ o, Measurable fun y => e y o) :
    Measurable fun y => actS (e y) := by
  refine (measurable_const (a := (0 : Fin 2 → ℝ))).prodMk (Measurable.of_eval fun o => ?_)
  refine (bn_meas (he o)).prodMk measurable_const

def qS (m : ℕ) : Dyn (Cub m) Single :=
  constRule false _ (obsS (1/2) qV) (obsS_rows ⟨by norm_num, by norm_num⟩ fun o a => by
    unfold qV; fin_cases a <;> constructor <;> norm_num)

theorem qS_entries : Entries (SmoothFun m (10 * m / 3)) Single (qS m).tab :=
  obs_entries (smooth_const _) fun _ _ => smooth_const _

theorem qS_advice : advice (S := Report) (K := fun _ => 0) (qS m) = fun _ _ => 0 := by
  funext x h
  have e : ∀ a : Fin 2, succ Report (fun _ => 0) (obsS (1/2) qV) h a = qV h.1 a := fun a => rfl
  refine le_antisymm (Finset.min'_le _ _ ?_) (Fin.zero_le _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro b
  change qV h.1 b ≤ qV h.1 0
  unfold qV
  fin_cases b <;> norm_num

structure Cst where
  K : ℝ
  one : 1 ≤ K
  hd : ∀ y ≤ (2:ℝ), |deriv Real.smoothTransition y| ≤ K ∧ (y ≤ 0 → deriv Real.smoothTransition y = 0)

namespace Cst
variable (κ : Cst)

def A : ℝ := 1 / (64 * κ.K)

theorem A_pos : 0 < κ.A := by have := κ.one; unfold A; positivity
theorem A_le : κ.A ≤ 1/64 := by
  have := κ.one; unfold A
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
theorem A_K : κ.A * (16 * κ.K) ≤ 10/3 := by
  have := κ.one
  have e : κ.A * (16 * κ.K) = 1/4 := by unfold A; field_simp; norm_num
  rw [e]; norm_num

def am (x : Cub m) : ℝ := κ.A * amp x

theorem am_nonneg (x : Cub m) : 0 ≤ κ.am x := mul_nonneg κ.A_pos.le (amp_unit x).1
theorem am_le (x : Cub m) : κ.am x ≤ κ.A := mul_le_of_le_one_right κ.A_pos.le (amp_unit x).2
theorem am_le' (x : Cub m) : κ.am x ≤ 1/8 := (κ.am_le x).trans (κ.A_le.trans (by norm_num))

variable {κ}
variable {s : (Fin m → Bool) → ℝ} (hs : ∀ c, Sgn (s c)) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1/10)
include hs

theorem sP : SmoothFun m (10 * m / 3) fun x : Cub m => wP (s (cellOf (pt x))) (κ.am x) := by
  have A0 := κ.A_pos
  have h := row_smooth (m := m) κ.one κ.hd A0.le κ.A_K (1/2) (fun c => s c * κ.A / 4) (fun _ => 0) (fun _ => 0) (fun c => by
    simp only [abs_zero, mul_zero, add_zero]
    rcases hs c with h | h | h <;> rw [h]
    · simp; exact A0.le
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith)
  refine cast (congrArg _ (funext fun x => ?_)) h
  unfold wP am; ring

theorem sE (o : Fin 2) : SmoothFun m (10 * m / 3) fun x : Cub m => wE (s (cellOf (pt x))) (κ.am x) o := by
  have A0 := κ.A_pos
  have A1 := κ.A_le
  have q : κ.A ^ 2 ≤ κ.A := by nlinarith
  have h := row_smooth (m := m) κ.one κ.hd A0.le κ.A_K (1/2) (fun c => -(so o * s c * κ.A / 4)) (fun c => s c ^ 2 * κ.A ^ 2 / 8) (fun _ => 0) (fun c => by
    have a1 : |-(so o * s c * κ.A / 4)| ≤ κ.A / 4 := by
      rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos A0, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      have t1 : |so o| = 1 := by unfold so; fin_cases o <;> simp
      have t2 : |s c| ≤ 1 := by rcases hs c with h | h | h <;> rw [h] <;> simp
      rw [t1, one_mul]; nlinarith
    have a2 : |s c ^ 2 * κ.A ^ 2 / 8| ≤ κ.A / 8 := by
      rw [abs_of_nonneg (by positivity)]
      have t2 : s c ^ 2 ≤ 1 := by rcases hs c with h | h | h <;> rw [h] <;> norm_num
      nlinarith [mul_le_mul_of_nonneg_right t2 (sq_nonneg κ.A)]
    simp only [abs_zero, mul_zero, add_zero]
    linarith)
  refine cast (congrArg _ (funext fun x => ?_)) h
  unfold wE am; ring

include δ0 δ1

theorem sV (o a : Fin 2) : SmoothFun m (10 * m / 3) fun x : Cub m => wV (s (cellOf (pt x))) δ (κ.am x) o a := by
  have A0 := κ.A_pos
  have A1 := κ.A_le
  have q : κ.A ^ 2 ≤ κ.A := by nlinarith
  have q4 : κ.A ^ 4 ≤ κ.A := by nlinarith [pow_le_one₀ (n := 3) A0.le (by linarith : κ.A ≤ 1)]
  let c2 : ℝ := ![-1/4 + δ, -δ] a
  let c4 : ℝ := ![1/32, -1/32] a
  have hc2 : |c2| ≤ 1/4 := by simp only [c2]; fin_cases a <;> simp <;> rw [abs_le] <;> constructor <;> linarith
  have hc4 : |c4| ≤ 1/32 := by simp only [c4]; fin_cases a <;> simp <;> norm_num
  have h := row_smooth (m := m) κ.one κ.hd A0.le κ.A_K (3/4) (fun c => -(so o * s c * κ.A / 4)) (fun c => (1 - s c ^ 2) * (c2 * κ.A ^ 2))
    (fun c => (1 - s c ^ 2) * (c4 * κ.A ^ 4)) (fun c => by
    have a1 : |-(so o * s c * κ.A / 4)| ≤ κ.A / 4 := by
      rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos A0, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      have t1 : |so o| = 1 := by unfold so; fin_cases o <;> simp
      have t2 : |s c| ≤ 1 := by rcases hs c with h | h | h <;> rw [h] <;> simp
      rw [t1, one_mul]; nlinarith
    have t : |1 - s c ^ 2| ≤ 1 := by rcases hs c with h | h | h <;> rw [h] <;> norm_num
    have a2 : |(1 - s c ^ 2) * (c2 * κ.A ^ 2)| ≤ 1/4 * κ.A := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg κ.A)]
      exact (mul_le_of_le_one_left (by positivity) t).trans (mul_le_mul hc2 q (sq_nonneg _) (by norm_num))
    have a4 : |(1 - s c ^ 2) * (c4 * κ.A ^ 4)| ≤ 1/32 * κ.A := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ.A ^ 4)]
      exact (mul_le_of_le_one_left (by positivity) t).trans (mul_le_mul hc4 q4 (by positivity) (by norm_num))
    linarith)
  refine cast (congrArg _ (funext fun x => ?_)) h
  simp only [c2, c4]
  unfold wV am
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> ring

end Cst

def dynS (κ : Cst) (s : (Fin m → Bool) → ℝ) (hs : ∀ c, Sgn (s c)) (δ : ℝ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1/10) : Dyn (Cub m) Single where
  tab x := obsS (wP (s (cellOf (pt x))) (κ.am x)) (wV (s (cellOf (pt x))) δ (κ.am x))
  meas := obsS_meas (Cst.sP hs).meas fun o a => (Cst.sV hs δ0 δ1 o a).meas
  rows x := by
    have h1 := wP_mem (hs (cellOf (pt x))) (κ.am_nonneg x) (κ.am_le' x)
    refine obsS_rows ⟨by linarith [h1.1], by linarith [h1.2]⟩ fun o a => ?_
    have h2 := wV_mem (hs (cellOf (pt x))) δ0 δ1 (κ.am_nonneg x) (κ.am_le' x) o a
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

def polS (κ : Cst) (s : (Fin m → Bool) → ℝ) (hs : ∀ c, Sgn (s c)) : Pol (Cub m) Single where
  tab x := actS (wE (s (cellOf (pt x))) (κ.am x))
  meas := actS_meas fun o => (Cst.sE hs o).meas
  rows x := actS_rows fun o => by
    have h1 := wE_mem (hs (cellOf (pt x))) (κ.am_nonneg x) (κ.am_le' x) o
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem inClass (κ : Cst) (s : (Fin m → Bool) → ℝ) (hs : ∀ c, Sgn (s c)) (δ : ℝ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1/10) :
    SmoothClass m volume (dynS κ s hs δ δ0 δ1) (polS κ s hs) :=
  ⟨rfl, obs_entries (Cst.sP hs) fun o a => Cst.sV hs δ0 δ1 o a, act_entries fun o => Cst.sE hs o,
    fun x => actS_floor fun o => wE_mem (hs _) (κ.am_nonneg x) (κ.am_le' x) o⟩

def vV (s δ b : ℝ) : ℝ := 1/5 + b ^ 2 * (4 - b ^ 2) / 32 - s ^ 2 * b ^ 2 / 16 - (1 - s ^ 2) * δ * b ^ 2

def vD (s δ b : ℝ) : ℝ := (1 - s ^ 2) * (b ^ 2 * (4 - b ^ 2) / 16 - 2 * δ * b ^ 2)

structure IsVal (m : ℕ) (W : Target (Cub m) Single) (ω : ℝ → ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ μ p π, 0 ≤ W μ p π
  val : ∀ (κ : Cst) (s : (Fin m → Bool) → ℝ) (hs : ∀ c, Sgn (s c)) (δ : ℝ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1/10),
    W volume (dynS κ s hs δ δ0 δ1) (polS κ s hs) = ∫ x, ω (s (cellOf (pt x))) δ (κ.am x)
  meas : Measurable fun y : ℝ × ℝ × ℝ => ω y.1 y.2.1 y.2.2
  bound : ∀ s, Sgn s → ∀ δ, 0 ≤ δ → δ ≤ 1/10 → ∀ b, 0 ≤ b → b ≤ 1/8 → |ω s δ b| ≤ 1
  drop : ∀ b, 0 ≤ b → b ≤ 1/8 → ∀ s, s = 1 ∨ s = -1 → b ^ 2 / 16 ≤ ω 0 0 b - ω s 0 b ∧ ω 0 0 b - ω s 0 b ≤ b ^ 2 / 4
  move : ∀ δ, 0 ≤ δ → ∀ b, 0 ≤ b → δ * b ^ 2 ≤ ω 0 0 b - ω 0 δ b

theorem isV (m : ℕ) : IsVal m (V .recorded (qS m)) vV where
  nonneg μ p π := tv_nonneg _ _
  val κ s hs δ δ0 δ1 := by
    refine (tv_shared volume _ _ _ _).trans (integral_congr_ae (.of_forall fun x => ?_))
    exact world_tv (hs _) δ0 δ1 (κ.am_nonneg x) (κ.am_le' x)
  meas := by unfold vV; fun_prop
  bound s hs δ δ0 δ1 b b0 b1 := by
    have q : b ^ 2 ≤ 1/64 := by nlinarith
    have q0 := sq_nonneg b
    have d0 : 0 ≤ δ * b ^ 2 := mul_nonneg δ0 q0
    have d1 : δ * b ^ 2 ≤ 1/64 := by nlinarith
    have r0 : 0 ≤ b ^ 2 * (4 - b ^ 2) := mul_nonneg q0 (by linarith)
    have r1 : b ^ 2 * (4 - b ^ 2) ≤ 1/4 := by nlinarith
    unfold vV
    rcases hs with rfl | rfl | rfl <;> rw [abs_le] <;> constructor <;> norm_num <;> linarith
  drop b b0 b1 s hs := by
    unfold vV
    have q0 := sq_nonneg b
    rcases hs with rfl | rfl <;> constructor <;> norm_num <;> linarith
  move δ δ0 b b0 := by unfold vV; norm_num

theorem isD (m : ℕ) : IsVal m (Loss (S := Report) (K := fun _ => 0) (advice (qS m))) vD where
  nonneg μ p π := loss_nonneg _ μ p π
  val κ s hs δ δ0 δ1 := by
    rw [qS_advice]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact world_loss (hs _) δ0 δ1 (κ.am_nonneg x) (κ.am_le' x)
  meas := by unfold vD; fun_prop
  bound s hs δ δ0 δ1 b b0 b1 := by
    have q : b ^ 2 ≤ 1/64 := by nlinarith
    have q0 := sq_nonneg b
    have d0 : 0 ≤ δ * b ^ 2 := mul_nonneg δ0 q0
    have d1 : δ * b ^ 2 ≤ 1/64 := by nlinarith
    have r0 : 0 ≤ b ^ 2 * (4 - b ^ 2) := mul_nonneg q0 (by linarith)
    have r1 : b ^ 2 * (4 - b ^ 2) ≤ 1/4 := by nlinarith
    unfold vD
    rcases hs with rfl | rfl | rfl <;> rw [abs_le] <;> constructor <;> norm_num <;> linarith
  drop b b0 b1 s hs := by
    unfold vD
    have q0 := sq_nonneg b
    have q : b ^ 2 ≤ 1/64 := by nlinarith
    rcases hs with rfl | rfl <;> constructor <;> norm_num <;> nlinarith
  move δ δ0 b b0 := by
    unfold vD
    have := mul_nonneg δ0 (sq_nonneg b)
    norm_num; linarith

theorem sgn0 : Sgn 0 := Or.inl rfl

def pT (κ : Cst) (m : ℕ) : Dyn (Cub m) Single := dynS κ (fun _ => 0) (fun _ => sgn0) 0 le_rfl (by norm_num)
def πT (κ : Cst) (m : ℕ) : Pol (Cub m) Single := polS κ (fun _ => 0) fun _ => sgn0

theorem IsVal.valT {W : Target (Cub m) Single} {ω : ℝ → ℝ → ℝ → ℝ} (h : IsVal m W ω) (κ : Cst) :
    W volume (pT κ m) (πT κ m) = ∫ x : Cub m, ω 0 0 (κ.am x) := h.val κ _ _ 0 _ _

end Full
