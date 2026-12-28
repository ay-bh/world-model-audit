import Full.Appendix.CubeInt
import Full.Appendix.CubeTab
import Full.SmoothSys

open MeasureTheory
open scoped ENNReal BigOperators Topology

noncomputable section
namespace Full

variable {m : ℕ}

theorem sq_bn {Λ : ℝ} {P : Cub m → ℝ} (hP : SmoothFun m Λ P) (i : Fin 2) : SmoothFun m Λ fun x => bn (P x) i := by
  fin_cases i
  · exact hP.compl
  · exact hP

theorem sq_obs {Λ : ℝ} (hΛ : 0 ≤ Λ) {P : Cub m → ℝ} {v : Cub m → Fin 2 → Fin 2 → ℝ} (hP : SmoothFun m Λ P)
    (hv : ∀ o a, SmoothFun m Λ fun x => v x o a) : Entries (SmoothFun m Λ) Single fun x => obsS (P x) (v x) :=
  ⟨fun i => sq_bn hP i, fun o => ⟨fun _ => sq_const hΛ 0, fun a => ⟨fun i => sq_bn (hv o a) i, fun _ => trivial⟩⟩⟩

theorem sq_act {Λ : ℝ} (hΛ : 0 ≤ Λ) {e : Cub m → Fin 2 → ℝ} (he : ∀ o, SmoothFun m Λ fun x => e x o) :
    Entries (SmoothFun m Λ) Single fun x => actS (e x) :=
  ⟨fun _ => sq_const hΛ 0, fun o => ⟨fun i => sq_bn (he o) i, fun _ => ⟨fun _ => sq_const hΛ 0, fun _ => trivial⟩⟩⟩

section
variable (hm : m ≠ 0) {s : (Fin m → Bool) → ℝ} (hs : ∀ c, Sgn (s c))

theorem sq_so (o : Fin 2) : |so o| = 1 := by unfold so; fin_cases o <;> simp

theorem sq_160 {f : Cub m → ℝ} (h : SmoothFun m (512 * (5/16)) f) : SmoothFun m 160 f := by
  have e : (512 * (5/16) : ℝ) = 160 := by norm_num
  rwa [e] at h

include hm hs

theorem sq_sP : SmoothFun m 160 fun x : Cub m => xP (s (cellOf (pt x))) (sq_a x) := by
  have h := sq_row (m := m) hm (L := 5/16) (by norm_num) (1/2) (fun c => s c / 6) (fun _ => 0) (fun _ => 0) (fun c => by
    simp only [abs_zero, mul_zero, add_zero]
    rcases hs c with h | h | h <;> rw [h] <;> norm_num [abs_le])
  refine sq_160 (cast (congrArg _ (funext fun x => ?_)) h)
  unfold xP; ring

theorem sq_sE (o : Fin 2) : SmoothFun m 160 fun x : Cub m => xE (s (cellOf (pt x))) (sq_a x) o := by
  have h := sq_row (m := m) hm (L := 5/16) (by norm_num) (1/2) (fun c => -(so o * s c * (3/16))) (fun c => s c ^ 2 / 16) (fun _ => 0) (fun c => by
    simp only [abs_zero, mul_zero, add_zero]
    rw [abs_neg, abs_mul, abs_mul, sq_so]
    rcases hs c with h | h | h <;> rw [h] <;> norm_num [abs_le])
  refine sq_160 (cast (congrArg _ (funext fun x => ?_)) h)
  unfold xE; ring

theorem sq_sV (o a : Fin 2) : SmoothFun m 160 fun x : Cub m => xV (s (cellOf (pt x))) (sq_a x) o a := by
  let c2 : ℝ := ![-17/160, 1/160] a
  let c4 : ℝ := ![1/160, -1/160] a
  have hc2 : |c2| ≤ 17/160 := by simp only [c2]; fin_cases a <;> norm_num [abs_le]
  have hc4 : |c4| ≤ 1/160 := by simp only [c4]; fin_cases a <;> simp <;> norm_num
  have h := sq_row (m := m) hm (L := 5/16) (by norm_num) (3/4) (fun c => -(so o * s c * (3/20))) (fun c => (1 - s c ^ 2) * c2)
    (fun c => (1 - s c ^ 2) * c4) (fun c => by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, sq_so]
    rcases hs c with h | h | h <;> rw [h] <;> norm_num <;> linarith)
  refine sq_160 (cast (congrArg _ (funext fun x => ?_)) h)
  simp only [c2, c4]
  unfold xV
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> ring

omit hs in
theorem sq_sQ (o a : Fin 2) : SmoothFun m 160 fun x : Cub m => yV (sq_a x) o a := by
  have h := sq_row (m := m) hm (L := 5/16) (by norm_num) (![19/20, 11/20] a) (fun _ => 0) (fun _ => ![0, -1/10] a) (fun _ => 0) (fun c => by
    fin_cases a <;> norm_num)
  refine sq_160 (cast (congrArg _ (funext fun x => ?_)) h)
  unfold yV
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> ring

end

def sq_dyn (hm : m ≠ 0) (s : (Fin m → Bool) → ℝ) (hs : ∀ c, Sgn (s c)) : Dyn (Cub m) Single where
  tab x := obsS (xP (s (cellOf (pt x))) (sq_a x)) (xV (s (cellOf (pt x))) (sq_a x))
  meas := obsS_meas (sq_sP hm hs).meas fun o a => (sq_sV hm hs o a).meas
  rows x := by
    have h1 := xP_mem (hs (cellOf (pt x))) (sq_a_unit x).1 (sq_a_unit x).2
    refine obsS_rows ⟨by linarith [h1.1], by linarith [h1.2]⟩ fun o a => ?_
    have h2 := xV_mem (hs (cellOf (pt x))) (sq_a_unit x).1 (sq_a_unit x).2 o a
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

def sq_pol (hm : m ≠ 0) (s : (Fin m → Bool) → ℝ) (hs : ∀ c, Sgn (s c)) : Pol (Cub m) Single where
  tab x := actS (xE (s (cellOf (pt x))) (sq_a x))
  meas := actS_meas fun o => (sq_sE hm hs o).meas
  rows x := actS_rows fun o => by
    have h1 := xE_mem (hs (cellOf (pt x))) (sq_a_unit x).1 (sq_a_unit x).2 o
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

def sq_q (hm : m ≠ 0) : Dyn (Cub m) Single where
  tab x := obsS (1/2) (yV (sq_a x))
  meas := obsS_meas measurable_const fun o a => (sq_sQ hm o a).meas
  rows x := obsS_rows ⟨by norm_num, by norm_num⟩ fun o a => yV_mem (sq_a_unit x).1 (sq_a_unit x).2 o a

theorem sq_q_entries (hm : m ≠ 0) : Entries (SmoothFun m 160) Single (sq_q hm).tab :=
  sq_obs (by norm_num) (sq_const (by norm_num) _) fun o a => sq_sQ hm o a

theorem sq_dyn_entries (hm : m ≠ 0) {s : (Fin m → Bool) → ℝ} (hs : ∀ c, Sgn (s c)) : Entries (SmoothFun m 160) Single (sq_dyn hm s hs).tab :=
  sq_obs (by norm_num) (sq_sP hm hs) fun o a => sq_sV hm hs o a

theorem sq_pol_entries (hm : m ≠ 0) {s : (Fin m → Bool) → ℝ} (hs : ∀ c, Sgn (s c)) : Entries (SmoothFun m 160) Single (sq_pol hm s hs).tab :=
  sq_act (by norm_num) fun o => sq_sE hm hs o

theorem sq_pol_floor (hm : m ≠ 0) {s : (Fin m → Bool) → ℝ} (hs : ∀ c, Sgn (s c)) (x : Cub m) : Floor (1/4) Single ((sq_pol hm s hs).tab x) :=
  actS_floor fun o => xE_mem (hs _) (sq_a_unit x).1 (sq_a_unit x).2 o

theorem sq_advice (hm : m ≠ 0) : advice (S := Report) (K := fun _ => 0) (sq_q hm) = fun _ _ => 0 := by
  funext x h
  refine le_antisymm (Finset.min'_le _ _ ?_) (Fin.zero_le _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro b
  change yV (sq_a x) h.1 b ≤ yV (sq_a x) h.1 0
  unfold yV
  fin_cases b
  · exact le_rfl
  · change 11/20 - sq_a x ^ 2 / 10 ≤ 19/20
    linarith [sq_nonneg (sq_a x)]

theorem sq_V (hm : m ≠ 0) {s : (Fin m → Bool) → ℝ} (hs : ∀ c, Sgn (s c)) :
    V .recorded (sq_q hm) volume (sq_dyn hm s hs) (sq_pol hm s hs) = ∫ x : Cub m, wV' (s (cellOf (pt x))) (sq_a x) := by
  refine (tv_shared volume _ _ _ _).trans (integral_congr_ae (.of_forall fun x => ?_))
  exact x_tv (hs _) (sq_a_unit x).1 (sq_a_unit x).2

theorem sq_D (hm : m ≠ 0) {s : (Fin m → Bool) → ℝ} (hs : ∀ c, Sgn (s c)) :
    Loss (S := Report) (K := fun _ => 0) (advice (sq_q hm)) volume (sq_dyn hm s hs) (sq_pol hm s hs) = ∫ x : Cub m, wD' (s (cellOf (pt x))) (sq_a x) := by
  rw [sq_advice]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact x_loss (hs _) (sq_a_unit x).1 (sq_a_unit x).2

theorem sq_v_int (hm : m ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ b, 0 ≤ b → b ≤ 1 → |f b| ≤ c) :
    Integrable fun x : Cub m => f (sq_a x) :=
  Integrable.of_bound (hf.comp (sq_a_meas hm)).aestronglyMeasurable c (.of_forall fun x => hc _ (sq_a_unit x).1 (sq_a_unit x).2)

theorem sq_V0 (hm : m ≠ 0) (hs : ∀ c : Fin m → Bool, Sgn ((fun _ => 0) c)) {r : ℝ} (hr : r ≤ ∫ x : Cub m, sq_a x ^ 2) :
    1/5 + r / 10 ≤ V .recorded (sq_q hm) volume (sq_dyn hm (fun _ => 0) hs) (sq_pol hm (fun _ => 0) hs) := by
  rw [sq_V]
  have i1 := sq_a_int hm
  have i2 : Integrable fun x : Cub m => wV' 0 (sq_a x) := sq_v_int hm (c := 1) (by unfold wV'; fun_prop) fun b b0 b1 => by
    unfold wV'; rw [abs_le]; constructor <;> nlinarith [sq_nonneg b, pow_le_one₀ (n := 2) b0 b1]
  have h : ∫ x : Cub m, (1/5 + sq_a x ^ 2 / 10) ≤ ∫ x : Cub m, wV' 0 (sq_a x) :=
    integral_mono ((integrable_const _).add (i1.div_const _)) i2 fun x => by
      have b0 := (sq_a_unit x).1
      have b1 := (sq_a_unit x).2
      change 1/5 + sq_a x ^ 2 / 10 ≤ wV' 0 (sq_a x)
      unfold wV'; nlinarith [sq_nonneg (sq_a x), pow_le_one₀ (n := 2) b0 b1]
  have e : ∫ x : Cub m, sq_a x ^ 2 / 10 = (∫ x : Cub m, sq_a x ^ 2) / 10 := integral_div _ _
  rw [integral_add (integrable_const _) (i1.div_const _), e] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

theorem sq_D0 (hm : m ≠ 0) (hs : ∀ c : Fin m → Bool, Sgn ((fun _ => 0) c)) {r : ℝ} (hr : r ≤ ∫ x : Cub m, sq_a x ^ 2) :
    r / 10 ≤ Loss (S := Report) (K := fun _ => 0) (advice (sq_q hm)) volume (sq_dyn hm (fun _ => 0) hs) (sq_pol hm (fun _ => 0) hs) := by
  rw [sq_D]
  have i1 := sq_a_int hm
  have i2 : Integrable fun x : Cub m => wD' 0 (sq_a x) := sq_v_int hm (c := 1) (by unfold wD'; fun_prop) fun b b0 b1 => by
    unfold wD'; rw [abs_le]; constructor <;> nlinarith [sq_nonneg b, pow_le_one₀ (n := 2) b0 b1]
  have h : ∫ x : Cub m, sq_a x ^ 2 / 10 ≤ ∫ x : Cub m, wD' 0 (sq_a x) :=
    integral_mono (i1.div_const _) i2 fun x => by
      have b0 := (sq_a_unit x).1
      have b1 := (sq_a_unit x).2
      change sq_a x ^ 2 / 10 ≤ wD' 0 (sq_a x)
      unfold wD'; nlinarith [sq_nonneg (sq_a x), pow_le_one₀ (n := 2) b0 b1]
  rw [integral_div] at h
  linarith

theorem sq_alt (hm : m ≠ 0) {s : (Fin m → Bool) → ℝ} (hs : ∀ c, Sgn (s c)) (h1 : ∀ c, s c ^ 2 = 1) :
    V .recorded (sq_q hm) volume (sq_dyn hm s hs) (sq_pol hm s hs) ≤ 0.275 ∧
      Loss (S := Report) (K := fun _ => 0) (advice (sq_q hm)) volume (sq_dyn hm s hs) (sq_pol hm s hs) = 0 := by
  constructor
  · rw [sq_V]
    have e : ∀ x : Cub m, wV' (s (cellOf (pt x))) (sq_a x) = 1/5 + 3 * sq_a x ^ 2 / 40 := fun x => by unfold wV'; rw [h1]; ring
    simp_rw [e]
    have i : Integrable fun x : Cub m => 1/5 + 3 * sq_a x ^ 2 / 40 := (integrable_const _).add (((sq_a_int hm).const_mul 3).div_const _)
    have h := integral_mono i (integrable_const (0.275:ℝ)) fun x => by
      have := pow_le_one₀ (n := 2) (sq_a_unit x).1 (sq_a_unit x).2
      change 1/5 + 3 * sq_a x ^ 2 / 40 ≤ 0.275
      norm_num; linarith
    simpa using h
  · rw [sq_D]
    have e : ∀ x : Cub m, wD' (s (cellOf (pt x))) (sq_a x) = 0 := fun x => by unfold wD'; rw [h1]; ring
    simp_rw [e]; simp

end Full
