import Full.Appendix.Sweep9

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

set_option linter.unusedSectionVars false
noncomputable section
namespace Full

def sw_grid (M : ℕ) (j : Fin M) : ℝ := 1/4 + (j.1:ℝ) / M / 2

theorem sw_grid_mem {M : ℕ} (j : Fin M) : sw_grid M j ∈ Set.Icc (1/4:ℝ) (3/4) := by
  have h0 : (0:ℝ) < M := Nat.cast_pos.2 (j.1.zero_le.trans_lt j.2)
  have h1 : (j.1:ℝ) / M ≤ 1 := (div_le_one h0).2 (by exact_mod_cast j.2.le)
  have h2 : 0 ≤ (j.1:ℝ) / M := by positivity
  unfold sw_grid; constructor <;> linarith

theorem sw_grid_lt {M : ℕ} {i j : Fin M} (h : i < j) : sw_grid M i < sw_grid M j := by
  have h0 : (0:ℝ) < M := Nat.cast_pos.2 (j.1.zero_le.trans_lt j.2)
  have h1 : (i.1:ℝ) / M < (j.1:ℝ) / M := div_lt_div_of_pos_right (by exact_mod_cast h) h0
  unfold sw_grid; linarith

abbrev sw_Tri (M : ℕ) := {t : Fin M × Fin M × Fin M // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

theorem sw_three {M : ℕ} {B : Type} [Fintype B] [DecidableEq B] (h : Fintype.card B * 2 < M) (f : Fin M → B) :
    ∃ t : sw_Tri M, f t.1.1 = f t.1.2.1 ∧ f t.1.2.2 = f t.1.2.1 := by
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := 2) (by rwa [Fintype.card_fin])
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;> rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨⟨(a, b, c), h1, h3⟩, ha.trans hb.symm, hc.trans hb.symm⟩
  · exact ⟨⟨(a, c, b), h2, h3⟩, ha.trans hc.symm, hb.trans hc.symm⟩
  · exact absurd (h1.trans h3) (not_lt.2 h2.le)
  · exact ⟨⟨(c, a, b), h2, h1⟩, hc.trans ha.symm, hb.trans ha.symm⟩
  · exact ⟨⟨(b, a, c), h1, h2⟩, hb.trans ha.symm, hc.trans ha.symm⟩
  · exact absurd (h2.trans h3) (not_lt.2 h1.le)
  · exact ⟨⟨(b, c, a), h3, h2⟩, hb.trans hc.symm, ha.trans hc.symm⟩
  · exact ⟨⟨(c, b, a), h3, h1⟩, hc.trans hb.symm, ha.trans hb.symm⟩

def sw_eqSet {K M : ℕ} (e : unitInterval × (Path Single × Tab Single) → Fin K) (t : sw_Tri M) : Set unitInterval :=
  {x | ∀ w, e (x, w, sw_πT (sw_grid M t.1.1)) = e (x, w, sw_πT (sw_grid M t.1.2.1)) ∧
    e (x, w, sw_πT (sw_grid M t.1.2.2)) = e (x, w, sw_πT (sw_grid M t.1.2.1))}

theorem sw_eqSet_meas {K M : ℕ} {e : unitInterval × (Path Single × Tab Single) → Fin K} (me : Measurable e) (t : sw_Tri M) :
    MeasurableSet (sw_eqSet e t) := by
  have m : ∀ (w : Path Single) (A : Tab Single), Measurable fun x : unitInterval => e (x, w, A) := fun w A =>
    me.comp (measurable_id.prodMk measurable_const)
  have h : sw_eqSet e t = ⋂ w, ({x | e (x, w, sw_πT (sw_grid M t.1.1)) = e (x, w, sw_πT (sw_grid M t.1.2.1))} ∩
      {x | e (x, w, sw_πT (sw_grid M t.1.2.2)) = e (x, w, sw_πT (sw_grid M t.1.2.1))}) := by
    ext x; simp [sw_eqSet]
  rw [h]
  exact .iInter fun w => (measurableSet_eq_fun (m w _) (m w _)).inter (measurableSet_eq_fun (m w _) (m w _))

theorem sw_big {K M : ℕ} (h : Fintype.card (Path Single → Fin K) * 2 < M) (e : unitInterval × (Path Single × Tab Single) → Fin K) :
    ∃ t : sw_Tri M, 1 / (Fintype.card (sw_Tri M) : ℝ) ≤ unif.real (sw_eqSet e t) := by
  have cov : ∀ x, ∃ t : sw_Tri M, x ∈ sw_eqSet e t := fun x => by
    obtain ⟨t, h1, h2⟩ := sw_three h fun j w => e (x, w, sw_πT (sw_grid M j))
    exact ⟨t, fun w => ⟨congrFun h1 w, congrFun h2 w⟩⟩
  have ne : Nonempty (sw_Tri M) := ⟨(cov 0).choose⟩
  have c0 : (0:ℝ) < Fintype.card (sw_Tri M) := Nat.cast_pos.2 Fintype.card_pos
  by_contra hc
  push Not at hc
  have u : (Set.univ : Set unitInterval) = ⋃ t : sw_Tri M, sw_eqSet e t := by
    ext x; simpa using cov x
  have h1 : (1:ℝ) ≤ ∑ t : sw_Tri M, unif.real (sw_eqSet e t) := by
    have : unif.real Set.univ = 1 := probReal_univ
    rw [← this, u]; exact measureReal_iUnion_fintype_le _
  have h2 : ∑ t : sw_Tri M, unif.real (sw_eqSet e t) < ∑ _t : sw_Tri M, 1 / (Fintype.card (sw_Tri M) : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ => hc t
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel c0.ne'] at h2
  linarith

theorem sweepConverse : SweepConverse := by
  refine ⟨constRule false unitInterval sw_qT sw_qT_rows, ⟨_, fun _ => rfl⟩, fun K e me => ?_⟩
  let M := Fintype.card (Path Single → Fin K) * 2 + 1
  have hM : Fintype.card (Path Single → Fin K) * 2 < M := Nat.lt_succ_self _
  choose t ht using fun n => sw_big hM (e n)
  obtain ⟨τ, hτ⟩ := Finite.exists_infinite_fiber t
  have hτ' : ∃ᶠ n in atTop, t n = τ := Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hτ)
  have half : (1/2:ℝ) ∈ Set.Icc (2/5:ℝ) (3/5) := by constructor <;> norm_num
  have g1 := sw_grid_lt τ.2.1
  have g2 := sw_grid_lt τ.2.2
  have m1 := sw_grid_mem τ.1.1
  have m0 := sw_grid_mem τ.1.2.1
  have m2 := sw_grid_mem τ.1.2.2
  set θm := sw_grid M τ.1.1
  set θ := sw_grid M τ.1.2.1
  set θp := sw_grid M τ.1.2.2
  have d0 : 0 < θp - θm := by linarith
  have r0 : 0 < (θ - θm) / (θp - θm) := div_pos (by linarith) d0
  have r1 : (θ - θm) / (θp - θm) < 1 := (div_lt_one d0).2 (by linarith)
  have hθ : (θ - θm) / (θp - θm) * θp + (1 - (θ - θm) / (θp - θm)) * θm = θ := by field_simp; ring
  obtain ⟨b, η, u, v, η0, hb, b0, b1, hu, hv, hbu, hbv⟩ := sw_weights r0 r1
  have ne : Nonempty (sw_Tri M) := ⟨τ⟩
  have c0 : (0:ℝ) < Fintype.card (sw_Tri M) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨constRule false unitInterval (sw_pT (1/2)) (sw_pT_rows half), constRule true unitInterval (sw_πT θ) (sw_πT_rows m0), ⟨_, fun _ => rfl⟩,
    ⟨_, fun _ => rfl⟩, fun _ => sw_mass_pos half m0, fun _ => sw_mass_pos_q m0, fun _ => sw_no_tie m0, fun s hs => ?_⟩
  have sl : s.law unif = unif := by rcases hs with rfl | rfl <;> rfl
  have q0 : 0 < 1 / (Fintype.card (sw_Tri M) : ℝ) * (η * (θp - θm) / 4) := by positivity
  refine ⟨1 / (Fintype.card (sw_Tri M) : ℝ) * (η * (θp - θm) / 4) / 2, half_pos q0, hτ'.mono fun n hn α 𝒜 hon => ?_⟩
  have big := ht n
  rw [hn] at big
  refine sw_hidden (me n) (sw_eqSet_meas (me n) τ) m1 m0 m2 hb b0 b1 hu hv hbu hbv hθ (fun x hx w => hx w) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) sl ?_ 𝒜 hon
  have h3 : 0 ≤ η * (θp - θm) / 4 := by positivity
  exact (half_lt_self q0).trans_le (mul_le_mul_of_nonneg_right big h3)

end Full
