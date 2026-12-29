import Full.Main

/-! A homogeneous design with hidden trajectory error and positive decision loss. -/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem rows_of_sgn {s : ℝ} (hs : Sgn s) : Rows false Single (obsS (wP s (1/8)) (wV s 0 (1/8))) ∧ Rows true Single (actS (wE s (1/8))) := by
  have h1 := wP_mem hs (b := 1/8) (by norm_num) le_rfl
  refine ⟨obsS_rows ⟨by linarith [h1.1], by linarith [h1.2]⟩ fun o a => ?_, actS_rows fun o => ?_⟩
  · have := wV_mem hs (δ := 0) le_rfl (by norm_num) (b := 1/8) (by norm_num) le_rfl o a
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := wE_mem hs (b := 1/8) (by norm_num) le_rfl o
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem design_exists : ∃ (q p : Dyn unitInterval Single) (π : Pol unitInterval Single), Homog q ∧ Homog p ∧ Homog π ∧ Pos q π ∧ Pos p π ∧
    (∀ x w, mass (p.tab x) (π.tab x) w ≠ mass (q.tab x) (π.tab x) w) ∧
    (∀ s : Start unitInterval, s = .generated unif ∨ s = .recorded → B₀ s q unif p π < V s q unif p π) ∧
    0 < Loss (S := Report) (K := fun _ => 0) (advice q) unif p π := by
  have s0 : Sgn 0 := Or.inl rfl
  have sp : Sgn 1 := Or.inr (Or.inl rfl)
  have sm : Sgn (-1) := Or.inr (Or.inr rfl)
  have rq : Rows false Single (obsS (1/2) qV) := obsS_rows ⟨by norm_num, by norm_num⟩ fun o a => by
    unfold qV; fin_cases a <;> constructor <;> norm_num
  let q : Dyn unitInterval Single := constRule false _ (obsS (1/2) qV) rq
  let p : Dyn unitInterval Single := constRule false _ _ (rows_of_sgn s0).1
  let π : Pol unitInterval Single := constRule true _ _ (rows_of_sgn s0).2
  have mq : ∀ o a y, mass (obsS (1/2) qV) (actS (wE 0 (1/8))) (gl o a y) = 1/4 * bn (qV o a) y := fun o a y => by
    rw [mass_gl, wE0, bn_half, bn_half]; ring
  have adv : advice (S := Report) (K := fun _ => 0) q = fun _ _ => 0 := by
    funext x; exact congrFun (qS_advice (m := 0)) (fun i => i.elim0)
  have vV0 : V .recorded q unif p π = vV 0 0 (1/8) := by
    refine (tv_shared unif _ _ _ _).trans ?_
    have : ∀ x : unitInterval, ftv (mass (p.tab x) (π.tab x)) (mass (q.tab x) (π.tab x)) = vV 0 0 (1/8) := fun x =>
      world_tv s0 le_rfl (by norm_num) (by norm_num) le_rfl
    simp_rw [this]; simp
  have hC : C q unif p π < V .recorded q unif p π := by
    have e : C q unif p π = envelope (obsS (1/2) qV) (mass (obsS (wP 0 (1/8)) (wV 0 0 (1/8))) (actS (wE 0 (1/8)))) := by
      change ∫ _x, envelope (obsS (1/2) qV) (mass (obsS (wP 0 (1/8)) (wV 0 0 (1/8))) (actS (wE 0 (1/8)))) ∂unif = _
      simp
    have mem : 1/2 * vV 1 0 (1/8) + 1/2 * vV (-1) 0 (1/8) ∈ Splits (obsS (1/2) qV) (mass (obsS (wP 0 (1/8)) (wV 0 0 (1/8))) (actS (wE 0 (1/8)))) := by
      let σ : Fin 2 → ℝ := ![1, -1]
      have hσ : ∀ j, Sgn (σ j) := fun j => by fin_cases j <;> [exact sp; exact sm]
      refine ⟨2, fun _ => 1/2, fun j => obsS (wP (σ j) (1/8)) (wV (σ j) 0 (1/8)), fun j => actS (wE (σ j) (1/8)),
        ⟨fun _ => by norm_num, by simp⟩, fun j => (rows_of_sgn (hσ j)).1, fun j => (rows_of_sgn (hσ j)).2, fun w => ?_, ?_⟩
      · rw [Fin.sum_univ_two, ← world_avg]; simp only [σ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · rw [Fin.sum_univ_two]
        congr 2
        · exact (world_tv sp le_rfl (by norm_num) (by norm_num) le_rfl).symm
        · exact (world_tv sm le_rfl (by norm_num) (by norm_num) le_rfl).symm
    have bdd : BddBelow (Splits (obsS (1/2) qV) (mass (obsS (wP 0 (1/8)) (wV 0 0 (1/8))) (actS (wE 0 (1/8))))) := by
      refine ⟨0, ?_⟩
      rintro c ⟨m, l, p, π, hl, -, -, -, rfl⟩
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hl.1 j) (Finset.sum_nonneg fun w _ => le_max_right _ _)
    rw [e, vV0]
    refine (csInf_le bdd mem).trans_lt ?_
    unfold vV; norm_num
  refine ⟨q, p, π, ⟨_, fun _ => rfl⟩, ⟨_, fun _ => rfl⟩, ⟨_, fun _ => rfl⟩, fun x w => ?_, fun x w => m0_pos w, fun x w => ?_, ?_, ?_⟩
  · obtain ⟨o, a, y, rfl⟩ := gl_surj w
    change 0 < mass (obsS (1/2) qV) (actS (wE 0 (1/8))) (gl o a y)
    rw [mq]; unfold qV; fin_cases a <;> fin_cases y <;> norm_num [bn]
  · obtain ⟨o, a, y, rfl⟩ := gl_surj w
    change mass (obsS (wP 0 (1/8)) (wV 0 0 (1/8))) (actS (wE 0 (1/8))) (gl o a y) ≠ mass (obsS (1/2) qV) (actS (wE 0 (1/8))) (gl o a y)
    rw [mass0, mq]
    obtain ⟨v0, v1⟩ := wV0 (1/8) o
    unfold qV
    fin_cases a <;> fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, bn_zero, bn_one, v0, v1, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  · rintro s (rfl | rfl)
    · exact lt_of_le_of_lt (limitOrder unitInterval Single q unif p π).1 hC
    · exact hC
  · rw [adv]
    have e : Loss (S := Report) (K := fun _ => 0) (fun _ _ => 0) unif p π = vD 0 0 (1/8) := by
      have : ∀ x : unitInterval, lossAt (S := Report) (K := fun _ => 0) (fun _ => 0) (p.tab x) (π.tab x) = vD 0 0 (1/8) := fun x =>
        world_loss s0 le_rfl (by norm_num) (by norm_num) le_rfl
      unfold Loss; simp_rw [this]; simp
    rw [e]; unfold vD; norm_num

end Full
