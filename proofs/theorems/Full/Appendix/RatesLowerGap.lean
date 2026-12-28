import Full.Appendix.RatesLowerMoments

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

variable {T : Tree}

theorem rl_max_avg (a b c d : ℝ) : max ((a + b) / 2 - (c + d) / 2) 0 ≤ (max (a - c) 0 + max (b - d) 0) / 2 := by
  refine max_le ?_ (by positivity)
  linarith [le_max_left (a - c) 0, le_max_left (b - d) 0]

section
variable {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)
  (nt : ∀ w, mass p π w ≠ mass q π w)

include hq hp hπ nt

theorem rl_gap_gen (X : rl_Tilt 0 T q p π (rl_ev (mass p π) (mass q π))) :
    projv (mass p π) (fac false T q) < ftv (mass p π) (mass q π) := by
  obtain ⟨t, δ, t0, t1, ht, d0, hd, best⟩ := X.consts (Or.inl rfl) hq hp hπ nt
  have val := X.value (Or.inl rfl) (best δ d0.le le_rfl)
  have r : Rows true T (X.D (δ * t)) := X.rD _ (by
    rw [abs_of_pos (mul_pos d0 t0)]; nlinarith)
  have h1 := projv_le (mass p π) (fac false T q) r
  have h2 : ftv (mass p π) (fun w => fac false T q w * fac true T (X.D (δ * t)) w)
      ≤ (ftv (fun w => rl_c 0 t true * mass (X.pt t true) (X.at' t δ true) w) (mass q (X.at' t δ true)) +
      ftv (fun w => rl_c 0 t false * mass (X.pt t false) (X.at' t δ false) w) (mass q (X.at' t δ false))) / 2 := by
    unfold ftv
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun w _ => ?_
    refine le_trans (le_of_eq ?_) (rl_max_avg _ _ _ _)
    change max (mass p π w - fac false T q w * fac true T (X.D (δ * t)) w) 0 = _
    rw [X.avg_real (Or.inl rfl), X.avg_model, X.fD]
    unfold mass
    congr 1; ring
  have h3 := mul_pos (mul_pos d0 t0) X.gain
  linarith

theorem rl_gap_rec (X : rl_Tilt 1 T q p π (rl_ev (mass p π) (mass q π))) :
    envelope q (mass p π) < ftv (mass p π) (mass q π) := by
  obtain ⟨t, δ, t0, t1, ht, d0, hd, best⟩ := X.consts (Or.inr rfl) hq hp hπ nt
  have val := X.value (Or.inr rfl) (best δ d0.le le_rfl)
  have c1 : ∀ s, rl_c 1 t s = 1 := fun s => by simp [rl_c]
  have avg := fun w => X.avg_real (Or.inr rfl) t δ w
  simp only [c1, one_mul] at val avg
  let ty : Fin 2 → Bool := fun j => decide (j = 0)
  have h1 : envelope q (mass p π) ≤ (ftv (fun w => mass (X.pt t true) (X.at' t δ true) w) (mass q (X.at' t δ true)) +
      ftv (fun w => mass (X.pt t false) (X.at' t δ false) w) (mass q (X.at' t δ false))) / 2 := by
    refine csInf_le ⟨0, fun c hc => splits_nonneg hc⟩ ⟨2, fun _ => 1/2, fun j => X.pt t (ty j), fun j => X.at' t δ (ty j), ⟨fun _ => by norm_num, ?_⟩,
      fun j => X.pt_rows t0.le ht _, fun j => X.at_rows t0.le t1 d0.le hd _, fun w => ?_, ?_⟩
    · rw [Fin.sum_univ_two]; norm_num
    · rw [Fin.sum_univ_two, ← avg w]
      simp only [ty, decide_true, Fin.isValue, one_ne_zero, decide_false]; ring
    · rw [Fin.sum_univ_two]
      simp only [ty, decide_true, Fin.isValue, one_ne_zero, decide_false]; ring
  have h3 := mul_pos (mul_pos d0 t0) X.gain
  linarith

end

theorem rl_pos_fac {p π : Tab T} (hp : Rows false T p) (hπ : Rows true T π) (h : ∀ w, 0 < mass p π w) :
    (∀ w, 0 < fac false T p w) ∧ ∀ w, 0 < fac true T π w := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · exact pos_of_mul_pos_left (h w) (fac_nonneg true T π hπ w)
  · exact pos_of_mul_pos_right (h w) (fac_nonneg false T p hp w)

section design
variable {q p : Dyn unitInterval T} {π : Pol unitInterval T} {q₀ p₀ π₀ : Tab T}
  (eq : ∀ x, q.tab x = q₀) (ep : ∀ x, p.tab x = p₀) (eπ : ∀ x, π.tab x = π₀)

include eq ep eπ

theorem rl_B_gen : B₀ (.generated unif) q unif p π = projv (mass p₀ π₀) (fac false T q₀) := by
  change R .recorded q unif p π = _
  rw [R_recorded]
  simp_rw [eq, ep, eπ]; simp

theorem rl_B_rec : B₀ .recorded q unif p π = envelope q₀ (mass p₀ π₀) := by
  change C q unif p π = _
  unfold C
  simp_rw [eq, ep, eπ]; simp

theorem rl_criterion (posq : Pos q π) (posp : Pos p π) (nt : ∀ w, mass p₀ π₀ w ≠ mass q₀ π₀ w) :
    (B₀ (.generated unif) q unif p π < V (.generated unif) q unif p π ↔ Relevant true T q₀ π₀ (rl_ev (mass p₀ π₀) (mass q₀ π₀))) ∧
      (B₀ .recorded q unif p π < V .recorded q unif p π ↔ Relevant false T q₀ π₀ (rl_ev (mass p₀ π₀) (mass q₀ π₀))) := by
  have rq : Rows false T q₀ := eq 0 ▸ q.rows 0
  have rp : Rows false T p₀ := ep 0 ▸ p.rows 0
  have rπ : Rows true T π₀ := eπ 0 ▸ π.rows 0
  have pq : ∀ w, 0 < mass q₀ π₀ w := fun w => by have := posq 0 w; rwa [eq, eπ] at this
  have pp : ∀ w, 0 < mass p₀ π₀ w := fun w => by have := posp 0 w; rwa [ep, eπ] at this
  have v1 : V (.generated unif) q unif p π = ftv (mass p₀ π₀) (mass q₀ π₀) := tv_design (μ := unif) rfl eq ep eπ
  have v2 : V .recorded q unif p π = ftv (mass p₀ π₀) (mass q₀ π₀) := tv_design (μ := unif) rfl eq ep eπ
  rw [rl_B_gen eq ep eπ, rl_B_rec eq ep eπ, v1, v2]
  constructor
  · constructor
    · intro h
      by_contra hn
      exact absurd h (not_lt.2 (rl_flat_projv rπ hn))
    · intro h
      obtain ⟨X⟩ := rl_tilt_gen T q₀ p₀ π₀ _ rq rp rπ (rl_pos_fac rq rπ pq).1 (rl_pos_fac rq rπ pq).2 h
      exact rl_gap_gen rq rp rπ nt X
  · constructor
    · intro h
      by_contra hn
      exact absurd h (not_lt.2 (rl_flat_env rq rp rπ hn))
    · intro h
      obtain ⟨X⟩ := rl_tilt_rec T q₀ p₀ π₀ _ rq rp rπ (rl_pos_fac rq rπ pq).1 (rl_pos_fac rp rπ pp).1 (rl_pos_fac rq rπ pq).2 h
      exact rl_gap_rec rq rp rπ nt X

end design

theorem lemma2 : Lemma2 := by
  intro T q p π q₀ p₀ π₀ eq ep eπ posq posp nt
  exact rl_criterion eq ep eπ posq posp nt

end Full
