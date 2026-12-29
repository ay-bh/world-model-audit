import Full.Gap

/-! Construct examples that attain the bounds on hidden trajectory error. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

def constRule (b : Bool) (𝒳 : Type) [MeasurableSpace 𝒳] {T : Tree} (t : Tab T) (h : Rows b T t) : Rule b 𝒳 T :=
  ⟨fun _ => t, measurable_const, fun _ => h⟩

section const
variable {T : Tree} {q p π : Tab T} (hq : Rows false T q) (hp : Rows false T p) (hπ : Rows true T π)

theorem const_V : V .recorded (constRule false unitInterval q hq) unif (constRule false _ p hp)
    (constRule true _ π hπ) = ftv (mass p π) (mass q π) := by
  refine (tv_shared unif _ _ _ _).trans ?_
  simp [constRule]
theorem const_C : C (constRule false unitInterval q hq) unif (constRule false _ p hp)
    (constRule true _ π hπ) = envelope q (mass p π) := by simp [C, constRule]
theorem const_R : R .recorded (constRule false unitInterval q hq) unif (constRule false _ p hp)
    (constRule true _ π hπ) = projv (mass p π) (fac false T q) := by
  rw [R_recorded]; simp [constRule]
end const

theorem simplex_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) : (![a, b] : Fin 2 → ℝ) ∈ Simplex (Fin 2) :=
  ⟨fun i => by fin_cases i <;> simpa, by simpa using h⟩

abbrev actOut : Tree := .node true 1 fun _ => .node false 1 fun _ => .leaf

theorem sum_actOut (g : Path actOut → ℝ) :
    ∑ w, g w = (g (.via 0 (.via 0 ())) + g (.via 0 (.via 1 ()))) + (g (.via 1 (.via 0 ())) + g (.via 1 (.via 1 ()))) := by
  rw [sum_via]; simp_rw [sum_via, sum_leaf]; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

theorem mass_actOut (p π : Tab actOut) (j y : Fin 2) :
    mass p π (.via j (.via y ()) : Path actOut) = π.1 j * (p.2 j).1 y := by
  change (1 * ((p.2 j).1 y * 1)) * (π.1 j * ((1:ℝ) * 1)) = _; ring

theorem fac_actOut (q : Tab actOut) (j y : Fin 2) :
    fac false actOut q (.via j (.via y ()) : Path actOut) = (q.2 j).1 y := by
  change (1:ℝ) * ((q.2 j).1 y * 1) = _; ring
theorem fac_actOut' (q : Tab actOut) (j y : Fin 2) :
    fac true actOut q (.via j (.via y ()) : Path actOut) = q.1 j := by
  change q.1 j * ((1:ℝ) * 1) = _; ring

theorem quadraticSharp : QuadraticSharp := by
  intro r hr
  have r0 : 0 ≤ r := hr.1
  have r1 : r ≤ 1 := hr.2
  let p : Tab actOut := (0, fun _ => (![0, 1], fun _ => ()))
  let π : Tab actOut := (![1-r, r], fun _ => (0, fun _ => ()))
  let q : Tab actOut := (0, fun j => (![![r, 1-r], ![1, 0]] j, fun _ => ()))
  have hp : Rows false actOut p := ⟨by simp [p], fun j => ⟨by simpa [p] using simplex_two le_rfl zero_le_one (by norm_num), fun _ => trivial⟩⟩
  have hπ : Rows true actOut π := ⟨by simpa [π] using simplex_two (by linarith) r0 (by ring), fun j => ⟨by simp [π], fun _ => trivial⟩⟩
  have hq : Rows false actOut q := ⟨by simp [q], fun j => ⟨by
    fin_cases j
    · simpa [q] using simplex_two r0 (by linarith) (by ring)
    · simpa [q] using simplex_two zero_le_one le_rfl (by norm_num), fun _ => trivial⟩⟩
  have V1 : ftv (mass p π) (mass q π) = 2 * r - r^2 := by
    unfold ftv; rw [sum_actOut]; simp only [mass_actOut]
    simp only [p, q, π, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [max_eq_right (by nlinarith), max_eq_left (by nlinarith), max_eq_right (by nlinarith), max_eq_left (by nlinarith)]
    ring
  refine ⟨actOut, constRule false _ q hq, constRule false _ p hp, constRule true _ π hπ, ?_, ?_, ?_⟩
  · rw [const_R]
    apply le_antisymm
    · let ρ : Tab actOut := (![1, 0], fun _ => (0, fun _ => ()))
      have hρ : Rows true actOut ρ := ⟨by simpa [ρ] using simplex_two zero_le_one le_rfl (by norm_num), fun j => ⟨by simp [ρ], fun _ => trivial⟩⟩
      refine (projv_le _ _ hρ).trans (le_of_eq ?_)
      unfold ftv; rw [sum_actOut]; simp only [mass_actOut, fac_actOut, fac_actOut']
      simp only [p, q, π, ρ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_right (by nlinarith), max_eq_right (by nlinarith), max_eq_right (by nlinarith), max_eq_left (by nlinarith)]
      ring
    · refine le_projv _ _ fun t _ => ?_
      refine le_trans (le_of_eq ?_) ((le_max_left _ (0:ℝ)).trans (Finset.single_le_sum (f := fun w => max (mass p π w - fac false actOut q w * fac true actOut t w) 0)
        (fun w _ => le_max_right _ _) (Finset.mem_univ (.via 1 (.via 1 ()) : Path actOut))))
      simp only [mass_actOut, fac_actOut, fac_actOut']
      simp [p, q, π]
  · rw [const_C]
    refine le_antisymm ((envelope_le_ftv q hp hπ).trans V1.le) ?_
    refine le_csInf ⟨_, splits_self q hp hπ⟩ ?_
    rintro _ ⟨m, l, p', π', hl, hp', hπ', hz, rfl⟩
    have each : ∀ j, -(1-r) * mass (p' j) (π' j) (.via 0 (.via 0 ()) : Path actOut)
        + r * mass (p' j) (π' j) (.via 0 (.via 1 ()) : Path actOut)
        + mass (p' j) (π' j) (.via 1 (.via 1 ()) : Path actOut) ≤ ftv (mass (p' j) (π' j)) (mass q (π' j)) := by
      intro j
      have s1 : ((p' j).2 0).1 ∈ Simplex (Fin 2) := by simpa using ((hp' j).2 0).1
      have s2 := s1.2
      rw [Fin.sum_univ_two] at s2
      unfold ftv; rw [sum_actOut]; simp only [mass_actOut]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]
      set A := (π' j).1 0; set B := (π' j).1 1; set x := ((p' j).2 0).1 0; set y := ((p' j).2 0).1 1
      set y' := ((p' j).2 1).1 1
      have k1 := le_max_right (A * x - A * r) 0
      have k2 := le_max_left (A * y - A * (1 - r)) 0
      have k3 := le_max_right (B * ((p' j).2 1).1 0 - B * 1) 0
      have k4 := le_max_left (B * y' - B * 0) 0
      have : x = 1 - y := by linarith
      rw [this] at k1 ⊢
      nlinarith
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => mul_le_mul_of_nonneg_left (each j) (hl.1 j)
    refine le_trans (le_of_eq ?_) this
    have e : ∀ j, l j * (-(1-r) * mass (p' j) (π' j) (.via 0 (.via 0 ()) : Path actOut)
        + r * mass (p' j) (π' j) (.via 0 (.via 1 ()) : Path actOut)
        + mass (p' j) (π' j) (.via 1 (.via 1 ()) : Path actOut))
        = -(1-r) * (l j * mass (p' j) (π' j) (.via 0 (.via 0 ()) : Path actOut))
        + r * (l j * mass (p' j) (π' j) (.via 0 (.via 1 ()) : Path actOut))
        + l j * mass (p' j) (π' j) (.via 1 (.via 1 ()) : Path actOut) := fun j => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz, hz, hz]
    simp only [mass_actOut]
    simp [p, π]; ring
  · rw [const_V]; exact V1

abbrev binTree (m : ℕ) : Tree := reportTree m (fun _ => 1) fun _ _ => 1

theorem sum_bin {m : ℕ} (g : Path (binTree m) → ℝ) :
    ∑ w, g w = ∑ i, ((g (.via i (.via 0 (.via 0 ()))) + g (.via i (.via 0 (.via 1 ())))) +
      (g (.via i (.via 1 (.via 0 ()))) + g (.via i (.via 1 (.via 1 ()))))) := by
  rw [sum_via]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_actOut fun v => g (.via i v)

theorem mass_bin {m : ℕ} (p π : Tab (binTree m)) (i : Fin (m+1)) (j y : Fin 2) :
    mass p π (.via i (.via j (.via y ())) : Path (binTree m)) = p.1 i * ((π.2 i).1 j * ((p.2 i).2 j).1 y) := by
  rw [mass_via]
  exact congrArg (p.1 i * ·) (mass_actOut (p.2 i) (π.2 i) j y)

def obsT (m : ℕ) (r : Fin (m+1) → ℝ) (s : Fin 2 → ℝ) : Tab (binTree m) :=
  (r, fun _ => (0, fun j => (![1 - s j, s j], fun _ => ())))

def actT (m : ℕ) (c : Fin (m+1) → ℝ) : Tab (binTree m) :=
  (0, fun i => (![1 - c i, c i], fun _ => (0, fun _ => ())))

theorem obsT_rows {m : ℕ} {r : Fin (m+1) → ℝ} {s : Fin 2 → ℝ} (hr : r ∈ Simplex (Fin (m+1)))
    (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1) : Rows false (binTree m) (obsT m r s) :=
  ⟨by simpa [obsT] using hr, fun i => ⟨by simp [obsT], fun j =>
    ⟨by simpa [obsT] using simplex_two (by linarith [(hs j).2]) (hs j).1 (by ring), fun _ => trivial⟩⟩⟩
theorem actT_rows {m : ℕ} {c : Fin (m+1) → ℝ} (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1) :
    Rows true (binTree m) (actT m c) :=
  ⟨by simp [actT], fun i => ⟨by simpa [actT] using simplex_two (by linarith [(hc i).2]) (hc i).1 (by ring),
    fun j => ⟨by simp [actT], fun _ => trivial⟩⟩⟩

theorem mass_oa {m : ℕ} (r : Fin (m+1) → ℝ) (s : Fin 2 → ℝ) (c : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    mass (obsT m r s) (actT m c) (.via i (.via 0 (.via 0 ())) : Path (binTree m)) = r i * ((1 - c i) * (1 - s 0)) ∧
    mass (obsT m r s) (actT m c) (.via i (.via 0 (.via 1 ())) : Path (binTree m)) = r i * ((1 - c i) * s 0) ∧
    mass (obsT m r s) (actT m c) (.via i (.via 1 (.via 0 ())) : Path (binTree m)) = r i * (c i * (1 - s 1)) ∧
    mass (obsT m r s) (actT m c) (.via i (.via 1 (.via 1 ())) : Path (binTree m)) = r i * (c i * s 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mass_bin] <;> simp [obsT, actT]

theorem ftv_oa {m : ℕ} (r r' : Fin (m+1) → ℝ) (s s' : Fin 2 → ℝ) (c c' : Fin (m+1) → ℝ) :
    ftv (mass (obsT m r s) (actT m c)) (mass (obsT m r' s') (actT m c')) =
      ∑ i, ((max (r i * ((1 - c i) * (1 - s 0)) - r' i * ((1 - c' i) * (1 - s' 0))) 0
        + max (r i * ((1 - c i) * s 0) - r' i * ((1 - c' i) * s' 0)) 0)
        + (max (r i * (c i * (1 - s 1)) - r' i * (c' i * (1 - s' 1))) 0
        + max (r i * (c i * s 1) - r' i * (c' i * s' 1)) 0)) := by
  unfold ftv; rw [sum_bin]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨a1, a2, a3, a4⟩ := mass_oa r s c i
  obtain ⟨b1, b2, b3, b4⟩ := mass_oa r' s' c' i
  rw [a1, a2, a3, a4, b1, b2, b3, b4]

theorem gap_equality (m : ℕ) : ∃ (q p : Dyn unitInterval (reportTree m (fun _ => 1) fun _ _ => 1))
    (π : Pol unitInterval (reportTree m (fun _ => 1) fun _ _ => 1)),
    V .recorded q unif p π - C q unif p π = m / (4 * (m + 1)) := by
  classical
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have M0 : (0:ℝ) < m + 1 := by linarith
  let u : Fin (m+1) → ℝ := fun _ => 1/((m:ℝ)+1)
  have hu : u ∈ Simplex (Fin (m+1)) := ⟨fun _ => by positivity, by
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp⟩
  let sp : Fin 2 → ℝ := ![1, 2/((m:ℝ)+2)]
  let sq : Fin 2 → ℝ := ![1/2, 1]
  have s2 : 2/((m:ℝ)+2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hsp : ∀ j, sp j ∈ Set.Icc (0:ℝ) 1 := fun j => by
    fin_cases j
    · simp [sp]
    · exact ⟨by simp only [sp]; simp; positivity, by simpa [sp] using s2⟩
  have hsq : ∀ j, sq j ∈ Set.Icc (0:ℝ) 1 := fun j => by fin_cases j <;> simp [sq] <;> norm_num
  let c1 : ℝ := ((m:ℝ)+2)/(2*((m:ℝ)+1))
  have hc1 : c1 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, by
    simp only [c1]; rw [div_le_one (by linarith)]; linarith⟩
  have Hp := obsT_rows hu hsp
  have Hq := obsT_rows hu hsq
  have Hπ := actT_rows (m := m) (c := fun _ => c1) fun _ => hc1
  have V1 : ftv (mass (obsT m u sp) (actT m fun _ => c1)) (mass (obsT m u sq) (actT m fun _ => c1))
      = 3 * m / (4 * ((m:ℝ)+1)) := by
    rw [ftv_oa]
    have : ∀ i : Fin (m+1), ((max (u i * ((1 - c1) * (1 - sp 0)) - u i * ((1 - c1) * (1 - sq 0))) 0
        + max (u i * ((1 - c1) * sp 0) - u i * ((1 - c1) * sq 0)) 0)
        + (max (u i * (c1 * (1 - sp 1)) - u i * (c1 * (1 - sq 1))) 0
        + max (u i * (c1 * sp 1) - u i * (c1 * sq 1)) 0)) = 1/((m:ℝ)+1) * (3 * m / (4 * ((m:ℝ)+1))) := by
      intro i
      have h1 := hc1.1; have h2 := hc1.2
      have u0 : 0 ≤ u i := hu.1 i
      simp only [sp, sq, Matrix.cons_val_zero, Matrix.cons_val_one]
      have p1 : 0 ≤ u i * (1 - c1) := mul_nonneg u0 (by linarith)
      have p2 : 0 ≤ u i * c1 := mul_nonneg u0 h1
      have p3 : 0 ≤ u i * c1 * (1 - 2/((m:ℝ)+2)) := mul_nonneg p2 (by linarith)
      rw [max_eq_right (by nlinarith), max_eq_left (by nlinarith), max_eq_left (by nlinarith), max_eq_right (by nlinarith)]
      simp only [u, c1]; field_simp; ring
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have C1 : envelope (obsT m u sq) (mass (obsT m u sp) (actT m fun _ => c1)) = m / (2 * ((m:ℝ)+1)) := by
    apply le_antisymm
    · let r : Fin (m+1) → Fin (m+1) → ℝ := fun j i => if i = j then c1 else 1/(2*((m:ℝ)+1))
      let c : Fin (m+1) → Fin (m+1) → ℝ := fun j i => if i = j then 1 else 0
      have hr : ∀ j, r j ∈ Simplex (Fin (m+1)) := fun j => ⟨fun i => by
        simp only [r]; split_ifs; exacts [hc1.1, by positivity], by
        have : ∀ i, r j i = 1/(2*((m:ℝ)+1)) + (if i = j then c1 - 1/(2*((m:ℝ)+1)) else 0) := fun i => by
          simp only [r]; split_ifs <;> ring
        simp_rw [this]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, c1]
        push_cast; field_simp; ring⟩
      have hc : ∀ j i, c j i ∈ Set.Icc (0:ℝ) 1 := fun j i => by simp only [c]; split_ifs <;> simp
      refine (csInf_le ⟨0, fun c hc => splits_nonneg hc⟩ ⟨m+1, u, fun j => obsT m (r j) sp, fun j => actT m (c j), hu,
        fun j => obsT_rows (hr j) hsp, fun j => actT_rows (hc j), fun w => ?_, rfl⟩).trans (le_of_eq ?_)
      ·
        have key : ∀ i, (∑ j, u j * (r j i * (1 - c j i)) = u i * (1 - c1)) ∧
            (∑ j, u j * (r j i * c j i) = u i * c1) := by
          intro i
          constructor
          · have : ∀ j, u j * (r j i * (1 - c j i)) = 1/((m:ℝ)+1) * (1/(2*((m:ℝ)+1)))
                - (if i = j then 1/((m:ℝ)+1) * (1/(2*((m:ℝ)+1))) else 0) := fun j => by
              simp only [u, r, c]; split_ifs <;> ring
            simp_rw [this]
            rw [Finset.sum_sub_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ite_true, c1, u]
            push_cast; field_simp; ring
          · have : ∀ j, u j * (r j i * c j i) = (if i = j then 1/((m:ℝ)+1) * c1 else 0) := fun j => by
              simp only [u, r, c]; split_ifs <;> ring
            simp_rw [this]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, u]
        obtain ⟨i, j', y, ⟨⟩⟩ := w
        obtain ⟨k1, k2⟩ := key i
        change ∑ j, u j * mass (obsT m (r j) sp) (actT m (c j)) (.via i (.via j' (.via y ())) : Path (binTree m))
          = mass (obsT m u sp) (actT m fun _ => c1) (.via i (.via j' (.via y ())) : Path (binTree m))
        have pull : ∀ (f : Fin (m+1) → ℝ) (A x : ℝ), ∑ j, u j * f j = u i * A →
            ∑ j, u j * (f j * x) = u i * (A * x) := fun f A x h => by
          rw [← mul_assoc, ← h, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        have h1 := fun x => pull (fun j => r j i * (1 - c j i)) (1 - c1) x k1
        have h2 := fun x => pull (fun j => r j i * c j i) c1 x k2
        fin_cases j' <;> fin_cases y
        · refine Eq.trans ?_ ((h1 (1 - sp 0)).trans (mass_oa u sp (fun _ => c1) i).1.symm)
          exact Finset.sum_congr rfl fun j _ => by
            rw [mul_assoc (r j i)]; exact congrArg (u j * ·) (mass_oa (r j) sp (c j) i).1
        · refine Eq.trans ?_ ((h1 (sp 0)).trans (mass_oa u sp (fun _ => c1) i).2.1.symm)
          exact Finset.sum_congr rfl fun j _ => by
            rw [mul_assoc (r j i)]; exact congrArg (u j * ·) (mass_oa (r j) sp (c j) i).2.1
        · refine Eq.trans ?_ ((h2 (1 - sp 1)).trans (mass_oa u sp (fun _ => c1) i).2.2.1.symm)
          exact Finset.sum_congr rfl fun j _ => by
            rw [mul_assoc (r j i)]; exact congrArg (u j * ·) (mass_oa (r j) sp (c j) i).2.2.1
        · refine Eq.trans ?_ ((h2 (sp 1)).trans (mass_oa u sp (fun _ => c1) i).2.2.2.symm)
          exact Finset.sum_congr rfl fun j _ => by
            rw [mul_assoc (r j i)]; exact congrArg (u j * ·) (mass_oa (r j) sp (c j) i).2.2.2
      · have e : ∀ j, ftv (mass (obsT m (r j) sp) (actT m (c j))) (mass (obsT m u sq) (actT m (c j)))
            = m / (2 * ((m:ℝ)+1)) := by
          intro j
          rw [ftv_oa]
          have : ∀ i, ((max (r j i * ((1 - c j i) * (1 - sp 0)) - u i * ((1 - c j i) * (1 - sq 0))) 0
              + max (r j i * ((1 - c j i) * sp 0) - u i * ((1 - c j i) * sq 0)) 0)
              + (max (r j i * (c j i * (1 - sp 1)) - u i * (c j i * (1 - sq 1))) 0
              + max (r j i * (c j i * sp 1) - u i * (c j i * sq 1)) 0))
              = if i = j then m / (2 * ((m:ℝ)+1)) else 0 := by
            intro i
            simp only [r, c, sp, sq, u, Matrix.cons_val_zero, Matrix.cons_val_one]
            have p1 : 0 < 1/((m:ℝ)+1) := by positivity
            split_ifs
            · have e1 : c1 * (1 * (1 - 2/((m:ℝ)+2))) - 1/((m:ℝ)+1) * (1 * (1 - 1)) = m / (2 * ((m:ℝ)+1)) := by
                simp only [c1]; field_simp; ring
              have e2 : c1 * (1 * (2/((m:ℝ)+2))) - 1/((m:ℝ)+1) * (1 * 1) = 0 := by
                simp only [c1]; field_simp; ring
              rw [e1, e2, max_eq_left (by positivity : (0:ℝ) ≤ m / (2 * ((m:ℝ)+1)))]; simp
            · have e1 : 1/(2*((m:ℝ)+1)) * ((1 - 0) * 1) - 1/((m:ℝ)+1) * ((1 - 0) * (1/2)) = 0 := by
                field_simp; ring
              rw [e1, max_eq_right (by nlinarith)]; simp
          simp_rw [this]; simp
        simp_rw [e]
        rw [← Finset.sum_mul, hu.2, one_mul]
    · refine le_trans ?_ (projv_le_envelope _ Hp Hπ)
      refine le_projv _ _ fun t _ => ?_
      unfold ftv; rw [sum_bin]
      have : ∀ i : Fin (m+1), 1/((m:ℝ)+1) * (m / (2 * ((m:ℝ)+1))) ≤
          max (mass (obsT m u sp) (actT m fun _ => c1) (.via i (.via 1 (.via 0 ())) : Path (binTree m))
            - fac false _ (obsT m u sq) (.via i (.via 1 (.via 0 ())) : Path (binTree m)) *
              fac true _ t (.via i (.via 1 (.via 0 ())) : Path (binTree m))) 0 := by
        intro i
        refine le_trans (le_of_eq ?_) (le_max_left _ _)
        rw [(mass_oa u sp (fun _ => c1) i).2.2.1]
        have : fac false _ (obsT m u sq) (.via i (.via 1 (.via 0 ())) : Path (binTree m)) = 0 := by
          change u i * ((1:ℝ) * ((1 - sq 1) * 1)) = 0
          simp [sq]
        have sp1 : sp 1 = 2/((m:ℝ)+2) := rfl
        rw [this, sp1]; simp only [u, c1]; field_simp; ring
      calc (m:ℝ) / (2 * ((m:ℝ)+1)) = ∑ i : Fin (m+1), 1/((m:ℝ)+1) * (m / (2 * ((m:ℝ)+1))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => (this i).trans (le_trans (le_add_of_nonneg_right (le_max_right _ _))
            (le_add_of_nonneg_left (add_nonneg (le_max_right _ _) (le_max_right _ _))))
  refine ⟨constRule false _ _ Hq, constRule false _ _ Hp, constRule true _ _ Hπ, ?_⟩
  rw [const_V, const_C, V1, C1]
  field_simp; ring

theorem gapBound : GapBound := by
  refine ⟨?_, gap_equality, ?_, ?_⟩
  · intro 𝒳 _ _ m a b q μ _ p π
    have mf : Measurable fun x => ftv (mass (p.tab x) (π.tab x)) (mass (q.tab x) (π.tab x)) :=
      ftv_meas (p.mass_meas π) (q.mass_meas π)
    have i2 := int_unit (μ := μ) (envelope_meas q p π) (fun x => envelope_nonneg _ _) fun x =>
      (envelope_le_ftv _ (p.rows x) (π.rows x)).trans (ftv_le_one _ (q.rows x) (p.rows x) (π.rows x))
    have i3 := int_unit (μ := μ) mf (fun x => ftv_nonneg _ _)
      fun x => ftv_le_one _ (q.rows x) (p.rows x) (π.rows x)
    have e : V .recorded q μ p π - C q μ p π = ∫ x, (ftv (mass (p.tab x) (π.tab x)) (mass (q.tab x) (π.tab x))
        - envelope (q.tab x) (mass (p.tab x) (π.tab x))) ∂μ :=
      (congrArg (· - C q μ p π) (tv_shared μ p q π π)).trans (integral_sub i3 i2).symm
    rw [e]
    refine ⟨integral_nonneg fun x => sub_nonneg.2 (envelope_le_ftv _ (p.rows x) (π.rows x)), ?_⟩
    refine (integral_mono (i3.sub i2) (integrable_const ((m:ℝ) / (4 * (m+1)))) fun x =>
      gap_report_env (q.rows x) (p.rows x) (π.rows x)).trans (by simp)
  · intro 𝒳 _ _ T q μ _ p π
    have h1 := (limitOrder 𝒳 T q μ p π).1
    refine ⟨by linarith, ?_⟩
    rw [sub_le_comm]
    have : Nonempty (Pol 𝒳 T) := ⟨π⟩
    refine le_ciInf fun ρ => ?_
    rw [sub_le_comm]
    have m1 : ∀ ρ : Pol 𝒳 T, Measurable fun x => ftv (mass (p.tab x) (π.tab x)) (mass (q.tab x) (ρ.tab x)) :=
      fun ρ => ftv_meas (p.mass_meas π) (q.mass_meas ρ)
    have i1 : ∀ ρ : Pol 𝒳 T, Integrable (fun x => ftv (mass (p.tab x) (π.tab x)) (mass (q.tab x) (ρ.tab x))) μ :=
      fun ρ => int_unit (m1 ρ) (fun x => ftv_nonneg _ _) fun x => by
        rw [← mass_sum _ _ _ (p.rows x) (π.rows x)]
        exact ftv_le_sum (mass_nonneg (p.rows x) (π.rows x)) (mass_nonneg (q.rows x) (ρ.rows x))
    change tv (law μ p π) (law μ q π) - tv (law μ p π) (law μ q ρ) ≤ 1/4
    rw [tv_shared, tv_shared, ← integral_sub (i1 π) (i1 ρ)]
    refine (integral_mono ((i1 π).sub (i1 ρ)) (integrable_const ((1:ℝ)/4)) fun x =>
      gap_quarter (q.rows x) (p.rows x) (π.rows x) (ρ.rows x)).trans (by simp)
  · intro c hc
    have h1 : ∀ m : ℕ, 1/4 - 1/(4*((m:ℝ)+1)) ≤ c := fun m => by
      obtain ⟨q, p, π, h⟩ := gap_equality m
      have := hc _ q p π
      rw [h] at this
      refine le_trans (le_of_eq ?_) this
      field_simp; ring
    have t : Filter.Tendsto (fun m : ℕ => (1:ℝ)/4 - 1/(4*((m:ℝ)+1))) Filter.atTop (nhds (1/4 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/4 : ℝ)
      rw [mul_zero] at this
      refine this.congr fun m => by field_simp
    simpa using le_of_tendsto' t h1

end Full
