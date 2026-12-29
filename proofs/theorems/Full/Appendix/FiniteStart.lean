import Full.Appendix.Orders
import Full.Appendix.FiniteLowerRates
import Full.Appendix.FiniteUpperLemma4
import Full.Appendix.FiniteUpperGen
import Full.Appendix.FiniteUpperGenSim
import Full.Appendix.FiniteUpperRec

/-! Rates for generated and recorded starts with finitely many possible values. -/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem theorem14 : Theorem14 := by
  intro T q p π hq hp hπ α β hα hβ hs z v N N'
  obtain ⟨o1, o2, o3, o4⟩ := tl_order hq hp hπ
  refine ⟨o1, o2, o3.trans o4, fun h0 => ?_, fun h0 M hM ε hε => ?_⟩
  · exact tri_assemble (N := N) (N' := N') o2 (fun M hM ε n hn => tu_gen_sim hM hq hp hπ α β ε n hn)
      (by
        obtain ⟨C, C0, h⟩ := lemma4 T q p π hq hp hπ α β hα hβ hs
        exact ⟨C, C0, h⟩)
      (fun h => tu_gen_proj hq hp hπ hα hβ hs h) (fun h => tu_gen_supp hq hp hπ hα hβ hs h)
      (fun h => tl_gen_block hq hp hπ hα hβ hs h) (fun h => tl_gen_par hq hp hπ hα hβ hs h0 h)
      (tl_gen_lin hq hp hπ hα hβ hs h0)
  · haveI := uni_prob hM
    refine enough_zero (fun θ => ?_) (fun θ => ?_) hβ.le 0 ?_
    · haveI := θ.1.2; infer_instance
    · exact Real.iSup_nonneg fun E => abs_nonneg _
    · have e := tl_design_V hM hq hp hπ
      have h0' : ftv (mass p π) (mass q π) = 0 := h0
      rw [h0'] at e
      exact e.le.trans hε.le

theorem corollary2 : Corollary2 := by
  intro T q p π hq hp hπ α β hα hβ hs known z v N N'
  obtain ⟨o1, o2, o3, o4⟩ := tl_order hq hp hπ
  have k1 : ∀ M hM ε, recKnown false M (.const _ q hq) ⟨finDesign hM hp hπ, fun _ => rfl⟩ α β ε ⊆ N M hM ε := by
    intro M hM ε n hn
    cases known
    · exact hn
    · exact (tu_rec_known hM hq hp hπ α β ε).2 n hn
  have k2 : ∀ M hM ε, recSampled false M (.const _ q hq, ⟨finDesign hM hp hπ, fun _ => rfl⟩) α β ε ⊆ N' M hM ε := by
    intro M hM ε n hn
    cases known
    · exact hn
    · exact (tu_rec_known hM hq hp hπ α β ε).1 n hn
  refine ⟨o2.trans o3, o4, fun h0 => ?_, fun h0 M hM ε hε => ?_⟩
  · refine tri_assemble (N := N) (N' := N') (o2.trans o3) (fun M hM ε => tu_rec_sim known hM hq hp hπ α β ε)
      ?_ (fun h => ?_) (fun h => ?_)
      (fun h => tl_rec_block' hq hp hπ hα hβ hs known h) (fun h => tl_rec_par' hq hp hπ hα hβ hs known h0 h)
      (tl_rec_lin' hq hp hπ hα hβ hs known h0)
    · obtain ⟨C, C0, h⟩ := tu_rec_upper hq hp hπ hα hβ hs
      exact ⟨C, C0, fun M hM ε e0 e1 => let ⟨n, hn, hn'⟩ := h M hM ε e0 e1; ⟨n, k2 M hM ε hn, hn'⟩⟩
    · obtain ⟨C, C0, h⟩ := tu_rec_env hq hp hπ hα hβ hs h
      exact ⟨C, C0, fun M hM ε e0 e1 => let ⟨n, hn, hn'⟩ := h M hM ε e0 e1; ⟨n, k1 M hM ε hn, hn'⟩⟩
    · obtain ⟨C, C0, h⟩ := tu_rec_supp hq hp hπ hα hβ hs h
      exact ⟨C, C0, fun M hM ε e0 e1 => let ⟨n, hn, hn'⟩ := h M hM ε e0 e1; ⟨n, k1 M hM ε hn, hn'⟩⟩
  · haveI := uni_prob hM
    refine enough_zero (fun θ => ?_) (fun θ => ?_) hβ.le 0 ?_
    · haveI := θ.1.1.2; infer_instance
    · exact Real.iSup_nonneg fun E => abs_nonneg _
    · have e := tl_design_V hM hq hp hπ
      have h0' : ftv (mass p π) (mass q π) = 0 := h0
      rw [h0'] at e
      exact (show V .recorded (.const _ q hq) (finDesign hM hp hπ).1.1 (finDesign hM hp hπ).2.1 (finDesign hM hp hπ).2.2 ≤ 0
        from e.le).trans hε.le

end Full
