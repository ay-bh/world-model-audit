import Full.Appendix.RatesUpperMain
import Full.Appendix.RatesLowerMain

/-! Compare the precision of different forms of controller access. -/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace Full

theorem theorem13 : Theorem13 := by
  intro T s hs q p π hq hp hπ pq pp tie α β hα hα' hβ hβ' v d
  obtain ⟨l1, l2⟩ := rl_lower T s hs q p π hq hp hπ pq pp tie α β hα hα' hβ hβ'
  obtain ⟨⟨C1, C10, u1⟩, u2, ⟨C3, C30, u3⟩, u4, ⟨C5, C50, u5⟩, u6⟩ := ru_all T s hs q p π hq hp hπ pq pp tie α β hα hα' hβ hβ'
  refine ⟨fun gap => ?_, fun eq pos => ?_⟩
  · obtain ⟨⟨c1, c10, k1⟩, k2, ⟨c3, c30, k3⟩, k4, ⟨c5, c50, k5⟩⟩ := l1 gap
    refine ⟨⟨c1, C1, c10, C10, fun n hn => ⟨k1 n hn, u1 n hn⟩⟩, fun H H1 hH => ?_,
      ⟨c3, C3, c30, C30, fun n m hn hm => ⟨k3 n m hn hm, u3 n m hn hm⟩⟩, fun b hb => ?_,
      ⟨c5, C5, c50, C50, fun n hn => ⟨k5 n hn, u5 n hn⟩⟩⟩
    · obtain ⟨c, c0, k⟩ := k2 H H1 hH
      obtain ⟨C, C0, u⟩ := u2 H H1 hH
      exact ⟨c, C, c0, C0, fun n hn => ⟨k n hn, u n hn⟩⟩
    · obtain ⟨c, c0, k⟩ := k4 b hb
      obtain ⟨C, C0, u⟩ := u4 b hb
      exact ⟨c, C, c0, C0, fun n hn => ⟨k n hn, u n hn⟩⟩
  · obtain ⟨c, c0, k⟩ := l2 eq pos
    obtain ⟨C, C0, u⟩ := u6 eq
    exact ⟨c, C, c0, C0, fun n hn => ⟨k n hn, u n hn⟩⟩

end Full
