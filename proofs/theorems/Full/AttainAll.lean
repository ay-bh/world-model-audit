import Full.AttainC
import Full.AttainR

noncomputable section
namespace Full

theorem ordinaryAttained : OrdinaryAttained := by
  intro 𝒳 _ _ T s hs q α hα
  cases s with
  | generated ν => have := hs ν rfl; exact generated_attained ν q hα
  | recorded => exact recorded_attained q hα

end Full
