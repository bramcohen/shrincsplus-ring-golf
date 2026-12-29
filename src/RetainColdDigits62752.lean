import RetainColdClip2752

namespace RetainPacked2752.ColdClip
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 65536

theorem checked : ∀ a b c e, Check a b c e := by
  intro a b c e
  cases a <;> cases b <;> cases c <;> cases e <;> unfold Check <;> decide +kernel

end RetainPacked2752.ColdClip
