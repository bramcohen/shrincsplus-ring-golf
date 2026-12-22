import Uniform2754LightFeeLimit
import Uniform2754ChainWarmProofTraceLight

namespace WarmCore.Intake.Light

theorem state_succ_lt (s : Setup) (n k i g c F G C : Nat) :
    s.state (n+1) k i g c F G C < 2^524 := by
  rw [Setup.state]
  unfold clip
  split
  · exact Nat.two_pow_pos _
  rename_i hk
  unfold Flow.trim
  dsimp only
  split
  · exact Nat.two_pow_pos _
  simp only [read, Setup.rank, rows, Flow.price, Flow.memo_eq]
  apply Packet.fee_part_lt
  · omega
  · split <;> omega

#print axioms state_succ_lt
end WarmCore.Intake.Light
