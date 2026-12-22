import Uniform2754ChainWarmProofTracePacketCore

namespace WarmCore.Packet
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 65536

private theorem masks :
    (List.range 10).all (fun l => (List.range (l+l+2)).all (fun j =>
      decide (Bits.part 1024 ((2^524-1) * units (l+l+1)) j = 2^(1024-500)-1))) = true := by
  decide +kernel

theorem fee_part_lt (l data j : Nat) (hl : l < 10) (hj : j < l+l+2) :
    Bits.part 1024 (fee l data) j < 2^524 := by
  have mask := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp masks l (List.mem_range.mpr hl)) j (List.mem_range.mpr hj))
  unfold fee
  dsimp only
  rw [Bits.fixed _ _ _ _ _ mask, Nat.div_lt_iff_lt_mul (by decide : 0 < 2^500)]
  rw [← Nat.pow_add]
  exact Nat.mod_lt _ (by decide : 0 < 2^1024)

#print axioms fee_part_lt
end WarmCore.Packet
