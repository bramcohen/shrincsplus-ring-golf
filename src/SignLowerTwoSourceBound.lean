import SignLowerTwoRecord
import SignHeadEarlier

/-! Statement and proofs; built by the lead before landing.

The record of the second lower chain selected at a mark of the reveal state is the record of the
first lower layer: its three words are carried over by the HT2 buffer transfer, so a bound on the
retained record gives the bound `2^121 * 131` on the bytes of the revealed mark. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem lower_two_source_bound {s t : MachineState} (b : LowerLeaf.All.Buffer .ht2 s t) {i : Nat}
    (hi : i < 21)
    (ret : (OwnerCodec.bytes (Reveal.lowerValue t (Reveal.Lower.source .two s i))).toNat
      < 2^121 * 131) :
    (OwnerCodec.bytes (Attached.markValue .ht1 s i)).toNat < 2^121 * 131 := by
  change (OwnerCodec.bytes (Reveal.lowerValue s (Reveal.Lower.source .two s i))).toNat < 2^121 * 131
  rw [← Reveal.lower_two_value b hi]
  exact ret

#print axioms lower_two_source_bound
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
