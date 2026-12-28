import SignLowerOneRecord
import SignHeadEarlier

/-! Statement and proofs; built by the lead before landing.

The record of the first lower chain selected at a mark of the reveal state is the record of the
lowest lower layer: its three words are carried over by the HT1 buffer transfer, so a bound on the
retained record gives the bound `2^121 * 131` on the bytes of the revealed mark. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem lower_one_source_bound {s t : MachineState} (b : LowerLeaf.All.Buffer .ht1 s t) {i : Nat}
    (hi : i < 22)
    (ret : (OwnerCodec.bytes (Reveal.lowerValue t (Reveal.Lower.source .one s i))).toNat
      < 2^121 * 131) :
    (OwnerCodec.bytes (Attached.markValue .ht0 s i)).toNat < 2^121 * 131 := by
  change (OwnerCodec.bytes (Reveal.lowerValue s (Reveal.Lower.source .one s i))).toNat < 2^121 * 131
  rw [← Reveal.lower_one_value b hi]
  exact ret

#print axioms lower_one_source_bound
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
