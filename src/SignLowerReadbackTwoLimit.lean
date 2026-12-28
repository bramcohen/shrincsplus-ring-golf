import SignLowerReadbackBuffer
import SignLowerTwoSourceBound

/-! Statement and proofs; built by the lead before landing.

A readback of the second lower chain selects a record whose retained bytes are below 2^121 times 131: the buffer of the readback transfers the bound to the mark value of the first lower layer. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem lower_readback_two_limit {h : Hash} {s u t : MachineState} {f i : Nat}
    (r : LowerCall.Readback .ht2 h s u t f)
    (sel : (s.getMem (LowerLeaf.chosen .ht2)).toNat = f) (hi : i < 21)
    (ret : ∀ p q, LowerLeaf.ResultLeaf .ht2 h p q (s.getMem 24 ++ s.getMem 16) (s.getReg .x11)
        (f/12) (f%12) → LowerLeaf.difference .ht2 p = 0 →
      (OwnerCodec.bytes (Reveal.lowerValue q (Reveal.Lower.source .two t i))).toNat < 2^121 * 131) :
    (OwnerCodec.bytes (Attached.markValue .ht1 t i)).toNat < 2^121 * 131 := by
  obtain ⟨p,q,leaf,zero,buf⟩ := r.chosen_buffer sel
  exact lower_two_source_bound buf hi (ret p q leaf zero)

#print axioms lower_readback_two_limit
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
