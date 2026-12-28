import HT3LiveSeekHeader
import HT3LiveSeekNonce
import HT3LiveSeekTriple

/-! Statement and proofs; built by the lead before landing.

A seek step that keeps the machine memory and the frame register keeps the packed tip header. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState}

theorem Kept.tip_packed_header_eq (k : Kept s t) (pos : t.getReg .x4 = s.getReg .x4) :
    TopHash.tipHeader t = TopHash.tipHeader s := by
  have read (q : Word) : t.getMem q = s.getMem q := congrFun k.mem q
  simp only [TopHash.tipHeader,k.tip_header_eq pos,k.tip_nonce_eq pos,k.tip_triple_eq pos,read]

#print axioms Kept.tip_packed_header_eq
end Alias29.U2752.TopSeek
