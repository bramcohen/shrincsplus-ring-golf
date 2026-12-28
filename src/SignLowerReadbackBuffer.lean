import LowerLeafVisit
import SignLowerBufferSymm

/-! Statement and proofs; built by the lead before landing.

From a readback of the selected leaf, the actual result leaf has the endpoint `q` with difference
zero at its start, and the mark buffer of the export state agrees with `q` in the orientation
`Buffer l t q`, obtained from the readback by `Buffer.symm`. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerLeaf (chosen difference digits ResultLeaf Via Dispatched AtChain)
open LowerLeaf.All (Available Segment Buffer)
set_option autoImplicit false

variable {l : Layer} {s u t : MachineState} {h : Hash} {f : Nat}

theorem Readback.chosen_buffer (r : Readback l h s u t f)
    (sel : (s.getMem (chosen l)).toNat = f) :
    ∃ p q, ResultLeaf l h p q (s.getMem 24 ++ s.getMem 16) (s.getReg .x11) (f/12) (f%12) ∧
      difference l p = 0 ∧ Buffer l t q := by
  obtain ⟨a,p,q,x,y,_,_,leaf,_,_,_,_,_,_,last⟩ := r
  obtain ⟨zero,buf⟩ := last sel
  exact ⟨p,q,leaf,zero,buf.symm⟩

#print axioms Readback.chosen_buffer
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
