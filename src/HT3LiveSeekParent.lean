import TopSeekCode
import TopHashStore

/-! Statement and proofs; built by the lead before landing.

A kept search state with the same frame register has the same parent word. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState}

theorem Kept.tip_parent_eq (k : Kept s t) (pos : t.getReg .x4 = s.getReg .x4) :
    TopHash.parent t = TopHash.parent s := by
  have read (q : Word) : t.getMem q = s.getMem q := congrFun k.mem q
  rw [TopHash.parent, TopHash.parent, pos, read]

#print axioms Kept.tip_parent_eq
end Alias29.U2752.TopSeek
