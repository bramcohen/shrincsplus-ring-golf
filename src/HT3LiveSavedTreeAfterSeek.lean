import HT3LiveSavedTree
import TopSeekCode

/-! Statement and proofs; built by the lead before landing.

After a seek step that kept the memory and a saved hash entry in a valid space, the tree word equals its
value before the seek. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {v t u : MachineState}

theorem Saved.tree_after_seek {a : BitVec 256} {l r : Word} {p : Nat}
    (kept : TopSeek.Kept v t) (saved : TopHash.Saved t u a l r p) (room : TopHash.Space t) :
    u.getMem 0x2008 = v.getMem 0x2008 :=
  (saved.tree_eq room).trans (congrFun kept.mem 0x2008)

#print axioms Saved.tree_after_seek
end Alias29.U2752.TopHash
