import HT3LaunchAppendPair2752

/-! Statement and proofs; built by the lead before landing.

After a matched insertion from a state in lazy mode, the pc is the seek address of the next round. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

theorem Matched.inserted_seek {m : Mode} {t u : MachineState} {a : BitVec 256} {n p : Nat}
    (out : HT3.Matched.Inserted (LeafAll.caller m) t u a n p) (mode : t.getReg .x7 = 0) :
    u.pc = TopSeek.loc (HT3.Launch.seek m) 18 := by
  rw [out.pc, mode, HT3.Matched.destination, if_pos rfl]
  cases m <;> rfl

#print axioms Matched.inserted_seek
end Alias29.U2752.HT3.Launch.Group
