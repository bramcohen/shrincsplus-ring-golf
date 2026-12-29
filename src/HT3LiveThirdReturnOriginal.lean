import HT3LiveThirdEntryOriginal

/-! Statement and proofs; built by the lead before landing.

After the third seek, the third entry and the third return, every safe word but frames 514 and the step word of frame 257 is as before the third seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.original_read {m : Mode} {h : Hash} {s v u w : MachineState} {j : Nat}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j) {p : Word}
    (safe : thirdSafe p) (left : p ≠ Frames.addr 514) (cur : p ≠ Frames.addr 257 + 24) :
    w.getMem p = s.getMem p :=
  (b.keep p left cur).trans (ThirdEntry.original_read a e safe)

#print axioms ThirdReturn.original_read
end Alias29.U2752.HT3.Launch
