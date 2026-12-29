import HT3LiveThirdReturnOriginal

/-! Statement and proofs; built by the lead before landing.

A kept seek step after the third return keeps every safe word but frame 514 and the step word of frame 257 as before the third seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.kept_original {m : Mode} {h : Hash} {s v u w y : MachineState} {j : Nat}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j)
    (kept : TopSeek.Kept w y) {p : Word} (safe : thirdSafe p) (left : p ≠ Frames.addr 514)
    (cur : p ≠ Frames.addr 257 + 24) : y.getMem p = s.getMem p := by
  have mem : y.getMem p = w.getMem p := congrFun kept.mem p
  exact mem.trans (ThirdReturn.original_read a e b safe left cur)

#print axioms ThirdReturn.kept_original
end Alias29.U2752.HT3.Launch
