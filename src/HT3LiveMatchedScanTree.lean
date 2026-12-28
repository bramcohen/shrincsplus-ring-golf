import HT3LiveTwinBelowFrame
import HT3Matched2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan from a fresh state of a matched table, the tree word at 0x2008 is as it was before the
scan. -/
namespace Alias29.U2752.HT3.Matched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Fresh.scan_tree {t v u : MachineState} {a : BitVec 256} {n p : Nat} {base : Word}
    (table : Table t n p) (fresh : Fresh t v a n p) (done : TopTwins.Exit v u n base) :
    u.getMem 0x2008 = v.getMem 0x2008 := by
  apply done.keep_below_frame fresh.layout 0x2008
  rw [fresh.frame]
  exact lt_of_lt_of_le (by decide) table.space.nodeFrame.lo

#print axioms Fresh.scan_tree
end Alias29.U2752.HT3.Matched
