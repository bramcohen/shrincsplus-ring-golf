import HT3LaunchLazyTable2752
import HT3LaunchAppendPair2752
import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

A pair append after a saved lazy search state keeps every caller address, as long as the frame slot is in range. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Saved.pairFrame {m : Mode} {h : Hash} {u t v z : MachineState} {a : Draw} {w : List Word}
    {n p : Nat} (b : Saved u t a) (o : Output u w a.j n p) (out : PairAppend m h t v z n p)
    (hj : a.j ≤ 824) : CallerFrame t z := by
  have limit : (TopHash.slot t).toNat + 32 ≤ 0x830000 := by
    rw [b.slots.2]
    exact o.high
  exact CallerFrame.inserted out.inserted b.frame hj limit

#print axioms Saved.pairFrame
end Alias29.U2752.HT3.Launch.Group.Lazy
