import HT3LiveTipTreeApart
import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

A scan that reads the tree word as it was before, away from the frame address, together with a saved tree
equality and a live heap, gives the tree word of the later state as that of the original state. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
set_option autoImplicit false

theorem tip_tree_return {s u v y : MachineState} {w : List Word} {j : Nat} (hj : j < 824)
    (read : (0x2008 : Word) ≠ Frames.addr j → y.getMem 0x2008 = v.getMem 0x2008)
    (saved : v.getMem 0x2008 = u.getMem 0x2008) (live : HT3.Launch.LiveHeap s u w) :
    y.getMem 0x2008 = s.getMem 0x2008 :=
  (read (tip_tree_ne hj)).trans (saved.trans live.tree)

#print axioms tip_tree_return
end Alias29.U2752.HT3.Launch.Group
