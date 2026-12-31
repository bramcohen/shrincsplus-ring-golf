import HT3LazyComparedParentKeep
import HT3LazyJoinBankGeneral
import HT3LaunchGroupTip2752

/-! Statement and proofs; built by the lead before landing.

A lazy join preserves every earlier slot below the destination and the whole mark bank, apart from the two parent writes of the frame. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem LazyJoin.preserves {m : Mode} {h : Hash} {v z u : MachineState} {j p : Nat}
    {up d l r : Word} (out : LazyJoin m h v z u (addr j) up d l r p)
    (lo : 1 ≤ j) (hi : j < 824) (slot : slotOK d) : Preserves v u (parentWrites j) d :=
  ⟨join_keep_below out, LazyJoin.bank_keep_general out lo hi slot⟩

#print axioms LazyJoin.preserves
end Alias29.U2752.HT3.Launch.Group
