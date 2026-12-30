import SignLogCapChildPrefix2752
import SignLogCapChildPackedTag2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {s t u w entry : MachineState} {P Q : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j i n H : Nat} {x d : Word} {y : RowLabel}
  {L : Layout H} {count depth modulus : Nat → Nat} {value : Nat → Nat → RowLabel}

theorem restrictTreeFrame (keep : TreeFrame P s t) (sub : ∀ z, Q z → P z) :
    TreeFrame Q s t :=
  ⟨keep.outside,fun z hz => keep.first z (sub z hz),fun z hz => keep.second z (sub z hz),
    fun z hz => keep.pair z (sub z hz)⟩

theorem sweepSlot {m : Nat} (slot : SlotData Q s i m x y)
    (ins : Inserted (.owner l) s t d) (pool : Pool P) (cell : LinkCell P d)
    (sub : ∀ z, Q z → P z) (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (fixed : Fixed (raised ((Site.owner l).returned t)) w) : SlotData Q w i m x y := by
  have keep := restrictTreeFrame
    (frameJoin (ins.treeFrame pool cell node) (fixed.framePool pool)) sub
  have hx := slot.held.2.1.root
  refine ⟨frameHeld keep slot.held,?_,?_⟩
  · unfold Record
    rw [keep.first x hx,keep.second x hx]
    exact slot.data
  · rw [sweepTag ins pool cell (sub x hx) node slot.data fixed]
    exact slot.tag

theorem Layout.Filled.sweep (filled : L.Filled count depth modulus value s)
    (ins : Inserted (.owner l) s t d) (cell : LinkCell L.occupiedSpace d)
    (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (fixed : Fixed (raised ((Site.owner l).returned t)) w) :
    L.Filled count depth modulus value w := by
  intro i lo n live
  exact sweepSlot (filled i lo n live) ins L.pool cell L.used_sub node fixed

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
