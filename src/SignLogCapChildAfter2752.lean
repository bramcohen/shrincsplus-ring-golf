import SignLogCapChildCounted2752
import SignLogCapChildCut2752
import SignLogCapChildCutBank2752
import SignLogCapChildPending2752
import SignLogCapReadyInsert2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Root cut and continuation". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.Lower (children)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {s t u w entry : MachineState} {P : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j : Nat} {x d : Word} {y : RowLabel}

theorem frameJoin (a : TreeFrame P s t) (b : TreeFrame P t u) : TreeFrame P s u :=
  ⟨fun q h => (b.outside q h).trans (a.outside q h),
   fun q h => (b.first q h).trans (a.first q h),
   fun q h => (b.second q h).trans (a.second q h),
   fun q h => (b.pair q h).trans (a.pair q h)⟩

theorem frameSilent (a : TreeFrame P s t) : Silent s t :=
  Silent.outside fun z lo hi => a.outside z (.inr (.inl ⟨lo,hi⟩))

theorem frameLive (a : TreeFrame P s t) (area : Allocated P s j x)
    (live : LiveLeaves s j x) : LiveLeaves t j x := by
  induction j generalizing x with
  | zero => exact LiveTip.move live (frameSilent a).keep (a.outside _ (.inl (by decide))) (a.pair x area)
  | succ j ih =>
    rw [Allocated] at area
    rw [LiveLeaves] at live
    have eq : children t x = children s x := by simp only [children,a.pair x area.1]
    rw [LiveLeaves,eq]
    exact ⟨ih area.2.1 live.1,ih area.2.2 live.2⟩

theorem frameHeld (a : TreeFrame P s t) (old : Held P s j x) : Held P t j x := by
  obtain ⟨tree,area⟩ := a.move old.1 old.2.1
  exact ⟨tree,area,frameLive a old.2.1 old.2.2⟩

theorem afterFrame {h : Hash} (call : Insertion P l p c b j y s)
    (pool : Pool P) (cell : LinkCell P d) (ins : Inserted (.owner l) s t d)
    (fixed : Fixed (raised ((Site.owner l).returned t)) w) (cache : CacheOK h entry s) :
    CacheOK h entry w ∧ TreeFrame P s w ∧
    ∀ i z, Held P s i z → Held P w i z := by
  have keep := frameJoin (ins.treeFrame pool cell call.node) (fixed.framePool pool)
  exact ⟨(frameSilent keep).cache cache,keep,fun _ _ => frameHeld keep⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
