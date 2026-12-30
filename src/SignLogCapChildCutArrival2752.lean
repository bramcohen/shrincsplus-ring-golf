import SignLogCapChildCut2752
import SignLogCapChildPending2752
import SignLogCapReadyInsert2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Root cut and continuation".
See also docs/reduction/SignLogCapMenuRebase2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (Context pad slots)
open TopSeek (word)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

variable {P : Word → Prop} {start s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {j n m reserve : Nat} {y : RowLabel}
    {h : Hash} {c : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {X : OwnerData}
    {base alt : Word} {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}

theorem Insertion.cutArrival (call : Insertion P l p c b j y s) (pool : Pool P)
    (fresh : NewEntry (rowTag 0) xs j y) (bound : j < 12250)
    (bank : Planted P l p s b (xs.take j) base ps ends)
    (other : Planted P l p s (!b) ys alt qs peer)
    (apart : ∀ i r, ends i ≠ peer r)
    (space : ∀ i, ends i ≠ s.getReg .x8+28) (free : ∀ i, peer i ≠ s.getReg .x8+28)
    (zero : Append.pointer s (s.getReg .x8+28) = 0)
    (path : Prefix image h ownerStop start t n) (cut : Prefix image h ownerStop t s 42)
    (budget : n+12374+reserve ≤ m) (keep : ControlMemory start s)
    (ctx : Context p a sa start) (ready : ChildReady s)
    (next : ∀ t, Inserted (.owner l) s t (ends (rowTag 0 y)) →
      ∀ w, Boundary (.owner l) (raised ((Site.owner l).returned t)) w →
      Fixed (raised ((Site.owner l).returned t)) w → ChildReady w →
      ChildInsert.MenuSame (raised ((Site.owner l).returned t)) w →
      TwoBanks P l p w b (xs.take (j+1)) ys → X (ordinal b j+1) w reserve) :
    ReadyArrival h l p c a sa X (ordinal b j) b y (group (rowTag 0) (rowTag 0 y) ys) start m := by
  have valid := pool.entry _ call.area.root
  have pend := ChildInsert.pending valid (space (rowTag 0 y)) zero
  exact call.readyArrival pool fresh bound bank other apart space free pend
    (path.trans cut) (by omega) keep.counters.1 keep.counters.2
    (ctx.move keep.inputs) ready next

end Alias29.U2752.LogHeads.Bucket.Site
