import SignLogCapChildCutBank2752
import SignLogCapChildCutArrival2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Root cut and continuation".
See also docs/reduction/SignLogCapMenuRebase2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open ChildInsert (PairMemory)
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

theorem Insertion.bankArrival {H i r : Nat} {L : ChildInsert.Layout H} {A : Word → Prop}
    (call : Insertion L.occupiedSpace l p c b j y s) (same : PairMemory t s)
    (addr : s.getReg .x8 = TopHash.slot t)
    (hi : 2 ≤ i) (ci : L.cap i = 12250) (hr : 2 ≤ r) (cr : L.cap r = 12250)
    (sub : ∀ z, A z → L.occupiedSpace z) (unused : ¬ A (TopHash.slot t))
    (fresh : NewEntry (rowTag 0) xs j y) (bound : j < 12250)
    (bank : Planted L.occupiedSpace l p t b (xs.take j) (L.limit i) ps ends)
    (other : Planted L.occupiedSpace l p t (!b) ys (L.limit r) qs peer)
    (apart : ∀ i r, ends i ≠ peer r)
    (ours : ∀ k, ∀ w ∈ ps k, Allocated A t (top (Signer.Scan.PathWire.owner (profile p))) w)
    (theirs : ∀ k, ∀ w ∈ qs k, Allocated A t (top (Signer.Scan.PathWire.owner (profile p))) w)
    (zero : Append.pointer s (s.getReg .x8+28) = 0)
    (path : Prefix image h ownerStop start t n) (cut : Prefix image h ownerStop t s 42)
    (budget : n+12374+reserve ≤ m) (keep : ControlMemory start t)
    (ctx : Context p a sa start) (ready : ChildReady s)
    (next : ∀ t, Inserted (.owner l) s t (ends (rowTag 0 y)) →
      ∀ w, Boundary (.owner l) (raised ((Site.owner l).returned t)) w →
      Fixed (raised ((Site.owner l).returned t)) w → ChildReady w →
      ChildInsert.MenuSame (raised ((Site.owner l).returned t)) w →
      TwoBanks L.occupiedSpace l p w b (xs.take (j+1)) ys → X (ordinal b j+1) w reserve) :
    ReadyArrival h l p c a sa X (ordinal b j) b y (group (rowTag 0) (rowTag 0 y) ys) start m := by
  have slot : L.occupiedSpace (TopHash.slot t) := addr ▸ call.area.root
  obtain ⟨left,space⟩ := same.bank bank hi ci slot sub unused ours
  obtain ⟨right,free⟩ := same.bank other hr cr slot sub unused theirs
  have ctrl : ControlMemory start s := fun z hz => (same.controls z hz).trans (keep z hz)
  rw [← addr] at space free
  exact call.cutArrival L.pool fresh bound left right apart space free zero path cut
    budget ctrl ctx ready next

end Alias29.U2752.LogHeads.Bucket.Site
