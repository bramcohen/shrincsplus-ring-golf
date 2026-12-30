import SignLogCapReadyArrival2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Interface at the next seek".
See also docs/reduction/SignLogCapMenuRebase2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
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
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

variable {P : Word → Prop} {s u : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {j i m reserve : Nat} {y : RowLabel}
    {h : Hash} {c : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {X : OwnerData}

theorem TwoBanks.readyArrival (banks : TwoBanks P l p (raised u) b xs ys) (pool : Pool P)
    (path : Prefix image h ownerStop s u i) (budget : i+9761+reserve ≤ m)
    (refusals : pad u = pad s) (credit : slots u = slots s)
    (pc : u.pc = loc (Site.owner l).seek 18) (node : u.getReg .x4 = (Site.owner l).childFrame b)
    (pick : Pick (.owner l) (raised u) b j) (bound : j < 12250)
    (ctrl : Control l p c (raised u)) (ctx : Context p a sa (raised u))
    (current : EntryTree (raised u) (top (Signer.Scan.PathWire.owner (profile p)))
      ((Site.owner l).itemPtr (raised u) b j))
    (data : Record (raised u) ((Site.owner l).itemPtr (raised u) b j) y)
    (tag : Append.pointer (raised u) ((Site.owner l).itemPtr (raised u) b j+24) =
      BitVec.ofNat 64 (rowTag 0 y).val)
    (ready : ChildReady (raised u))
    (next : ∀ t, Boundary (.owner l) (raised u) t → Fixed (raised u) t → ChildReady t →
      ChildInsert.MenuSame (raised u) t →
      TwoBanks P l p t b xs ys → X (ordinal b j+1) t reserve) :
    ReadyArrival h l p c a sa X (ordinal b j) b y (group (rowTag 0) (rowTag 0 y) ys) s m := by
  have opp : Resident l p (raised u) (!b) ys := by
    obtain ⟨_,_,_,_,_,_,_,other,_⟩ := banks
    exact other.resident
  obtain ⟨ps,d,fresh,tree,others⟩ := opp.scan pick bound pc node current data tag
  exact ⟨u,i,reserve,ps,d,path,budget,refusals,credit,fresh,ctrl,ctx,pick.step,tree,others,ready,
    fun t out fixed result menu => next t out fixed result menu (banks.move pool out fixed)⟩

end Alias29.U2752.LogHeads.Bucket.Site
