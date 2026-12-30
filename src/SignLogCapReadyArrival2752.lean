import SignLogCapReadySweep2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Interface at the next seek".
See also docs/reduction/SignLogCapMenuRebase2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree query)
open Signer.Scan.Stores.OwnerOffer.Callback (status)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.OfferWire (ownerModel)
open LogCap.OwnerPass (Context Selection pad slots)
open Uniform2752.GiveUp.LogRows.Orders (pack)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open TopSeek (field)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def ReadyArrival (h : Hash) (l : Tree) (p : Place) (c : Fin (newCT 0)) (a : BitVec 256)
    (sa : Salt) (X : OwnerData) (k : Nat) (b : Bool) (y : RowLabel) (xs : List RowLabel)
    (s : MachineState) (m : Nat) : Prop :=
  ∃ u i reserve ps d, Prefix image h ownerStop s u i ∧ i+9761+reserve ≤ m ∧
    pad u = pad s ∧ slots u = slots s ∧ Fresh (.owner l) u b y ps d xs ∧
    Control l p c (raised u) ∧ Context p a sa (raised u) ∧ (TopSeek.field (raised u) 24).toNat = k ∧
    EntryTree (raised u) (top (Signer.Scan.PathWire.owner (profile p))) (source (raised u)) ∧
    (∀ q ∈ ps, EntryTree (raised u) (top (Signer.Scan.PathWire.owner (profile p))) q) ∧
    ChildReady (raised u) ∧
    ∀ t, Boundary (.owner l) (raised u) t → Fixed (raised u) t → ChildReady t →
      ChildInsert.MenuSame (raised u) t → X (k+1) t reserve

variable {h : Hash} {l : Tree} {p : Place} {c : Fin (newCT 0)} {a : BitVec 256}
    {sa : Salt} {k : Nat} {X : OwnerData} {b : Bool} {y : RowLabel} {xs : List RowLabel}
    {u : MachineState × Nat}

theorem Checkpoint.readySweep (init : Checkpoint h l p c a sa X k u)
    (small : k < 24500) (cap : xs.length ≤ 256)
    (child : ∀ s m, Point l p c a sa k s → X k s m → ReadyArrival h l p c a sa X k b y xs s m) :
    ∃ B, Sweep (ownerModel h p l c (fun w => Context p a sa w ∧
      (status w (h (query w)) = 1 → Selection p a w))) h ownerStop
      (fun x => pack (ordered b x y)) (Checkpoint h l p c a sa X (k+1)) B ∧ B u xs := by
  obtain ⟨s,n,m,pre,work,refusals,credit,point,data⟩ := init
  obtain ⟨v,i,reserve,ps,d,path,room,refEq,creditEq,fresh,ctrl,ctx,index,cur,others,ready,keep⟩ :=
    child s m point data
  refine fresh.readySweep (reserve := reserve) (budget := u.2) (pre.trans path) (by omega)
    (refEq.trans refusals) (creditEq.trans credit) ctrl ctx ready
    (partners_of_trees a b cur others) (by omega) ?_
  intro w avail t len preRun budget same eq out control fixed result menu
  exact ⟨t,len,reserve,preRun,budget,same,eq,
    ⟨out.pc,out.ref,out.mode,by rw [out.next,index],out.clear,control,ctx.move fixed.inputs⟩,
    keep t out fixed result menu⟩

end Alias29.U2752.LogHeads.Bucket.Site
