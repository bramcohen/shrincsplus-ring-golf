import SignLogCapChildReady2752
import SignLogCapMenuRebase2752

namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

section
open Signer.Scan.Stores.OwnerOffer (Tree count query)
open Signer.Scan.Stores.OwnerOffer.Callback (status)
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
variable {l : Tree} {p : Place} {c : Fin (newCT 0)} {h : Hash} {d : Word}
    {ps : List Word} {xs : List RowLabel} {reserve budget n : ℕ} {s u : MachineState}
    {b : Bool} {y : RowLabel} {a : BitVec 256} {sa : Salt} {P : MachineState × ℕ → Prop}

theorem OwnerBlock.readyBoundary
    (a : OwnerBlock h l p c b y d s ps xs (18+reserve) (u,budget) [])
    (ready : ChildReady s) (root : s.getReg .x4 = 0x101040) (ptr : s.getReg .x20 = source s)
    (small : (TopSeek.field s 24).toNat+1 < 2^32) :
    ∃ t i, Prefix image h ownerStop u t i ∧ i+reserve ≤ budget ∧
      pad t = pad u ∧ slots t = slots u ∧ Boundary (.owner l) s t ∧
      Control l p c t ∧ Fixed s t ∧ ChildReady t ∧ ChildInsert.MenuSame s t := by
  obtain ⟨w,qs,t,i,path,room,refusals,credit,seen,scan,frame,adv⟩ := a.next
  have area := seen.protectedArea (owner_returns h l)
  obtain ⟨control,keep⟩ := frame.control.exit adv
  have first := seen.remaining ptr
  exact ⟨t,i,path,room,refusals,credit,area.boundary root scan.row frame.twins adv small,
    control,(fun q hq => (keep q hq).trans (first.fixed q hq)),
    (seen.childReady ready).advance scan.zone.root adv,
    (ChildInsert.reachMenu seen).trans (ChildInsert.advanceMenu scan.zone.root adv)⟩

theorem Fresh.readySweep (fresh : Fresh (.owner l) s b y ps d xs)
    (pre : Prefix image h ownerStop u s n) (budgetOk : n+15+38*xs.length+(18+reserve) ≤ budget)
    (refusals : pad s = pad u) (credit : slots s = slots u)
    (start : Control l p c (raised s)) (ctx : Context p a sa (raised s))
    (ready : ChildReady (raised s))
    (partners : Partners p a (raised s) b ps) (small : (TopSeek.field (raised s) 24).toNat+1 < 2^32)
    (finish : ∀ v m t i, Prefix image h ownerStop v t i → i+reserve ≤ m →
      pad t = pad v → slots t = slots v → Boundary (.owner l) (raised s) t →
      Control l p c t → Fixed (raised s) t → ChildReady t → ChildInsert.MenuSame (raised s) t → P (v,m)) :
    ∃ B, Sweep (ownerModel h p l c (fun w => Context p a sa w ∧
      (status w (h (query w)) = 1 → Selection p a w))) h ownerStop
      (fun x => pack (ordered b x y)) P B ∧ B (u,budget) xs := by
  obtain ⟨w,path,get,scan,ptr⟩ := fresh.scan h
  have frame := start.frame get partners.current partners.others
  have fixed : Fixed (raised s) w := fun q _ => congrFun get.mem q
  have sel := selects_of_partners (h := h) (l := l) (c := c) (xs := xs) (d := d)
    (y := y) ptr (ctx.move fixed.inputs) (partners.reload get)
  refine ⟨_,(owner_block (reserve := 18+reserve) sel).sweep ?_,
    owner_start (s := (u,budget)) (pre.trans path) budgetOk ?_ ?_ scan frame ptr⟩
  · rintro ⟨v,m⟩ last
    obtain ⟨t,i,walk,room,padEq,slotsEq,exit,control,stay,result,menu⟩ :=
      last.readyBoundary (ready.reload get) frame.node ptr (by rw [get.same.bit]; exact small)
    exact finish v m t i walk room padEq slotsEq (exit.before get) control
      (fun q hq => (stay q hq).trans (fixed q hq)) result ((ChildInsert.reloadMenu get).trans menu)
  · refine Eq.trans ?_ refusals
    unfold pad MachineState.getMem
    rw [get.mem]
    rfl
  · refine Eq.trans ?_ credit
    unfold slots count MachineState.getWord32 MachineState.getMem
    rw [get.mem]
    rfl
end

section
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
end

end Alias29.U2752.LogHeads.Bucket.Site
