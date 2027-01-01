import SignLogCapChildNormPoint2752

/-! See docs/reduction/SignLogCapChildNormalized2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Alias29.U2752.LogHeads.Bucket.Site (Point AtChild Pick ordinal ordinalFrames rootWindow)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (RootPair cutControl)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Alias29.U2752.LogCap.OwnerPass (Context)
open Attached.Route (height)
open Uniform2752.Digest (Mark)
open Uniform2752.Loop (History)
open OwnerPath (top)
variable {z tr : MachineState} {mark : Mark} {fs : History Place}
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel)
open Alias29.U2752.LogHeads.Bucket.Site (physical_owner_ready selectedAt)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)
open Alias29.U2752.LogCap.OwnerPass (Handle Prepared pad)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer)
set_option maxRecDepth 22000

open Alias29.U2752.LogCap.OwnerPass (caller handle)

open Alias29.U2752.LogCap.OwnerStart (Installation)
open Alias29.U2752.SignerLog.Scan.TargetStages (SearchStart)
theorem normPad (seek0 : SearchStart h s t) : pad t = 0 := by
  obtain ⟨_,_,out⟩ := seek0.tree
  obtain ⟨_,ready,_,_,_,zero,_⟩ := out.tree
  unfold pad
  rw [ready.frame 0x18f8 (by unfold OutsideTree; decide) (by unfold Beyond; decide),zero]
  rfl

theorem normPrepared {origin : MachineState} {Q V : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel}
    {answers : Q → Alias29.Shortage.Ans}
    (table : Signer.HalfDecode.Table s) (f : SignerLog.Scan.OfferWire.FieldsAt s p)
    (seek0 : SearchStart (height p) s t) (inst : Installation (height p) t)
    (model : RowModel (height p) g t (t.getMem 4320) tree answers)
    (M : RootModel Q V 0) (good : (M.rootOf answers).Good 0)
    (left : (tree 2).evalPhys answers = (M.left.evalPhys answers).map (List.map M.toLabel))
    (right : (tree 3).evalPhys answers = (M.right.evalPhys answers).map (List.map M.toLabel))
    (choices : Signer.OwnerMenu.Choices t)
    (carry : (t.getMem 0x18f0).toNat = veto.val) (ctx : Context p a sa t)
    (credit : 1150000 ≤ LogCap.OwnerPass.slots t) (ok : ¬ M.ovfOf answers)
    (pre : Prefix SignerLog.image g ownerStop origin t n)
    (cost : n + (initial (height p).value.toNat).phi ≤ 700000000) :
    Prepared g veto (Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0) ((M.rootOf answers).order 0) origin := by
  have more : OwnerOffer.count t ≠ 0 := by
    intro eq
    unfold LogCap.OwnerPass.slots at credit
    rw [eq] at credit
    exact absurd credit (by decide)
  refine physical_owner_ready (b := (initial (height p).value.toNat).phi) M answers good ok
    ?_ (ownerCallback g p a sa) pre (normPad seek0) credit cost
  obtain ⟨rows,vals,run,inputs,bl,br⟩ := normModel seek0 inst model M good left right choices
  have point := normPoint table f seek0 inst carry more ctx
  obtain ⟨_,_,_,_,_,ready,_⟩ := inst
  intro ls rs lft rgt _ _
  refine ⟨OwnerState (height p) g (offerTree (height p)) p rows vals,?_,
    point,ready.initialState run inputs _ _⟩
  rw [← bl ls lft,← br rs rgt]
  exact ownerSteps (firstHeight p)

#print axioms normPrepared
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
