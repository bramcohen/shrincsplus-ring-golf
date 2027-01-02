import SignLogCapChildNormPoint2752
import SignLogCapChildNormSeek2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogCap.OwnerPass (Context)
open Attached.Route (height)
open Uniform2752.Digest (Mark)
open Uniform2752.Loop (History)
variable {z tr : MachineState} {mark : Mark} {fs : History Place}
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel)
open Alias29.U2752.LogHeads.Bucket.Site (physical_owner_ready)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)
open Alias29.U2752.LogCap.OwnerPass (Prepared pad)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer)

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
end

section
open Alias29.U2752.LogCap.OwnerStart (Installation)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial room)
open Alias29.U2752.SignerLog.Scan.TargetStages
(SearchStart Primed ownerStart readTarget RingFields)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open Attached.Route (height)

variable {boot s t : MachineState} {mark : Mark} {g : Hash}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

open RingRows.LogCharge (price_bound to_clear)
open Alias29.U2752.SignerLog.Scan.TargetStages (installedSearch owner_jump select_start)
attribute [local irreducible] RingRows.price

theorem normReserve (d : Height) (bound : n ≤ 33688580) :
    n + (initial d.value.toNat).phi ≤ 700000000 := by
  cases d
  · change n + (initial 4).phi ≤ 700000000
    rw [← room.1]
    omega
  · change n + (initial 5).phi ≤ 700000000
    rw [← room.2.1]
    omega
  · change n + (initial 6).phi ≤ 700000000
    rw [← room.2.2]
    omega

theorem normPrefix (g : Hash) {origin : MachineState} (pc : origin.pc = 0x20ac)
    (init : Primed p a sa (origin.setPC 0x69cc)) :
    ∃ t n, SearchStart (height p) (origin.setPC 0x69cc) t ∧ Installation (height p) t ∧
      Prefix SignerLog.image g ownerStop origin t n ∧
      n + (initial (height p).value.toNat).phi ≤ 700000000 := by
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  obtain ⟨u,path,done⟩ := to_clear g init.pc init.stack (congrArg BitVec.toNat init.height)
    lo hi init.parameters.caps
  obtain ⟨v,clear,sel⟩ := select_start (d := height p) g done
  obtain ⟨t,last,seek,inst⟩ := installedSearch (d := height p) g init.parameters ⟨u,done,sel⟩
  obtain ⟨k,pre,bound⟩ := ((path.trans clear).trans last).prefixRun
  have price := price_bound lo hi
  exact ⟨t,_,seek,inst,(owner_jump origin g pc).trans pre,normReserve _ (by omega)⟩
end

section
open Alias29.U2752.SignerLog.Scan.OfferWire (FieldsAt)
open Alias29.U2752.SignerLog.Scan.TargetStages
(SearchStart Primed ownerStart readTarget RingFields)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)

variable {boot s t : MachineState} {mark : Mark} {g : Hash}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

open Alias29.U2752.SignerLog.Scan.TargetStages (pay_args paid_decode)

theorem normFields (boot : MachineState) (sa : Salt) (target : Nat)
    (pick : Uniform2752.Digest.pick mark a = some p) :
    FieldsAt ((ownerStart boot sa a p target).setPC 0x69cc) p := by
  obtain ⟨args,digest⟩ := pay_args boot sa a p
  have coords := Stores.decoded' (t := SignerLog.Scan.TargetStages.pay boot sa a p) rfl rfl
    (paid_decode boot sa a p).1 args pick digest
  apply SignerLog.Scan.OfferWire.fields coords
  intro x hx
  unfold Attached.Route.Fields at hx
  simp only [ownerStart,SignerLog.Scan.TargetStages.install,MachineState.getMem_setPC,MachineState.writeWords]
  iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hx (by decide))]

theorem normTable (tab : Signer.HalfDecode.Table boot) (sa : Salt) (a : BitVec 256)
    (p : Place) (target : Nat) :
    Signer.HalfDecode.Table ((ownerStart boot sa a p target).setPC 0x69cc) := by
  apply tab.preserve
  intro x cell
  obtain ⟨lo,hi⟩ := cell.bounds
  simp only [ownerStart,SignerLog.Scan.TargetStages.install,MachineState.getMem_setPC,MachineState.writeWords]
  iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd lo (by decide))]
  refine Eq.trans (Stores.attached_frame' (t := SignerLog.Scan.TargetStages.pay boot sa a p) rfl rfl
    (paid_decode boot sa a p).1 x ?_) ?_
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      first | exact absurd lo (by decide) | exact absurd hi (by decide)
  · simp only [SignerLog.Scan.TargetStages.pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd lo (by decide))]

theorem normPosition (f : FieldsAt s p) : Position s := by
  unfold Position
  rw [f.pos]
  exact (SignerLog.Keys.pos_lt p).trans (by decide)
end

section
open Alias29.U2752.LogCap.OwnerStart (Installation)
open Alias29.U2752.LogCap.OwnerPass (Prepared)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer)
open Alias29.U2752.SignerLog.Scan.TargetStages
(SearchStart Primed ownerStart readTarget RingFields)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open Attached.Route (height)

variable {boot s t : MachineState} {mark : Mark} {g : Hash}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

theorem normalizedPrepared
    (tab : Signer.HalfDecode.Table boot) (pick : Uniform2752.Digest.pick mark a = some p)
    (init : Primed p a sa ((ownerStart boot sa a p veto.val).setPC 0x69cc))
    (seek : SearchStart (height p) ((ownerStart boot sa a p veto.val).setPC 0x69cc) t)
    (inst : Installation (height p) t) (model : Data (height p) g t)
    (good : (model.root.rootOf g).Good 0) (ok : ¬ model.root.ovfOf g)
    (choices : Signer.OwnerMenu.Choices t) (ring : RingFields (PathWire.profile p) t)
    (pre : Prefix SignerLog.image g ownerStop (ownerStart boot sa a p veto.val) t n)
    (cost : n + (initial (height p).value.toNat).phi ≤ 700000000) :
    Prepared g veto (Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0) ((model.root.rootOf g).order 0)
      (ownerStart boot sa a p veto.val) := by
  have carry : (t.getMem 0x18f0).toNat = veto.val := by
    rw [seek.ready.saved 0x18f0 (by decide) (by decide) (by decide)]
    exact installedTarget boot sa a p veto.val (veto.isLt.trans (by decide))
  exact normPrepared (normTable tab sa a p veto.val) (normFields boot sa veto.val pick)
    seek inst model.rowModel model.root good model.left model.right choices carry
    (primedContext init seek ring) (DebitReadback.credit inst).ge ok pre cost

theorem normalizedOwner (g : Hash) (tab : Signer.HalfDecode.Table boot)
    (pick : Uniform2752.Digest.pick mark a = some p)
    (init : Primed p a sa ((ownerStart boot sa a p veto.val).setPC 0x69cc)) :
    ∃ t, SearchStart (height p) ((ownerStart boot sa a p veto.val).setPC 0x69cc) t ∧
      Installation (height p) t ∧
      ∃ pos : Position t, ∀ (tips : TipUnique (height p) g t) (old : Nat → Nat),
        let model : Data (height p) g t := ⟨pos,tips,old⟩
        (model.root.rootOf g).Good 0 → ¬ model.root.ovfOf g →
        Signer.OwnerMenu.Choices t → RingFields (PathWire.profile p) t →
        Prepared g veto (Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0) ((model.root.rootOf g).order 0)
          (ownerStart boot sa a p veto.val) := by
  obtain ⟨t,n,seek,inst,pre,cost⟩ := normPrefix g rfl init
  have f := (normControl (normTable tab sa a p veto.val) (normFields boot sa veto.val pick) seek).2
  refine ⟨t,seek,inst,normPosition f,?_⟩
  intro tips old model good ok choices ring
  exact normalizedPrepared tab pick init seek inst model good ok choices ring pre cost
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
