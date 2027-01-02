import SignLogCapChildPhysicalRoot2752
import SignLogCapChildInstalledPrepared2752
import SignLogCapChildDebitReadback2752
import SignRingSeekFields
import SignHeadSources

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

section
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
(joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open scoped Classical
noncomputable section
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Alias29.U2752.LogCap.OwnerPass (Context Prepared)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Loop (History)
open Attached.Route (height)

variable {z tr s origin : MachineState} {mark : Mark} {fs : History Place}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

def memoryData (src : Source z tr g mark fs i j p s) (start : Start z tr g mark fs i j p s t)
    (tips : TipUnique (height p) g t) (old : Nat → Nat) : Data (height p) g t :=
  ⟨position src start,tips,old⟩

theorem physicalPrepared (src : Source z tr g mark fs i j p s)
    (start : Start z tr g mark fs i j p s t)
    (tips : TipUnique (height p) g t) (old : Nat → Nat)
    (good : ((memoryData src start tips old).root.rootOf g).Good 0)
    (ok : ¬ (memoryData src start tips old).root.ovfOf g)
    (choices : Signer.OwnerMenu.Choices t)
    (carry : (t.getMem 0x18f0).toNat = veto.val) (ctx : Context p a sa t)
    (credit : 1150000 ≤ LogCap.OwnerPass.slots t)
    (pre : Prefix SignerLog.image g ownerStop origin t n)
    (cost : n + (initial (height p).value.toNat).phi ≤ 700000000) :
    Prepared g veto (Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0) (((memoryData src start tips old).root.rootOf g).order 0) origin := by
  let m := memoryData src start tips old
  exact installedPrepared src start m.rowModel m.root good m.left m.right choices carry ctx
    credit ok pre cost

end
end

section
open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Alias29.U2752.LogCap.OwnerPass (Context)
open Alias29.U2752.SignerLog.Scan.TargetStages
(Primed SearchStart RingFields Buffers SaltWords readTarget)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Alias29.Contest.SaltWire (Salt)
open Attached.Route.HeadTrail (Earlier)
open PathWire (ownerRow)

variable {z tr s t : MachineState} {mark : Mark} {fs : History Place}
  {p : Place} {a : BitVec 256} {sa : Salt} {i j : Nat} {g : Hash} {h : Height}

theorem debit (start : Start z tr g mark fs i j p s t) :
    LogCap.OwnerPass.slots t = 1150000 ∧ readTarget t = readTarget s := by
  refine ⟨DebitReadback.credit start.installed,?_⟩
  unfold readTarget
  rw [start.search.ready.saved 0x18f0 (by decide) (by decide) (by decide)]

theorem primedContext (init : Primed p a sa s) (seek : SearchStart h s t)
    (ring : RingFields (PathWire.profile p) t) : Context p a sa t :=
  ⟨init.seek seek.ready seek.storage,ring⟩

theorem entryContext (src : Source z tr g mark fs i j p s)
    (start : Start z tr g mark fs i j p s t)
    (buf : Buffers (PathWire.profile p) (ownerRow a (PathWire.profile p)) s) (salt : SaltWords sa s)
    (ring : RingFields (PathWire.profile p) t) : Context p a sa t := by
  have r := start.search
  have table := (sourceFields src start).2.2
  exact ⟨⟨PathWire.Header.of_seek r.ready table,buf.seek r.ready r.storage,
    salt.seek r.storage⟩,ring⟩

theorem earlierFields {k : Fin 4} (old : Earlier k t) : RingFields k t := by
  intro i hi
  exact old i (hi.imp_right Or.inl)
end

section
open Alias29.U2752.SignerLog.Scan.TargetStages (RingFields AtSelect)
open OwnerFinish (fixed_triples)
variable {r s t u : MachineState} {k : Fin 4} {h : Height} {d : Nat}

structure CopyBounds (k : Fin 4) (r : MachineState) : Prop where
  guard : (r.getMem (8192+16) ++ (r.getMem (8192+8) ++ r.getMem 8192)).toNat < OwnerFinish.capacity k 1
  sibling : ∀ i, i < 44 → (r.getMem (Row2.src 8288 i + 16) ++
    (r.getMem (Row2.src 8288 i + 8) ++ r.getMem (Row2.src 8288 i))).toNat < OwnerFinish.capacity k (4+i)

theorem copiedFields (bounds : CopyBounds k r) (out : Row2.Output r s d) : RingFields k s := by
  intro i hi
  rcases hi with rfl|⟨lo,hi⟩
  · rw [Stores.Menu.guard_triple out.field]
    exact bounds.guard
  · have e := Stores.Menu.sibling_triple out.sibling (i := i-4) (by omega)
    have b := bounds.sibling (i-4) (by omega)
    rw [show 4+(i-4) = i by omega] at e b
    rw [e]
    exact b

theorem dispatchFields (ring : RingFields k s) (sel : AtSelect h s u)
    (out : Dispatched h u t) : RingFields k t := by
  obtain ⟨w,tree,_,_,_,_,mem⟩ := out.tree
  intro i hi
  have e := fixed_triples (s := s) (t := t) (fun x hx =>
    (tree.frame x ⟨by rintro rfl; exact absurd hx (by decide),by omega,by omega⟩
        (by unfold Beyond; omega)).trans
      ((mem x (by rintro rfl; exact absurd hx (by decide))).trans (sel.inputs x (by omega))))
    i (by omega) (by omega) (by omega)
  rw [e]
  exact ring i hi
end

section
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
(joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open scoped Classical
noncomputable section
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Alias29.U2752.LogCap.OwnerPass (Prepared)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Loop (History)
open Attached.Route (height)

variable {z tr s origin : MachineState} {mark : Mark} {fs : History Place}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

open Alias29.U2752.SignerLog.Scan.TargetStages
  (readTarget ownerStart Buffers SaltWords RingFields)
open PathWire (ownerRow)

theorem installedTarget (v : MachineState) (sa : Salt) (a : BitVec 256)
    (p : Place) (k : Nat) (small : k < 2^64) :
    readTarget ((ownerStart v sa a p k).setPC 0x69cc) = k := by
  change (BitVec.ofNat 64 k).toNat = k
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem entryPrepared (src : Source z tr g mark fs i j p s)
    (start : Start z tr g mark fs i j p s t)
    (tips : TipUnique (height p) g t) (old : Nat → Nat)
    (good : ((memoryData src start tips old).root.rootOf g).Good 0)
    (ok : ¬ (memoryData src start tips old).root.ovfOf g)
    (choices : Signer.OwnerMenu.Choices t)
    (target : readTarget s = veto.val)
    (buf : Buffers (PathWire.profile p) (ownerRow a (PathWire.profile p)) s)
    (salt : SaltWords sa s) (ring : RingFields (PathWire.profile p) t)
    (pre : Prefix SignerLog.image g ownerStop origin t n)
    (cost : n + (initial (height p).value.toNat).phi ≤ 700000000) :
    Prepared g veto (Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0) (((memoryData src start tips old).root.rootOf g).order 0) origin := by
  obtain ⟨slots,carry⟩ := debit start
  exact physicalPrepared src start tips old good ok choices (carry.trans target)
    (entryContext src start buf salt ring) slots.ge pre cost

end
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (cacheAtSeek)
open Attached.Route (height)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)

variable {z tr : MachineState} {mark : Mark} {fs : History Place} {p : Place}

open Alias29.U2752.LogCap.OwnerStart (Installation)
open Alias29.U2752.SignerLog.Scan.TargetStages (SearchStart)
theorem normRunning (seek0 : SearchStart (height p) s t) (inst : Installation (height p) t)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) :
    t.pc = (height p).seek ∧ t.getReg .x4 = framePtr 1 ∧ t.getReg .x3 = 0x100000 ∧
    Running (height p) g t lists v (fun _ => True) t (fun _ => 0) ∧
    (Successful (height p) g t (t.getMem 4320) lists v → Signer.OwnerMenu.Choices t →
        Inputs (height p) g t lists v) := by
  obtain ⟨w,pc,stack,_,pos,tree,run⟩ := inst
  have d := searchDepth seek0
  have seek := seek0.ready
  exact ⟨tree.seek.pc,tree.seek.node,tree.seek.ctrl,
    ⟨tree.frames pc run,fun _ lo hi _ => tree.paused lo hi,
      tree.childReady stack pos,fun _ _ => rfl,cacheAtSeek seek d g,
      tree.seek.root,tree.seek.pass,tree.seek.twin⟩,
    fun ok c => ⟨ok,c,d,seek.parameters.table,seek.parameters.digits⟩⟩

theorem normModel {Q V : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel}
    {answers : Q → Alias29.Shortage.Ans} (seek0 : SearchStart (height p) s t) (inst : Installation (height p) t)
    (model : RowModel (height p) g t (t.getMem 4320) tree answers)
    (M : RootModel Q V 0) (good : (M.rootOf answers).Good 0)
    (left : (tree 2).evalPhys answers = (M.left.evalPhys answers).map (List.map M.toLabel))
    (right : (tree 3).evalPhys answers = (M.right.evalPhys answers).map (List.map M.toLabel))
    (choices : Signer.OwnerMenu.Choices t) :
    ∃ rows vals, Running (height p) g t rows vals (fun _ => True) t (fun _ => 0) ∧
      Inputs (height p) g t rows vals ∧
      (∀ xs, M.left.evalPhys answers = some xs → rows 2 = xs.map M.toLabel) ∧
      (∀ ys, M.right.evalPhys answers = some ys → rows 3 = ys.map M.toLabel) := by
  obtain ⟨ls,rs,l,r,bl,br,ok⟩ := model.ofRoot M good left right
  obtain ⟨_,_,_,run,inputs⟩ := normRunning (g := g) seek0 inst (physicalLists tree answers)
    (labelsOf (physicalLists tree answers))
  refine ⟨_,_,run,inputs ok choices,?_,?_⟩
  · intro xs eq
    have := Option.some.inj (eq.symm.trans l)
    rw [this,bl]
  · intro ys eq
    have := Option.some.inj (eq.symm.trans r)
    rw [this,br]
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site (Point ordinal)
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

open Alias29.U2752.LogCap.OwnerStart (Installation)
open Alias29.U2752.SignerLog.Scan.TargetStages (SearchStart)
theorem normControl (table : Signer.HalfDecode.Table s)
    (f : SignerLog.Scan.OfferWire.FieldsAt s p) (seek0 : SearchStart (height p) s t) :
    Signer.OfferZero.Table t ∧ SignerLog.Scan.OfferWire.FieldsAt t p := by
  have r := seek0.ready
  refine ⟨table.preserve ?_,?_,?_⟩
  · intro q cell
    have := cell.bounds
    exact seek0.storage q (.inl (.inl (.inl (by omega))))
  · rw [r.fields 4320 (by decide) (by decide),f.pos]
  · intro k
    exact (r.fields _ (by fin_cases k <;> decide) (by fin_cases k <;> decide)).trans (f.digitAt k)

theorem normPoint (table : Signer.HalfDecode.Table s)
    (f : SignerLog.Scan.OfferWire.FieldsAt s p) (seek0 : SearchStart (height p) s t)
    (inst : Installation (height p) t) (carry : (t.getMem 0x18f0).toNat = veto.val) (more : OwnerOffer.count t ≠ 0)
    (ctx : Context p a sa t) :
    Point (offerTree (height p)) p veto a sa (ordinal true 0) t := by
  obtain ⟨tab,fields⟩ := normControl table f seek0
  obtain ⟨_,_,_,_,_,ready,_⟩ := inst
  obtain ⟨step,cur⟩ := ready.emptyCursor (i := 1) (by decide) (by cases height p <;> decide)
  have r := seek0.ready
  have ptr : t.getReg .x4 = framePtr 1 := ready.seek.node
  refine ⟨ready.seek.pc.trans (offerSeek _),ptr.trans ready.seek.root.symm,ready.seek.pass,?_,?_,
    ⟨ready.seek.node,ready.seek.ctrl,r.state,r.link.trans (offerLink _),tab,fields,carry,more,
      ready.seek.twin⟩,ctx⟩
  · rw [TopSeek.field,ptr,step]
    rfl
  · rw [TopSeek.field,ptr,cur]
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
