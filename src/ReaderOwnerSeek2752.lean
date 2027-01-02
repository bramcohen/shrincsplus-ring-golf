import ReaderOwnerBoot2752
import SignLogA5Search2752
import SignLogCapPacket2752

/-! R3oOwner2752 §2. Expose the entry witness at the same seek as the copied fields. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open Stores.Owner (Height OutsideMenu)
open Stores.Owner.LogRows (dispatchInstalled)
open Stores.Menu (Parameters High)
open Stores.RingMeta (SameInputs digitAt)
open Attached.Route (height)
open RingRows.LogCharge (AtClear ExtraFrame price_bound)
open RowWindow (Charge)
open Retry.A5 (Quiet extraInstalled emptyChoices FreshCounters)
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
attribute [local irreducible] RingRows.price

/-- Definitionally LogCap.OwnerStart.Installation on the child branch. -/
def InstalledCut (d : Height) (t : MachineState) :=
  ∃ v : MachineState, v.pc = d.entry ∧ v.getReg .x2 = 0x18d0 ∧ v.getReg .x1 = d.link ∧
    v.getReg .x11 = v.getMem 4320 ∧ Stores.Owner.LogRows.Ready d v t ∧
    Steps image v (d.cost+390) (d.cost+390) t

theorem seekInstalledWithHeaders {s u : MachineState} {d : Height}
    (h : Hash) (a : Parameters s) (r : AtClear d.value.toNat s u) :
    ∃ t, Charge h u t 0 28099 ∧ SearchStart d s t ∧ KeptCopy u t ∧
      ExtraFrame u t ∧ InstalledCut d t ∧ FreshCounters t ∧
      Stores.Owner.LogRows.JoinHeaders.Installed d t := by
  have lim : d.count ≤ 64 := by cases d <;> decide
  have count : (u.getReg .x26).toNat = d.count := by rw [r.owners]; cases d <;> decide
  obtain ⟨v,prep,pc,stack,mem,flags⟩ :=
    Stores.Owner.LogMenu.quietClear h r.pc (by cases d <;> decide) lim count
  have start : AtSelect d u v :=
    ⟨pc,stack.trans r.state,
     (mem 4376 (by unfold OutsideMenu; decide)).trans (BitVec.eq_of_toNat_eq r.height),flags,mem⟩
  obtain ⟨t,run,out,w,entry,steps,ready,base,pos⟩ := dispatchInstalled start.pc start.stack start.depth
  have endpc : t.pc = d.seek := by
    obtain ⟨_,tree,_⟩ := out.tree
    exact tree.seek.pc
  have pre := Issue.OwnerExit.stopped h run (by rw [endpc]; cases d <;> decide)
  have both := prep.trans (Quiet.ofSteps run pre)
  have cost : 4+384*d.count+(d.total+390) ≤ 28099 := by cases d <;> decide
  have seek := search_start a ⟨u,r,start⟩ out
  have facts := Stores.Owner.LogRows.Counters.dispatchFacts start.pc start.stack start.depth run
  exact ⟨t,both.bill.weaken cost,seek,installed start out,extraInstalled start out,
    ⟨w,entry,base,ready.link.symm.trans seek.ready.link,pos,ready,steps⟩,
    ⟨facts.1,Stores.Owner.LogRows.Counters.dispatchPad out⟩,facts.2⟩

theorem seekInstalled {s u : MachineState} {d : Height}
    (h : Hash) (a : Parameters s) (r : AtClear d.value.toNat s u) :
    ∃ t, Charge h u t 0 28099 ∧ SearchStart d s t ∧ KeptCopy u t ∧
      ExtraFrame u t ∧ InstalledCut d t := by
  obtain ⟨t,charge,seek,kept,frame,inst,_,_⟩ := seekInstalledWithHeaders h a r
  exact ⟨t,charge,seek,kept,frame,inst⟩

variable {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {v : MachineState} {mark : Mark} {a : BitVec 256} {p : Place}

theorem startPosition (v : MachineState) (sa : Salt) (target : ℕ)
    (pick : Uniform2752.Digest.pick mark a = some p) :
    ((ownerStart v sa a p target).getMem 4320).toNat = Packets.pos p := by
  obtain ⟨args,digest⟩ := pay_args v sa a p
  have coords := Stores.decoded' (t := pay v sa a p) rfl rfl (paid_decode v sa a p).1 args pick digest
  have fields : OfferWire.FieldsAt (ownerStart v sa a p target) p := by
    apply OfferWire.fields coords
    intro x hx
    unfold Attached.Route.Fields at hx
    simp only [ownerStart,install,MachineState.getMem_setPC,MachineState.writeWords]
    iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hx (by decide))]
  rw [fields.pos]
  unfold SignerLog.Keys.pos Packets.pos
  omega

theorem normCounts {boot : MachineState} (ok : LogCap.HasCounts boot)
    (sa : Salt) (a : BitVec 256) (p : Place) (target : ℕ) :
    LogCap.HasCounts ((ownerStart boot sa a p target).setPC 0x69cc) := by
  apply allCounts.preserve ok
  intro q cell
  obtain ⟨lo,hi⟩ := cell.bounds
  simp only [ownerStart,install,MachineState.getMem_setPC,MachineState.writeWords]
  iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd lo (by decide))]
  refine Eq.trans (Stores.attached_frame' (t := pay boot sa a p) rfl rfl
    (paid_decode boot sa a p).1 q ?_) ?_
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      first | exact absurd lo (by decide) | exact absurd hi (by decide)
  · simp only [pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd lo (by decide))]

theorem FixedBoot.seek (boot : FixedBoot input v) (h : Hash) (sa : Salt) (target : ℕ)
    (pick : Uniform2752.Digest.pick mark a = some p) :
    let origin := ownerStart v sa a p target
    let s := origin.setPC 0x69cc
    ∃ t n, SearchStart (height p) s t ∧ InstalledCut (height p) t ∧
      (∀ k, RingFields k t) ∧ emptyChoices t ∧ High (initialState legacy2752 .sign input) t ∧
      Prefix image h ownerStop origin t n ∧ n ≤ 33688580 := by
  intro origin s
  obtain ⟨init,legal,empty⟩ := boot.primed sa target pick
  have high : High (initialState legacy2752 .sign input) v :=
    fun q lo => boot.frame q (by omega)
  have digit : (s.getByte (digitAt 45)).toNat ≤ 13 := by
    have before : FieldConstants (pay v sa a p) :=
      ((FieldConstants.initial input).keep high).keep fun q hq => pay_above v sa a p q (by omega)
    change (origin.getByte (digitAt 45)).toNat ≤ 13
    rw [MachineState.getByte,show origin = ownerStart v sa a p target from rfl,ownerStart,
      install_low _ _ _ _ _ (by decide)]
    exact RingDigits.decoder45 rfl before
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  have entry : RingRows.Twin.Entry (height p).value.toNat s :=
    ⟨init.pc,init.stack,congrArg BitVec.toNat init.height,init.parameters.caps⟩
  have same : SameInputs s s := ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have seed : Seeded s s := fun _ _ => rfl
  obtain ⟨x,_,run,extra,_,fields,_⟩ := RingRows.Twin.clearTraced (s := s) (t := s) h
    (startPosition v sa target pick) entry entry lo hi same rfl seed seed legal digit
  obtain ⟨t,charge,seek,kept,frame,inst⟩ := seekInstalled (d := height p) h init.parameters run.l
  obtain ⟨n,path,bound⟩ := (run.left.trans charge).prefixRun
  have full := extra.trans frame
  have price := price_bound lo hi
  refine ⟨t,_,seek,inst,?_,?_,?_,(owner_jump origin h rfl).trans path,by omega⟩
  · intro k m hm
    rw [kept.inputs.triple m (by omega)]
    exact fields k m hm
  · intro q lower upper
    exact (full q (.inr (.inr lower))).trans (empty q lower upper)
  · intro q lower
    exact (full q (.inr (.inr (by omega)))).trans
      ((install_above _ _ _ _ q (by omega)).trans
        ((decode_above v sa a p q (by omega)).trans (high q lower)))

#print axioms seekInstalledWithHeaders
#print axioms seekInstalled
#print axioms normCounts
#print axioms startPosition
#print axioms FixedBoot.seek
end Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
