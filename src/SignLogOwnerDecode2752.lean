import SignLogOwnerInstall2752

/-! Decode the normalized paid coordinates. Only the startup path
buffer and the digest pick are needed for the installed owner slots. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {v : MachineState} {sa : Salt} {a : BitVec 256} {p : Place} {mark : Mark}

theorem pay_args (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) :
    Arguments (pay v sa a p) a p ∧ (pay v sa a p).getMem 4160 = a.extractLsb' 0 64 :=
  ⟨⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩,rfl⟩

theorem pay_above (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) :
    ∀ x : Word, 0x70678 ≤ x.toNat → (pay v sa a p).getMem x = v.getMem x := by
  intro x lo
  simp only [pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
  iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd lo (by decide))]

theorem pay_span (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) :
    PathWire.Span v (pay v sa a p) :=
  fun x lo _ => pay_above v sa a p x (by omega)

theorem decode_above (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) :
    ∀ x : Word, 0x70678 ≤ x.toNat → (decode (pay v sa a p)).getMem x = v.getMem x := by
  intro x lo
  refine Eq.trans ?_ (pay_above v sa a p x lo)
  apply Stores.attached_frame' (t := pay v sa a p) rfl rfl (paid_decode v sa a p).1
  refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd lo (by decide)

theorem decode_span (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) :
    PathWire.Span v (decode (pay v sa a p)) :=
  fun x lo _ => decode_above v sa a p x (by omega)

theorem pay_fields (v : MachineState) (sa : Salt) (pick : Uniform2752.Digest.pick mark a = some p) :
    let s := decode (pay v sa a p)
    let k := PathWire.profile p
    s.getMem 0x1900 = HT3.word k.val ∧ s.getMem 4368 = HT3.word (PathWire.ownerRow a k) := by
  let u := pay v sa a p
  obtain ⟨args,digest⟩ := pay_args v sa a p
  have coords := Stores.decoded' (t := u) rfl rfl (paid_decode v sa a p).1 args pick digest
  obtain ⟨w,run,_⟩ := Stores.to_attached (s := u) rfl rfl
  have result := (PathWire.owner_words (s := u) rfl rfl run args digest).2
  rw [Stores.attached_eq (s := u) rfl rfl run] at result
  exact ⟨coords.number,result⟩

theorem paid_slots (sa : Salt) (target : ℕ) (pick : Uniform2752.Digest.pick mark a = some p)
    (before : PathWire.Stored (PathWire.profile p) v) (pads : PathWire.ZeroPads v) :
    PathWire.SavedSlots (PathWire.profile p) (PathWire.ownerRow a (PathWire.profile p))
      (ownerStart v sa a p target) := by
  have span := decode_span v sa a p
  obtain ⟨num,idx⟩ := pay_fields v sa pick
  exact normalized_slots v sa a p target ⟨num,idx,before.move span,span.pads.zero pads⟩

#print axioms pay_args
#print axioms pay_above
#print axioms pay_span
#print axioms decode_above
#print axioms decode_span
#print axioms pay_fields
#print axioms paid_slots
end Alias29.U2752.SignerLog.Scan.TargetStages
