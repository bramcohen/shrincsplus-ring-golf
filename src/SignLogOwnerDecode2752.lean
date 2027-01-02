import SignLogOwnerStored2752
import SignLogSegments2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

theorem install_above (s : MachineState) (target cursor : ℕ) (pc : Word) :
    ∀ x : Word, 0x70678 ≤ x.toNat → (install s target cursor pc).getMem x = s.getMem x := by
  intro x hx
  simp only [install,MachineState.getMem_setPC,MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hx (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hx (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hx (by decide))]

theorem install_span (s : MachineState) (target cursor : ℕ) (pc : Word) :
    PathWire.Span s (install s target cursor pc) :=
  fun x lo _ => install_above s target cursor pc x (by omega)

theorem install_slots (s : MachineState) (target r : ℕ) (pc : Word) (k : Fin 4)
    (number : s.getMem 0x1900 = HT3.word k.val) (index : s.getMem 4368 = HT3.word r)
    (slots : PathWire.Stored k s) (z : PathWire.ZeroPads s) :
    PathWire.SavedSlots k r (install s target (PathWire.ownerStart k) pc) := by
  have span := install_span s target (PathWire.ownerStart k) pc
  exact ⟨number,rfl,index,slots.move span,span.pads.zero z⟩

theorem normalized_slots (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) (target : ℕ)
    (ready : let s := decode (pay v sa a p)
             let k := PathWire.profile p
             s.getMem 0x1900 = HT3.word k.val ∧
             s.getMem 4368 = HT3.word (PathWire.ownerRow a k) ∧
             PathWire.Stored k s ∧ PathWire.ZeroPads s) :
    PathWire.SavedSlots (PathWire.profile p) (PathWire.ownerRow a (PathWire.profile p))
      (ownerStart v sa a p target) := by
  obtain ⟨number,index,slots,z⟩ := ready
  rw [ownerStart,Attached.Route.owner_cursor]
  exact install_slots _ _ _ _ _ number index slots z
end
section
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
end
end Alias29.U2752.SignerLog.Scan.TargetStages
