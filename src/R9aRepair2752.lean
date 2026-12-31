import ReaderWriterReplay2752
import SignLogTargetReplay2752

/-! See R9aOwner2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Reader.Replay
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.SignRows (Stages AddressStages)
open Scan.TargetStages (S visit model launch ownerStart Covers C R)
variable {sk : SecretKey} {m : Message} {h : Hash} {p : Place}
  {sa : Salt} {a : BitVec 256} {retained : Place → Bool} {mark : Mark}

open Uniform2752.Digest (Packet)
open Uniform2752.GiveUp.Phys (ReplayFacts)

theorem picked_at (mark : Mark) (p : Place) : ∃ a, pick mark a = some p := by
  have bound : 0 < Alias29.rawMass p := by
    unfold Alias29.rawMass Alias29.multiplicity
    split_ifs <;> decide
  let x : Packet := ⟨p,0,⟨0,bound⟩,(0,0),0,0⟩
  let y := Uniform2752.Digest.layout.symm (x,mark x)
  refine ⟨y.val,?_⟩
  unfold pick
  rw [dif_pos y.property]
  change (if (Uniform2752.Digest.layout y).2 = mark (Uniform2752.Digest.layout y).1 then some (Uniform2752.Digest.layout y).1.1 else none) = some p
  rw [show Uniform2752.Digest.layout y = (x,mark x) from Uniform2752.Digest.layout.apply_symm_apply _,if_pos rfl]

def repair (mark : Mark) (a : BitVec 256) (p : Place) : BitVec 256 :=
  if pick mark a = some p then a else Classical.choose (picked_at mark p)

theorem repair_picks (mark : Mark) (a : BitVec 256) (p : Place) :
    pick mark (repair mark a p) = some p := by
  unfold repair
  split
  · assumption
  · exact Classical.choose_spec (picked_at mark p)

def paidModel (sk : SecretKey) (m : Message) (mark : Mark) : AddressStages ℕ Unit :=
  { model sk m with owner := fun r b v => (model sk m).owner r (repair mark b v) v }

theorem paid_replay {D : Finset Query} (sk : SecretKey) (m : Message) (mark : Mark)
    (s : MachineState) (cover : Covers D) :
    ReplayFacts s (paidModel sk m mark).visit (paidModel sk m mark).S (C s D) (R D) := by
  have reg := Scan.TargetStages.regions sk m s cover
  exact (paidModel sk m mark).replay s _ _
    ⟨reg.top,reg.middle,reg.bottom,reg.noMsgC,reg.noMsgR⟩

theorem paid_visit (sk : SecretKey) (m : Message) (sa : Salt) (hit : pick mark a = some p) :
    (paidModel sk m mark).visit sa a p = visit sk m sa a p := by
  have eq : repair mark a p = a := if_pos hit
  unfold visit AddressStages.visit Stages.compose
  simp only [paidModel,AddressStages.S,eq]

#print axioms paidModel
#print axioms repair

#print axioms picked_at
#print axioms repair_picks
#print axioms paid_replay
#print axioms paid_visit
end Alias29.U2752.SignerLog.Reader.Replay
end
