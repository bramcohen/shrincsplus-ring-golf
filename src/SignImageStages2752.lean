import SignStageImage2752
import SignStageRecord2752

/-! Run the submitted signer by lower tree address, carrying the recorded
oracle answers to reconstruct the selected marks. See SignAddressStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.ImageStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752.SignRows (AddressStages Stages TreeResult)
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
open Attached (Layer afterReveal missPC)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-- The state following the two bitmap tests, before saving their addresses. -/
def pay (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) : MachineState :=
  let s := v.writeWords 4104 [BitVec.ofNat 64 sa.val, BitVec.ofNat 64 (sa.val / 2^64)]
  let s := s.writeWords 4160 [a.extractLsb' 0 64, a.extractLsb' 64 64,
    a.extractLsb' 128 64, a.extractLsb' 192 64]
  let s := (s.setReg .x2 0x18d0).setReg .x10 1
  let s := s.setReg .x11 (rv64_remu (DigestGate.combine (DigestGate.v a) (DigestGate.z a)) 75723)
  let s := s.setReg .x12 (BitVec.ofNat 64 p.2.2.2.val)
  let s := s.setReg .x13 (BitVec.ofNat 64 p.2.2.1.val)
  let s := s.setReg .x16 (BitVec.ofNat 64 p.2.1.val)
  let s := (s.setReg .x18 (Bitmap.addr3 p)).setReg .x19 (Bitmap.addr2 p)
  let s := (s.setReg .x20 (Bitmap.mask p)).setReg .x25 (v.getReg .x25 + 1)
  s.setPC 0x13c0

def decode (s : MachineState) : MachineState :=
  Stores.profile.res.toState
    (Images.Fields.suffix0 0x16dc (Stores.pay.res.toState (Stores.save.res.toState s)))

theorem decode_run (s : MachineState) (pc : s.pc = 0x13c0) (base : s.getReg .x2 = 0x18d0) :
    Steps image s 310 424 (decode s) ∧ (decode s).pc = 0x1b48 := by
  obtain ⟨t,run,_,dest,_⟩ := Stores.to_attached pc base
  rw [show decode s = t from (Stores.attached_eq pc base run).symm]
  exact ⟨run,dest⟩

theorem paid_decode (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) :
    let s := pay v sa a p
    Steps image s 310 424 (decode s) ∧ (decode s).pc = 0x1b48 :=
  decode_run _ rfl rfl

def cut (l : Layer) (s : MachineState) : Prop :=
  s.pc = afterReveal l ∨ s.pc = missPC l ∨ s.pc = 0x136c

def segment (l : Layer) (s : MachineState) :=
  selfRunUntil image (cut l) CYCLE_LIMIT s

/-- Earlier layers are evaluated on saved answers, with no live query. -/
def prior (v : MachineState) (g : Hash) (sa : Salt) (a : BitVec 256)
    (p : Place) (ls : List Layer) : Option MachineState :=
  ls.foldl (fun state l => state.bind fun s =>
    let t := (evalWithAnswerFn g (segment l s)).1
    if t.pc = afterReveal l then some t else none) (some (decode (pay v sa a p)))

def upper (v : MachineState) (g : Hash) (p : Place) (ls : List Layer) (l : Layer) :
    OracleComp HashSpec (MachineState × ExecCost) :=
  match prior v g 0 0 p ls with
  | none => pure (initialMachine, ExecCost.zero)
  | some s => segment l s

def tree {L : Type} (v : MachineState) (g : Hash) (p : Place) (ls : List Layer) (l : Layer) :
    OracleComp HashSpec (TreeResult L Hash) :=
  Uniform2752.SignRows.Record.run (upper v g p ls l) g >>= fun r =>
    pure (decide (r.1.1.pc = afterReveal l), fun _ => (r.1.2.blocks, r.2))

def issued (s : MachineState) : Bool :=
  match fetch image s with
  | some (.base .ECALL) => decide (s.getReg .x5 = 1 ∧ s.getReg .x10 = 0)
  | _ => false

def owner (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) (g : Hash) :
    OracleComp HashSpec (ℕ × Option MachineState) :=
  match prior v g sa a p [.ht2,.ht1,.ht0] with
  | none => pure (0,none)
  | some s =>
    selfRunUntil image (fun t => t.pc = 0x1450 ∨ t.pc = 0x136c) CYCLE_LIMIT s >>= fun r =>
      pure (r.2.blocks, if issued r.1 then some r.1 else none)

def program (v : MachineState) : AddressStages Hash MachineState where
  ht2 d := tree v (fun _ => 0) (0,0,0,d) [] .ht2
  ht1 cd g := tree v g (0,0,cd) [.ht2] .ht1
  ht0 bcd g := tree v g (0,bcd) [.ht2,.ht1] .ht0
  owner := owner v

def S (v : MachineState) (sa : Salt) (a : BitVec 256) : Stages Hash MachineState :=
  (program v).S sa a

def visit (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) :
    OracleComp HashSpec (Stage ⊕ MachineState) :=
  (S v sa a).compose p

theorem sign_image : images2752.image .sign = image := rfl

end
end Alias29.U2752.Signer.Scan.ImageStages
