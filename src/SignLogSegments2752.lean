import SignLogToHT22752
import SignSavedPath
import SignMenuRoute2752
import SignAddressStages2752
import SignStageRecord2752

/-! Machine segments on the failure-log image. See docs/reduction/SignLogTarget2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Uniform2752.SignRows (AddressStages Stages TreeResult Within)
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
open Attached (Layer afterReveal)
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
  obtain ⟨t,run,_,dest,_⟩ := Stores.to_attached' pc base
  rw [show decode s = t from (Stores.attached_eq' pc base run).symm]
  exact ⟨run,dest⟩

theorem paid_decode (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) :
    let s := pay v sa a p
    Steps image s 310 424 (decode s) ∧ (decode s).pc = 0x1b48 :=
  decode_run _ rfl rfl

def issued (s : MachineState) : Bool :=
  match fetch image s with
  | some (.base .ECALL) => decide (s.getReg .x5 = 1 ∧ s.getReg .x10 = 0)
  | _ => false

def missPC : Layer → Word
  | .ht2 => 0x142c
  | .ht1 => 0x143c
  | .ht0 => 0x8cd8

theorem sign_image : sub.image .sign = image := rfl

def startup (sk : SecretKey) (m : Message) : OracleComp HashSpec MachineState :=
  selfRunUntil image (fun s => s.pc = 0x1238) CYCLE_LIMIT (initialState sub .sign (sk,m))
    >>= fun z => pure z.1

def install (s : MachineState) (target cursor : ℕ) (pc : Word) : MachineState :=
  let t := s.writeWords 0x18f0 [BitVec.ofNat 64 target, 0]
  (t.writeWords 0x1908 [HT3.dst cursor]).setPC pc

def start (v : MachineState) (p : Place) (target : ℕ) (l : Layer) : MachineState :=
  let s := decode (pay v 0 (BitVec.ofNat 256 p.1.val) p)
  match l with
  | .ht2 => s
  | .ht1 => install s target (Attached.Route.cursor p .ht1) (afterReveal .ht2)
  | .ht0 => install s target (Attached.Route.cursor p .ht0) (afterReveal .ht1)

def successPC (l : Layer) : Word := Lower.exitPC (Attached.lower l)

def stop (l : Layer) (s : MachineState) : Prop :=
  s.pc = successPC l ∨ s.pc = missPC l ∨ s.pc = 0x136c

def run (v : MachineState) (l : Layer) (target : ℕ) (p : Place) :=
  selfRunUntil image (stop l) CYCLE_LIMIT (start v p target l)

def readTarget (s : MachineState) : ℕ := (s.getMem 0x18f0).toNat

theorem path_target {l : Lower.Layer} {r k : ℕ} {pairs : Lower.Pairs} {s t : MachineState}
    (out : Lower.Output l r k pairs s t) :
    readTarget t = Lower.label l r pairs s % Lower.divisor l := by
  unfold readTarget
  rw [out.target]
  have small : Lower.label l r pairs s % Lower.divisor l < 2^64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by cases l <;> decide)) (by cases l <;> decide)
  rw [HT3.word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

def fromLeaf {L : Type} (f : L → OracleComp HashSpec (MachineState × ExecCost))
    (base : L) (l : Layer) : OracleComp HashSpec (TreeResult L ℕ) :=
  Uniform2752.SignRows.Record.run (f base) (fun _ => 0) >>= fun r =>
    pure (decide (r.1.1.pc = successPC l), fun i =>
      (r.1.2.blocks, readTarget (evalWithAnswerFn r.2 (f i)).1))

theorem leaf_eval {L : Type} (f : L → OracleComp HashSpec (MachineState × ExecCost))
    (base i : L) (l : Layer) (h : Hash)
    (covered : Within {q | q ∈ queryTrace h (f base)} h (f i)) :
    evalWithAnswerFn h (AddressStages.selectLeaf (fromLeaf f base l) i) =
      ((evalWithAnswerFn h (f base)).2.blocks,
       decide ((evalWithAnswerFn h (f base)).1.pc = successPC l),
       readTarget (evalWithAnswerFn h (f i)).1) := by
  simp only [AddressStages.select_eval, fromLeaf, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Uniform2752.SignRows.Record.value,
    Uniform2752.SignRows.Record.replay h (f base) (fun _ => 0) (f i) covered]

def ownerStart (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place)
    (target : ℕ) : MachineState :=
  install (decode (pay v sa a p)) target
    (Attached.Route.cursor p .ht0 + Attached.Route.depth p .ht0) (afterReveal .ht0)

def owner (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) (target : ℕ) :
    OracleComp HashSpec (ℕ × Option Unit) :=
  selfRunUntil image (fun s => s.pc = 0x8ce8 ∨ s.pc = 0x136c) CYCLE_LIMIT
    (ownerStart v sa a p target) >>= fun r =>
    pure (r.2.blocks, if issued r.1 then some () else none)

def program (v : MachineState) : AddressStages ℕ Unit where
  ht2 d := fromLeaf (fun c => run v .ht2 0 (0,0,c,d)) 0 .ht2
  ht1 cd t := fromLeaf (fun b => run v .ht1 t (0,b,cd)) 0 .ht1
  ht0 bcd t := fromLeaf (fun a => run v .ht0 t (a,bcd)) 0 .ht0
  owner := owner v

end
end Alias29.U2752.SignerLog.Scan.TargetStages
