import SignLogRecordedOpening2752
import SignLogRecordedResult2752
import ReaderWriterOutput2752
import SignLogSelectedWitness2752
import Uniform2752LoopTape

/-! See SignLogRecordedOpening2752.md, relating the payload. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue.Recorded
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest (machinePrograms)
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.LogCap (tailEntry answer saltAt)
open Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open Alias29.U2752.Signer.Scan.PathWire.Selected (Offer Tail witness)
open Alias29.U2752.Signer.Scan.PathWire (observed)
open Alias29.U2752.Verifier.Reference.Selected (Producer)
open Alias29.U2752.Verifier.Descriptors (profileIndex)
open Uniform2752.Digest (Place Accepted)
open Uniform2752.PhysSelect (excluded)
open Uniform2752.GiveUp.Phys (selectPhys)
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig Starts DigTab opening msg)
attribute [local irreducible] Alias29.Contest.SaltWire.index Alias29.Contest.SaltWire.hide msg

variable {sk : SecretKey} {m : Message} {h : Hash} {roots : Node × Node}
    {buf : Bytes 2752} {i : Nat} {y : MachineState}

theorem salt_eq_ticket (z : MachineState) (h : Hash) (i : Nat) :
    salt z h (2^25-(i+1)) = saltAt z h i := by
  exact congrArg (salt z h) (show 2^25-(i+1) = 2^25 - 1 - i by rw [Nat.sub_sub,Nat.add_comm 1])

theorem ticketQuery (sk : SecretKey) (m : Message) (h : Hash) (hi : i < 2^25) :
    msg (saltAt (tailEntry sk m) h i) m =
      Alias29.Contest.SaltWire.index (tailEntry sk m) h i := by
  have loaded : Uniform2752.Loop.Loaded (tailEntry sk m) m :=
    (Alias29.Images.StartupGuard.initial_inputs sub sk m rfl rfl layout_ok size_lt_limit).message
  have eq := Uniform2752.Loop.nonce_index loaded (by decide : 2^25 ≤ 2^64) h
    (2^25 - 1 - i) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide : 2^25 - 1 < 2^25))
  rw [show 2^25 - (2^25 - 1 - i + 1) = i by
    rw [Nat.add_comm _ 1, ← Nat.sub_sub, Nat.sub_sub_self (Nat.le_sub_one_of_lt hi)]] at eq
  exact eq

def AtOffer (sk : SecretKey) (m : Message) (h : Hash) (roots : Node × Node)
    (buf : Bytes 2752) (i : Nat) : Prop :=
  let z := tailEntry sk m
  ∃ (a : Accepted) (s y : MachineState) (row : Nat)
      (f : Offer s y (profileIndex a) row h (saltAt z h i))
      (path : Signer.Scan.OwnerCodec.Path (profileIndex a)),
    answer z h i = a.val ∧ Arrived z h y ∧ Producer (a := a) f (packetKey h roots) ∧
    Tail (profileIndex a) row (observed (profileIndex a) row s) y path ∧
    TypedSig y (profileIndex a) (f.ok.head.attach path) ∧
    buf = Wire.pack (f.ok.head.attach path)

theorem ofSelected (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf)
    (hi : i < 2^25) (arr : Arrived (tailEntry sk m) h y)
    (sel : SelectedAt (tailEntry sk m) h m (packetKey h roots) (2^25-(i+1)) y) :
    AtOffer sk m h roots buf i := by
  unfold SelectedAt at sel
  rw [salt_eq_ticket] at sel
  obtain ⟨a,s,row,f,reply,prod⟩ := sel
  have query := ticketQuery sk m h hi
  rw [ZMod.natCast_zmod_val,query] at reply
  obtain ⟨path,typed,_,_,tail⟩ := witness f
  have ty : TypedSig y (profileIndex a) (f.ok.head.attach path) := typed
  have packed := ty.output (pg := machinePrograms sub) (sk := sk) (m := m) (h := h)
    arr rfl (by rw [out] <;> rfl)
  exact ⟨a,s,y,row,f,path,reply,arr,prod,tail,ty,Option.some.inj (out.symm.trans packed)⟩

theorem receiptOfResult (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf) :
    let z := tailEntry sk m
    ∃ roots i j fs p L,
      let tag := Signer.TopTokens.mark roots
      evalWithAnswerFn h (Alias29.U2752.Top.root Alias29.U2752.Top.scanFull sk) = some roots ∧
      LogCap.Active i j ∧ Trace z h tag (visit sk m) i j fs ∧
      Ledger z h tag (visit sk m) i j fs L ∧ selectPhys tag fs (answer z h i) = some p ∧
      evalWithAnswerFn h (visit sk m (saltAt z h i) (answer z h i) p) = Sum.inr () ∧
      AtOffer sk m h roots buf i ∧ Signer.IssueWire.wire.salt buf = saltAt z h i ∧
      (evalWithAnswerFn h (sub.run .verify (m,packetKey h roots,buf))).output = some () ∧
      ∀ (K : Place → Bool) (D : Dig) (r : Starts) (H : DigTab), K p = true →
        ((∀ q, K q = true → ¬ excluded fs q) ∨ LocalSuccess sk m z h tag i K) →
        Agrees z h tag m i K D r H →
        opening D r H m = some (saltAt z h i,(answer z h i).toFin) := by
  obtain ⟨roots,tree,T,top,_,_,_,bytes,selected⟩ := selectedOfResult out
  obtain ⟨i,j,fs,p,s,y,tr,scan,_,sel,yes,atY,chosen,stop⟩ := selected
  obtain ⟨L,d⟩ := tr.ledger
  have bound : i < 2^25 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) scan.1.live.2
  have done := stop.2
  rw [bytes] at done
  refine ⟨roots,i,j,fs,p,L,top,scan.1.live,tr,d,sel,yes,
    ofSelected out bound atY chosen,done.salt_eq.trans (salt_eq_ticket _ _ i),done.2,?_⟩
  intro K D r H keep safe agree
  rcases safe with outside|good
  · exact d.lookup sel keep outside agree
  · exact tr.lookupLocal sel keep good agree
#print axioms AtOffer

#print axioms salt_eq_ticket
#print axioms ticketQuery
#print axioms ofSelected
#print axioms receiptOfResult
end Alias29.U2752.SignerLog.CapIssue.Recorded
end
