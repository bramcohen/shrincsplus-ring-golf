import SignLogA5Cover2752
import SignLogIndexedBootReturned2752

/-! The residual three model facts at the first HT3 return.
See SignLogA5FirstReturn2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Alias29.U2752.Top (root scanFull)
open SignerLog (image sub)
open SignerLog.HT3Clear (returnedPC dualTrace)
open SignerLog.Scan.TargetStages (common visit root_common)
open Signer.Scan (chosenPair)
open Uniform2752.Asked (calls calls_subset_footprint)
open Uniform2752.KeyTreeSep (footprint_of_qall)
open Uniform2752.GiveUp.Phys.LogCapTail (CapActualCover)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

def topCall (sk : SecretKey) (m : Message) :=
  selfRunUntil image returnedPC CYCLE_LIMIT (Signer.Entry.treeState (tailEntry sk m))

def TopAgreement (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node) : Prop :=
  let t := (evalWithAnswerFn h (topCall sk m)).1
  t.getReg .x10 ≠ 0 ∧ chosenPair t = p ∧ ∀ q ∈ calls h (topCall sk m), common q

variable {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node}

theorem TopAgreement.ofCalls (hit : (evalWithAnswerFn h (topCall sk m)).1.getReg .x10 ≠ 0)
    (pair : chosenPair (evalWithAnswerFn h (topCall sk m)).1 = p)
    (trace : calls h (topCall sk m) = calls h (root scanFull sk)) :
    TopAgreement sk m h p := by
  refine ⟨hit,pair,?_⟩
  rw [trace]
  intro q hq
  exact SignerLog.Scan.TargetStages.root_calls_common h sk q hq

theorem TopAgreement.returnedAtTop (agree : TopAgreement sk m h p) :
    Returned sk m h p (evalWithAnswerFn h (topCall sk m)).1 := by
  obtain ⟨r,t,n,first,walk,cap,path,_⟩ := pricedReturn sk m h
  obtain ⟨boot,top,qs,tr,stopTrace⟩ := dualTrace path
  have room : n ≤ CYCLE_LIMIT := cap.trans (by decide +kernel)
  have pc : returnedPC t := walk.2.1
  have state : (evalWithAnswerFn h (topCall sk m)).1 = t :=
    congrArg Prod.fst (top.finish (.inl pc) room)
  have list : calls h (topCall sk m) = qs := stopTrace.finish (.refl _) pc room
  obtain ⟨hit,pair,safe⟩ := agree
  rw [state] at hit pair
  rw [list] at safe
  obtain ⟨chosen,log,words,span,_⟩ := jointHit sk m h r t n first walk cap boot hit
  rw [pair] at chosen
  rw [state]
  exact ⟨walk.2.1,hit,chosen,pair,log,words,span,n,qs,by omega,boot,tr,safe⟩

theorem TopAgreement.returned (agree : TopAgreement sk m h p) :
    ∃ t, Returned sk m h p t :=
  ⟨_, agree.returnedAtTop⟩

theorem actualCoverOfAgreement (agree : ∀ h p,
    evalWithAnswerFn h (root scanFull sk) = some p → TopAgreement sk m h p) :
    CapActualCover sub visit sk m :=
  actualCoverOfReturned fun h p pair => (agree h p pair).returned

#print axioms TopAgreement.ofCalls
#print axioms TopAgreement.returnedAtTop
#print axioms TopAgreement.returned
#print axioms actualCoverOfAgreement
end
end Alias29.U2752.LogCap.BootProof
