import SignLogA5FirstReturn2752

/-! An unpriced post-seek comparison suffices. See SignLogA5SeekCalls2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open SignerLog (image sub)
open SignerLog.HT3Clear (returnedPC dualTrace CommonPrefix)
open SignerLog.Scan.TargetStages (visit)
open Signer.Scan (chosenPair)
open Uniform2752.Asked (calls)
open Uniform2752.GiveUp.Phys.LogCapTail (CapActualCover)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def WalkAgreement (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node) : Prop :=
  ∀ r, FirstSeek sk m h r → ∃ t n, CommonPrefix h r t n ∧ returnedPC t ∧
    t.getReg .x10 ≠ 0 ∧ chosenPair t = p

variable {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node}

theorem WalkAgreement.top (agree : WalkAgreement sk m h p) : TopAgreement sk m h p := by
  obtain ⟨r,i,first,_,entry⟩ := tracedSeek sk m h
  obtain ⟨t,n,walk,pc,hit,pair⟩ := agree r first
  obtain ⟨path,qs,trace,safe⟩ := entry.trans walk
  obtain ⟨_,v,k,_,back,cap,priced,_⟩ := pricedReturn sk m h
  have ref := (dualTrace priced).2.1
  have a := path.finish (.inl pc) (show i+n ≤ i+n+k by omega)
  have b := ref.finish (.inl back.2.1) (show k ≤ i+n+k by omega)
  have len : i+n = k := congrArg Prod.snd (a.symm.trans b)
  have room : i+n ≤ CYCLE_LIMIT := len.le.trans (cap.trans (by decide +kernel))
  have state : (evalWithAnswerFn h (topCall sk m)).1 = t :=
    congrArg Prod.fst (path.finish (.inl pc) room)
  have list : calls h (topCall sk m) = qs := trace.finish (.refl _) pc room
  refine ⟨?_,?_,?_⟩
  · rw [state]; exact hit
  · rw [state]; exact pair
  · rw [list]; exact safe

theorem actualCoverOfWalk (agree : ∀ h p,
    evalWithAnswerFn h (root scanFull sk) = some p → WalkAgreement sk m h p) :
    CapActualCover sub visit sk m :=
  actualCoverOfAgreement fun h p pair => (agree h p pair).top

#print axioms WalkAgreement.top
#print axioms actualCoverOfWalk
end Alias29.U2752.LogCap.BootProof
