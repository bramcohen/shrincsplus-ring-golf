import SignLogLowerReturnDone2752
import SignLogCapMomentPaidHTBodyTrace2752

/-! The physical report reached by the paired A5 lower run.
See docs/reduction/SharedPaidA5LowerTrace2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (message)
open Alias29.U2752.LogCap (HasCounts permitted_off_message)
open Alias29.U2752.LogCap.Price (TimedCalls)
open Alias29.U2752.Signer.Scan (retryExtra)
open Alias29.U2752.Signer.Scan.Attached (Layer revealSteps advanceCost)
open Alias29.U2752.Signer.Scan.Attached.Route (Report Following)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (Preserved)
open Alias29.U2752.SignerLog.Scan.TargetStages (run readTarget successPC)
open Issue (Prefix)
open Alias29.U2752.LogHeap.Logical (Inputs Source)
open Alias29.U2752.LogHeap.Logical.Traverse (heapAllowed)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

/-- The physical report, matched outcomes, and permissions share one raw trace. -/
theorem a5_report_timed {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u s) (f : Hash) :
    ∃ (t : MachineState) (qs : List Query), Report retryExtra x.p l s t ∧
      Preserved s t ∧ BankFrom x.old t ∧ AlignedAt f x l y s t qs ∧
      TimedCalls f image s t qs ∧ heapAllowed x.p l qs ∧
      (∀ q ∈ qs, q ∉ Set.range (message x.entry)) := by
  obtain ⟨t,_,qs,path,reads,_,report,frame,bank,allowed,aligned⟩ :=
    lowerReturns x d w l y u s launch entry f
  exact ⟨t,qs,report,frame,bank,aligned,TimedCalls.of_stopped path reads,allowed,
    fun q hq => permitted_off_message (allowed q hq) x.entry⟩

/-- Keep the actual offer decisions on the tape carried to the successful handoff. -/
theorem a5_matched_handoff_with_offer_inputs {x : Paid} {d w u s : MachineState}
    {l : Layer} {y : ℕ} {P : Inputs → Prop}
    (launch : Launch x d w) (entry : Entry x d w l y u s)
    (choose : ∀ t qs, Builder x.h l s t qs → ∃ I, Source l I t ∧ P I)
    (yes : (evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc = successPC l) :
    ∃ (t v z : MachineState) (qs : List Query), AlignedAt x.h x l y s t qs ∧ LowerOfferSplit x l s x.h t qs P ∧
      t.getReg .x10 = 1 ∧ heapAllowed x.p l qs ∧ TimedCalls x.h image s z qs ∧
      (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧
      Prefix image x.h (PathWindow.nextStop l) v z (revealSteps l + advanceCost l) ∧
      nextReady x d w l (readTarget (evalWithAnswerFn x.h (run x.v l y (chosenAt x.p l))).1) v ∧
      Following retryExtra x.old d x.p x.n x.k l z ∧ HasCounts z := by
  obtain ⟨r,_,rs,path,reads,allowance,report,frame,bank,allowed,aligned,split⟩ :=
    lowerReportWithOfferInputsOfRecords (recordBounds x.p l) launch entry x.h choose
  have product : ProductAt x l y s (fun t qs => AlignedAt x.h x l y s t qs ∧ LowerOfferSplit x l s x.h t qs P) :=
    productOfReturns_with entry path reads allowance report frame bank allowed aligned ⟨aligned,split⟩
  obtain ⟨_,_,_,_,handoff⟩ := lowerBodyFromReport_with_handoff entry product
  obtain ⟨t,v,z,qs,_,_,_,path,reads,allowed,⟨alignment,partition⟩,ordinary,suffix,ready,following,tab⟩ := handoff yes
  have body := TimedCalls.of_stopped path reads
  have full : TimedCalls x.h image s z qs := by
    simpa only [List.append_nil] using body.trans (TimedCalls.of_steps ordinary)
  have one : t.getReg .x10 = 1 := by
    rcases alignment with ⟨_,b,j,pre,_,pc,zero,room⟩ | ⟨one,_⟩
    · exact False.elim ((base_zero pre pc zero room) yes)
    · exact one
  exact ⟨t,v,z,qs,alignment,partition,one,allowed,full,fun q hq => permitted_off_message (allowed q hq) x.entry,
    suffix,ready,following,tab⟩

/-- Keep the actual offer decisions on the tape carried to the successful handoff. -/
theorem a5_matched_handoff_judged {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u s)
    (yes : (evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc = successPC l) :
    ∃ (t v z : MachineState) (qs : List Query), AlignedAt x.h x l y s t qs ∧ LowerOfferSplit x l s x.h t qs ∧
      t.getReg .x10 = 1 ∧ heapAllowed x.p l qs ∧ TimedCalls x.h image s z qs ∧
      (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧
      Prefix image x.h (PathWindow.nextStop l) v z (revealSteps l + advanceCost l) ∧
      nextReady x d w l (readTarget (evalWithAnswerFn x.h (run x.v l y (chosenAt x.p l))).1) v ∧
      Following retryExtra x.old d x.p x.n x.k l z ∧ HasCounts z :=
  a5_matched_handoff_with_offer_inputs launch entry (fun _ _ b => ⟨_,b.physicalSource,trivial⟩) yes

/-- The native handoff is reached on the exact approved physical tape. -/
theorem a5_matched_handoff_classified {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u s)
    (yes : (evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc = successPC l) :
    ∃ (t v z : MachineState) (qs : List Query), AlignedAt x.h x l y s t qs ∧ LowerPacketSplit x l s x.h qs ∧
      heapAllowed x.p l qs ∧ TimedCalls x.h image s z qs ∧
      (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧
      Prefix image x.h (PathWindow.nextStop l) v z (revealSteps l + advanceCost l) ∧
      nextReady x d w l (readTarget (evalWithAnswerFn x.h (run x.v l y (chosenAt x.p l))).1) v ∧
      Following retryExtra x.old d x.p x.n x.k l z ∧ HasCounts z := by
  obtain ⟨t,v,z,qs,alignment,partition,_,allowed,full,off,suffix,ready,following,tab⟩ :=
    a5_matched_handoff_judged launch entry yes
  exact ⟨t,v,z,qs,alignment,partition.classified,allowed,full,off,suffix,ready,following,tab⟩

/-- The native handoff is reached on the exact approved physical tape. -/
theorem a5_matched_handoff_aligned {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u s)
    (yes : (evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc = successPC l) :
    ∃ (t v z : MachineState) (qs : List Query), AlignedAt x.h x l y s t qs ∧
      heapAllowed x.p l qs ∧ TimedCalls x.h image s z qs ∧
      (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧
      Prefix image x.h (PathWindow.nextStop l) v z (revealSteps l + advanceCost l) ∧
      nextReady x d w l (readTarget (evalWithAnswerFn x.h (run x.v l y (chosenAt x.p l))).1) v ∧
      Following retryExtra x.old d x.p x.n x.k l z ∧ HasCounts z := by
  obtain ⟨t,v,z,qs,alignment,_,allowed,trace,off,suffix,ready,following,tab⟩ :=
    a5_matched_handoff_classified launch entry yes
  exact ⟨t,v,z,qs,alignment,allowed,trace,off,suffix,ready,following,tab⟩

theorem a5_matched_handoff_timed {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u s)
    (yes : (evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc = successPC l) :
    ∃ (v z : MachineState) (qs : List Query), TimedCalls x.h image s z qs ∧
      (∀ q ∈ qs, q ∉ Set.range (message x.entry)) ∧
      Prefix image x.h (PathWindow.nextStop l) v z (revealSteps l + advanceCost l) ∧
      nextReady x d w l (readTarget (evalWithAnswerFn x.h (run x.v l y (chosenAt x.p l))).1) v ∧
      Following retryExtra x.old d x.p x.n x.k l z ∧ HasCounts z := by
  obtain ⟨_,v,z,qs,_,_,trace,off,suffix,ready,following,tab⟩ :=
    a5_matched_handoff_aligned launch entry yes
  exact ⟨v,z,qs,trace,off,suffix,ready,following,tab⟩

#print axioms a5_report_timed
#print axioms a5_matched_handoff_with_offer_inputs
#print axioms a5_matched_handoff_judged
#print axioms a5_matched_handoff_classified
#print axioms a5_matched_handoff_aligned
#print axioms a5_matched_handoff_timed

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
