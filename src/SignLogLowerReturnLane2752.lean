import SignLogLowerReturnRoot2752
import SignLogHeapFrameRun2752

/-! Read W18's step frames at the common stopping index. A round
shares its logical output and query list across all starting states. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent Preserved Safe Transfer Environment slots)
open Signer.Scan.Stores.UpperOffer (count)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open SignerLog.Scan.TargetStages.Retry.A5 (BankFrame)
open SignerLog.Scan.Offers (pad reserve)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {I : Inputs} {h : Hash} {H G : Heap} {L M : Ledger}
  {s t u v : MachineState} {n k d e : ℕ} {qs : List Query} {Inv : Heap → Ledger → Prop}

theorem StepFrame.caller (fr : StepFrame h s t qs d) (a : AtSeek l I H s)
    (b : Outcome l I G t) : Transfer s t ∧ BankFrame s t := by
  have real : Realizes l I G t := b.elim (fun miss => miss.1) (fun hit => hit.real)
  obtain ⟨link,_,num⟩ := fr.1.saved
  exact ⟨⟨real.regs.state.trans a.real.regs.state.symm,link,num,fr.2.1⟩,fr.2.2.2.1⟩

theorem StepFrame.side (fr : StepFrame h s t qs d) (other : StepFrame h u v qs e)
    (sd : Side l s u) : Side l t v := by
  have digit : Safe (parent l).offset := by cases l <;> unfold Safe <;> decide
  have tree : Safe 4320 := by unfold Safe; decide
  have target : Safe 0x18f0 := by unfold Safe; decide
  refine ⟨(fr.2.1 _ digit).trans (sd.digit.trans (other.2.1 _ digit).symm),?_,
    (fr.2.1 _ target).trans (sd.target.trans (other.2.1 _ target).symm),
    fr.2.2.1.trans (sd.pad.trans other.2.2.1.symm),?_⟩
  · rw [fr.2.1 _ tree,other.2.1 _ tree]
    exact sd.parent
  · change extractWord32 (t.getMem 0xb2010) 0 = extractWord32 (v.getMem 0xb2010) 0
    rw [fr.1.saved.2.2,other.1.saved.2.2]
    exact sd.count

structure Caller (l : Layer) (I : Inputs) (s : MachineState) : Prop where
  env : Environment l s
  saved : s.getMem 0xb2008 = I.tree
  pos : 0 < slots s
  small : pad s < 14

structure SearchSpan (l : Layer) (I : Inputs) (h : Hash) (G : Heap) (qs : List Query)
    (L M : Ledger) (s t : MachineState) (k : ℕ) : Prop where
  result : Outcome l I G t
  path : Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k
  trace : TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs
  frame : StepFrame h s t qs (M.steps - L.steps)
  steps : k + L.steps ≤ M.steps
  transfer : Transfer s t
  banks : BankFrame s t
  caller : Caller l I t
  reserve_eq : reserve t = reserve s

theorem SeekStop.realize (stop : SeekStop l I h Inv ⟨H,.seek,L⟩ n)
    (books : Books l Inv)
    (inv : Inv H L) (sh : Shape l H none) (at0 : AtSeek l I H s) (cs : Caller l I s) :
    let c : Config := ⟨H,.seek,L⟩
    let z := (succ l I h)^[n] c
    ∃ t k, SearchSpan l I h z.H (trail l I h c n) L z.L s t k := by
  intro c z
  have rules : FrameRules l I h (RootHit l I) Inv := step_frame books (fun _ _ x => x)
  obtain ⟨v,j,r,path,tr,fr,cap⟩ := frame_prefix (s := s) rules n c
    ⟨⟨at0,inv,sh⟩,fun e => by cases e⟩ stop.early
  have out : Outcome l I z.H v := (stopped_out stop.done r).1
  obtain ⟨transfer,banks⟩ := fr.caller at0 out
  have eq : pad v = pad s := by unfold pad; rw [fr.2.2.1]
  have cv : Caller l I v := ⟨transfer.env cs.env,fr.1.saved.2.1.trans cs.saved,
    by rw [transfer.slots_eq]; exact cs.pos,eq.trans_lt cs.small⟩
  exact ⟨v,j,out,path,tr,fr,cap,transfer,banks,cv,by unfold reserve; rw [eq]⟩

#print axioms StepFrame.caller
#print axioms StepFrame.side
#print axioms SeekStop.realize
end Alias29.U2752.LogHeap.Logical.Traverse
