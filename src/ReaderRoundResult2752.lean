import ReaderRoundLoop2752
import SignLogLowerReturnModel2752

/-! Physical observations at the caller, including every selected path.
See ReaderRounds2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer resultPC)
open Signer.Scan.Attached.Route.LowerCall (parent slots Safe)
open Signer.Scan.Stores.UpperOffer (query regs)
open Signer.Scan.Stores.UpperOffer.Callback (Veto)
open SignerLog.Scan.Offers (RootAction rootAction sameCallback)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {I : Inputs} {h g : Hash} {H G K : Heap}
    {s t u v a b c z : MachineState} {j k n m : ℕ}
    {qs rs xs ys : List Query}

open Signer.Scan.Attached.Route (Picked)
open SignerLog.Scan.TargetStages.Retry (SameCells)
open SignerLog.Scan.TargetStages.Retry.A5 (Builder Shared SeekEntry)
open SignerLog.Scan.TargetStages (stop)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)

def SameReturn (l : Layer) (t v : MachineState) : Prop :=
  t.getReg .x10 = v.getReg .x10 ∧
    (t.getReg .x10 = 1 → ∀ p : Place,
      ∃ pairs, Picked p l pairs t ∧ Picked p l pairs v ∧ SameCells l p t v pairs)

theorem finishSame {tag : Option Heap} (left : FinishAt l I tag t)
    (right : FinishAt l I tag v) : SameReturn l t v := by
  cases tag with
  | none =>
    obtain ⟨_,lt,_⟩ := left
    obtain ⟨_,rt,_⟩ := right
    exact ⟨lt.trans rt.symm,fun hit => absurd (lt.symm.trans hit) (by decide)⟩
  | some G =>
    have one : Won l I G t := left
    have two : Won l I G v := right
    exact ⟨one.one.trans two.one.symm,fun _ => one.shared two⟩

theorem CompletedRounds.sync {tag tag' : Option Heap}
    (left : CompletedRounds l I h H s tag qs t)
    (right : CompletedRounds l I g H a tag' rs b)
    (sd : Side l s a) (common : SharedAnswers h g qs rs) :
    qs = rs ∧ SameReturn l t b := by
  obtain ⟨trace,rfl⟩ := left.rounds.sync right.rounds sd common
  exact ⟨trace,finishSame left.physical.result right.physical.result⟩

/-- The trace begins after the leaf builder. Installation itself is silent. -/
def BuiltCall (l : Layer) (I : Inputs) (h : Hash) (s t : MachineState)
    (qs : List Query) (v : MachineState) : Prop :=
  ∃ u j tag, Prefix SignerLog.image h (stop l) t u j ∧
    TracePrefix h (stop l) t u j [] ∧ SeekEntry l I s t u ∧
    CompletedRounds l I h H₀ u tag qs v

theorem builtCall (p : Place) (build : Builder h l s t xs) (src : Shared l I t)
    (counts : LogCap.HasCounts s) (pad : s.getMem 0x18f8 = 0) :
    ∃ qs v, BuiltCall l I h s t qs v := by
  obtain ⟨u,j,path,tr,_,ready⟩ := build.setupSeek src counts
  obtain ⟨tag,qs,v,done⟩ := realizeRounds h p ready.seek (ready.caller src pad).1
    (shape_zero l) rfl (links_zero l)
  exact ⟨qs,v,u,j,tag,path,tr,ready,done⟩

theorem BuiltCall.physical (run : BuiltCall l I h s t qs v) :
    ∃ n, Prefix SignerLog.image h (stop l) t v n ∧
      TracePrefix h (stop l) t v n qs ∧ v.pc = resultPC l ∧
      (v.getReg .x10 = 0 ∨ v.getReg .x10 = 1) := by
  obtain ⟨u,j,tag,pre,empty,_,done⟩ := run
  obtain ⟨i,path,tr,_⟩ := done.physical.path
  refine ⟨j+i,pre.trans path,empty.trans tr,?_⟩
  have result := done.physical.result
  cases tag with
  | none =>
    obtain ⟨pc,zero,_⟩ := result
    exact ⟨pc,.inl zero⟩
  | some G =>
    have ok : Won l I G v := result
    exact ⟨ok.pc,.inr ok.one⟩

#print axioms finishSame
#print axioms CompletedRounds.sync
#print axioms builtCall
#print axioms BuiltCall.physical
end Alias29.U2752.LogHeap.Logical.Traverse
