import SignLogHeapTwoHash2752
import SignLogLowerReturnLoop2752

/-! Two independent hashes at a root callback. See ReaderRounds2752.md. -/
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

open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

def SharedAnswers (h g : Hash) (xs ys : List Query) : Prop :=
  ∀ q ∈ xs, q ∈ ys → h q = g q

theorem SharedAnswers.first (common : SharedAnswers h g (xs ++ qs) (ys ++ rs)) :
    SharedAnswers h g xs ys :=
  fun q l r => common q (List.mem_append_left _ l) (List.mem_append_left _ r)

theorem SharedAnswers.last (common : SharedAnswers h g (xs ++ qs) (ys ++ rs)) :
    SharedAnswers h g qs rs :=
  fun q l r => common q (List.mem_append_right _ l) (List.mem_append_right _ r)

theorem StepFrame.sideAcross (left : StepFrame h s t xs j) (right : StepFrame g a b ys k)
    (sd : Side l s a) : Side l t b := by
  have digit : Safe (parent l).offset := by cases l <;> unfold Safe <;> decide
  have tree : Safe 4320 := by unfold Safe; decide
  have target : Safe 0x18f0 := by unfold Safe; decide
  refine ⟨(left.2.1 _ digit).trans (sd.digit.trans (right.2.1 _ digit).symm),?_,
    (left.2.1 _ target).trans (sd.target.trans (right.2.1 _ target).symm),
    left.2.2.1.trans (sd.pad.trans right.2.2.1.symm),?_⟩
  · rw [left.2.1 _ tree,right.2.1 _ tree]
    exact sd.parent
  · change extractWord32 (t.getMem 0xb2010) 0 = extractWord32 (b.getMem 0xb2010) 0
    rw [left.1.saved.2.2,right.1.saved.2.2]
    exact sd.count

theorem callbackAcross (left : RootHit l I G t) (right : RootHit l I G b)
    (act : RootAction h l t u v j) (other : RootAction g l b c z k)
    (sd : Side l t b)
    (common : SharedAnswers h g [query (parent l) t] [query (parent l) b]) :
    query (parent l) t = query (parent l) b ∧ turn G v = turn G z ∧
      (turn G v = .more → Side l v z) := by
  have eq := query_eq left right sd
  have qu := (query_congr (parent l) act.same).trans
    (eq.trans (query_congr (parent l) other.same).symm)
  have veto : Veto u ↔ Veto c := by
    have e : regs u = regs t := by unfold regs; simp only [act.same.1]
    have f : regs c = regs b := by unfold regs; simp only [other.same.1]
    unfold Veto
    rw [e,f]
    exact left.veto_iff.trans right.veto_iff.symm
  have answer : h (query (parent l) c) = g (query (parent l) c) := by
    rw [query_congr (parent l) other.same]
    exact common _ (List.mem_singleton.mpr eq.symm) (List.mem_cons_self ..)
  have result := other.result
  rw [← answer] at result
  have same := sameCallback (sd.congr act.same other.same) qu veto act.pc other.pc
    act.more act.result result
  refine ⟨eq,?_⟩
  rcases same with ⟨_,zero,_,_,zero',_⟩ | ⟨ag,bg,side,_⟩ | ⟨_,_,back,back',_⟩
  · simp [turn,zero,zero']
  · exact ⟨by rw [turn,turn,ag.next.src,bg.next.src],fun _ => side⟩
  · simp [turn,back.2,back'.2]

#print axioms SharedAnswers.first
#print axioms SharedAnswers.last
#print axioms StepFrame.sideAcross
#print axioms callbackAcross
end Alias29.U2752.LogHeap.Logical.Traverse
