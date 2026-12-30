import SignLogCapLowerFirstStep2752
import SignLogCapLowerProtect2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open LowerFrames (cut count addr)
open OwnerMatched.Meter (Effect)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

variable {l : Layer} {s t u v : MachineState}

theorem Advanced.transfer (a : Advanced l u v) :
    Transfer u v ∧ v.getMem 0x18f8 = u.getMem 0x18f8 := by
  refine ⟨⟨a.regs _ (by decide),a.keep _ (by cases l <;> decide),
    a.keep _ (by cases l <;> decide),?_⟩,a.keep _ (by cases l <;> decide)⟩
  intro x hx
  apply a.keep
  intro eq
  rw [eq] at hx
  exact absurd hx (by unfold Safe; cases l <;> decide)

theorem first_run (h : Hash) (first : First l s t) :
    ∃ u v, FixedSegment SignerLog.image h (fun x => x = v) t (Tip.blocks l) 127 ∧
      Effect l t u ∧ LeftReturn l u ∧ Advanced l u v ∧
      Transfer t v ∧ v.getMem 0x18f8 = t.getMem 0x18f8 := by
  have hi : cut l < count l := by cases l <;> decide
  obtain ⟨tab,_⟩ := initial_table first.frame
    (first.read (cut l) (by cases l <;> decide) hi)
    (first.read (cut l/2) (by cases l <;> decide) (by omega))
  obtain ⟨u,z,path,red,scan,_,flag⟩ := first_leaf h first
  have e := OwnerMatched.Meter.effect tab first.batch red.frame scan
  have a := left_return first e flag
  have st : TopHash.start t = lists l (cut l) := by
    rw [← e.startEq,TopHash.start,a.node]
    exact a.draw
  have endAt : TopHash.slot t = record l (cut l) 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [record_num hi (Nat.zero_le _),← st]
    exact tab.count.symm
  obtain ⟨front,pad⟩ := protected_save e hi first.frame st endAt
    (cap_pos (by cases l <;> decide) hi)
  obtain ⟨v,last,w⟩ := a.advance
  obtain ⟨tail,kept⟩ := w.transfer
  refine ⟨u,v,path.bind (b' := 0) (o' := 24) ?_,e,a,w,⟨tail.base.trans front.base,
    tail.saved.trans front.saved,tail.count.trans front.count,
    front.frame.trans tail.frame⟩,kept.trans pad⟩
  intro x eq
  subst x
  exact .steps last (FixedSegment.next (s := v) (post := fun x => x = v) rfl)

#print axioms Advanced.transfer
#print axioms first_run
end Alias29.U2752.LogHeap.Meter
