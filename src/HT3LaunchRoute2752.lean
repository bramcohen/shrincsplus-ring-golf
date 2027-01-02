import HT3LaunchRetry2752
import HT3LaunchMatched2752

/-! Both continuations of the frame 64 comparison, priced from
the state after the comparison. The earlier child traces remain available. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s o t u v x z y : MachineState}
  {seed : BitVec 128} {ra sp : Word} {i j n k : Nat}

structure Route (m : Mode) (h : Hash) (s v x z y : MachineState) (i j n : Nat) : Prop where
  history : ∃ o t u k, FourthSeek m h s o k ∧ SecondInsertion m h s o t u ∧
    Decision64 m h s t u v x z
  prior : Runs m h v z 664 1693 7
  run : Runs m h z y i j n
  marks : ∀ q, Retained.Bank q → y.getMem q = z.getMem q
  outcome :
    (label x 0x3c5790 ≠ label x 0x3c3030 ∧ i = 66 ∧ j = 66 ∧ n = 0 ∧ Retry m s z y) ∨
    (label x 0x3c5790 = label x 0x3c3030 ∧ i = 140 ∧ j = 287 ∧ n = 1 ∧ NextGroup m h s x z y)

theorem Route.cost (a : Route m h s v x z y i j n) :
    i = 66 + 74*n ∧ j = i + 147*n ∧ n ≤ 1 := by
  rcases a.outcome with ⟨_,rfl,rfl,rfl,_⟩ | ⟨_,rfl,rfl,rfl,_⟩ <;> decide

/-- The two cases are distinguished by the replies used to create
the records at 128 and 129. Neither case is assumed by the caller. -/
theorem Route.replies (a : Route m h s v x z y i j n) :
    ∃ t u w p b c, Insert128 m h s t u w p ∧
      LazyJoin m h b c x (addr 129) (addr 64) 0x3c5790 0x48fba0 0x48ff48 16 ∧
      (n = 1 ↔ replyLabel (parentAnswer h w) = replyLabel (parentAnswer h c)) := by
  obtain ⟨_,t,u,_,_,_,d⟩ := a.history
  obtain ⟨w,p,b,c,left,right,_,_,out⟩ := d.outcome
  refine ⟨t,u,w,p,b,c,left,right,?_⟩
  rcases a.outcome with ⟨ne,_,_,rfl,_⟩ | ⟨eq,_,_,rfl,_⟩
  · obtain ⟨_,_,step,_⟩ := d.compared.outcome.resolve_left (fun same => ne same.1)
    rcases out with ⟨_,_,_,_,one,_⟩ | ⟨diff,_⟩
    · exact absurd (one.symm.trans step) (by decide)
    · exact iff_of_false (by decide) diff
  · obtain ⟨_,_,step⟩ := d.compared.outcome.resolve_right (fun miss => miss.1 eq)
    rcases out with ⟨same,_⟩ | ⟨_,_,two,_⟩
    · exact iff_of_true rfl same
    · exact absurd (step.symm.trans two) (by decide)

theorem route (r : Loaded m h seed ra sp s) (a : FourthSeek m h s o k)
    (b : SecondInsertion m h s o t u) (fifth : FifthSeek m h s t u v) :
    ∃ x z y i j n, Route m h s v x z y i j n := by
  obtain ⟨x,z,steps,d⟩ := decide64 fifth r
  by_cases same : label x 0x3c5790 = label x 0x3c3030
  · obtain ⟨y,path,next⟩ := d.next r same
    exact ⟨x,z,y,140,287,1,⟨o,t,u,k,a,b,d⟩,steps,path,next.marks,.inr ⟨same,rfl,rfl,rfl,next⟩⟩
  obtain ⟨y,path,next⟩ := d.retry r a b same
  exact ⟨x,z,y,66,66,0,⟨o,t,u,k,a,b,d⟩,steps,LeafAll.steps path,
    fun q bank => next.keep q (by rintro rfl; exact absurd bank.1 (by decide)),
    .inl ⟨same,rfl,rfl,rfl,next⟩⟩

#print axioms Route.cost
#print axioms Route.replies
#print axioms route
end Alias29.U2752.HT3.Launch.Group
