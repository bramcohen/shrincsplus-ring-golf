import Uniform2754HighSourceOrderedEventOrdProbeMask
import Uniform2754HighSourceOrderedEventOrdMultiPayout

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (S : Res) (z : ℚ)

def jointProbe (l : List Outcome) : ℚ :=
  through S 4 (collected (fun _ => false) l) * z ^ companions l

theorem allow_or (i : Fin 4) (b c : Bool) :
    allowBit S i (b || c) = allowBit S i b * allowBit S i c := by
  cases b <;> cases c <;> cases e : S i <;> simp [allowBit,e]

theorem joint_nil : jointProbe S z [] = 1 := by
  simp [jointProbe,through,collected,companions,allow_false]

theorem joint_cons (o : Outcome) (l : List Outcome) :
    jointProbe S z (o :: l) = probe S z o * jointProbe S z l := by
  have he : through S 4 (collected (fun _ => false) (o :: l)) =
      through S 4 o.1 * through S 4 (collected (fun _ => false) l) := by
    unfold through
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [collected,List.any_cons,Bool.false_or,allow_or]
  rw [jointProbe,he,probe,jointProbe]
  simp only [companions,List.map_cons,List.sum_cons,pow_add]
  ring

#print axioms joint_cons
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
