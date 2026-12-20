import Uniform2754HighSourceOrderedEventOrdProbeProduct
import Uniform2754HighSourceOrderedEventOrdProbeLinear
import Uniform2754HighSourceOrderedEventOrdProbeCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)

theorem ref_terms (i : Helper) (F : Bool → ℚ) :
    refValue k a p i (fun o => through S 4 o.1 * F o.2) =
      term k a p S i false * F false + term k a p S i true * F true := by
  have e : (fun o : Outcome => through S 4 o.1 * F o.2) =
      fun o => probe S 0 o * (F false - F true) + probe S 1 o * F true := by
    funext o
    rcases o with ⟨m,c⟩
    cases c <;> simp [probe]
    ring
  rw [e,ref_add,ref_scale,ref_scale,ref_probe,ref_probe]
  simp only [term,coeff,ite_true,Bool.false_eq_true,ite_false]
  ring

def payoff (F : ℕ → ℚ) (l : List Outcome) :=
  through S 4 (collected (fun _ => false) l) * F (companions l)

theorem payoff_cons (F : ℕ → ℚ) (o : Outcome) (l : List Outcome) :
    payoff S F (o :: l) =
      payoff S (fun n => F (o.2.toNat+n)) l * through S 4 o.1 := by
  have h := joint_cons S 1 o l
  simp only [jointProbe,probe,one_pow,mul_one] at h
  rw [payoff,h,payoff]
  simp only [companions,List.map_cons,List.sum_cons]
  ring

theorem fold_terms (i : Helper) (xs : List Helper) (F : ℕ → ℚ) :
    refFold k a p (i :: xs) (payoff S F) =
      term k a p S i false * refFold k a p xs (payoff S F) +
      term k a p S i true * refFold k a p xs (payoff S (fun n => F (1+n))) := by
  rw [refFold]
  have e : (fun o => refFold k a p xs (fun l => payoff S F (o :: l))) =
      fun o : Outcome => through S 4 o.1 *
        refFold k a p xs (payoff S (fun n => F (o.2.toNat+n))) := by
    funext o
    simp_rw [payoff_cons]
    rw [fold_scale,mul_comm]
  rw [e,ref_terms k a p S i (fun b => refFold k a p xs (payoff S (fun n => F (b.toNat+n))))]
  simp

#print axioms fold_terms
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
