import Uniform2754HighSourceOrderedEventOrdMultiHelper

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (S : Res) (z : ℚ)

/-- A selected resolution kills the probe. A companion at exit contributes z. -/
def allowBit (i : Fin 4) (b : Bool) : ℚ := if S i && b then 0 else 1

def through (d : ℕ) (m : Res) : ℚ :=
  ∏ i ∈ univ.filter (fun i : Fin 4 => i.val < d), allowBit S i (m i)

def probe (o : Outcome) : ℚ := through S 4 o.1 * z^o.2.toNat

theorem through_zero (m : Res) : through S 0 m = 1 := by simp [through]

theorem through_step (d : Fin 4) (m : Res) (b : Bool) :
    through S (d.val+1) (Function.update m d b) =
      through S d.val m * allowBit S d b := by
  let A := univ.filter (fun i : Fin 4 => i.val < d.val)
  have he : univ.filter (fun i : Fin 4 => i.val < d.val+1) = insert d A := by
    ext i
    simp only [A,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
    omega
  have hn : d ∉ A := by simp [A]
  unfold through
  rw [he,prod_insert hn,Function.update_self,mul_comm]
  apply congrArg (· * allowBit S d b)
  apply prod_congr rfl
  intro i hi
  have h : i ≠ d := by rintro rfl; exact hn hi
  rw [Function.update_of_ne h]

theorem allow_false (d : Fin 4) : allowBit S d false = 1 := by simp [allowBit]

#print axioms through_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
