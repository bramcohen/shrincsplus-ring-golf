import Uniform2754HighSourceOrderedEventOrdMarkerPay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (S : Res)

def filterDays (p : Phase) : Res := fun i => if p = some i then false else S i

def basis (f : ℕ → ℚ) : Value := fun x n => through S 4 x * f n

theorem through_full (x : Res) :
    through S 4 x = ∏ i, allowBit S i (x i) := by
  rw [through,filter_true_of_mem (fun i _ => i.isLt)]

theorem through_move (d : Fin 4) (x : Res) :
    through S 4 (paid d x) = allowBit S d true * through S 4 x := by
  rw [through_full,through_full,←mul_prod_erase _ _ (mem_univ d),
    ←mul_prod_erase _ (fun i => allowBit S i (x i)) (mem_univ d),←mul_assoc]
  apply congrArg₂ (· * ·)
  · cases hd : S d <;> simp [paid,allowBit,hd]
  apply prod_congr rfl
  intro i hi
  simp [paid,(mem_erase.mp hi).1]

theorem multiplier_basis (p t : Phase) (x : Res) (fee : Fin 4 → ℚ) :
    multiplier t (safe p x) fee S =
      through (filterDays S p) 4 x * multiplier t (fun _ => false) fee S := by
  rw [through_full,multiplier,multiplier,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases he : p = some i <;> cases hs : S i <;> cases hx : x i <;>
    simp [bitCoeff,safe,allowBit,filterDays,he,hs,hx]

#print axioms through_move
#print axioms multiplier_basis
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
