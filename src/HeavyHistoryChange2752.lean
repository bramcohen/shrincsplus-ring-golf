import HeavyHistoryScalar2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

variable (v : Data) (k : Fin 3) (j : ℕ) (l : Timeline) (z : Fin 11)

def atOne (u : Option (Fin 4)) (i : Fin 11) := if i = z then u else none

def rest := ∏ i ∈ univ.erase z, bill (exactData v) k j i (l i) none none

theorem atOne_total (f a : Option (Fin 4)) :
    total v k j l (atOne z f) (atOne z a) =
      bill (exactData v) k j z (l z) f a * rest v k j l z := by
  rw [total,← mul_prod_erase _ _ (mem_univ z)]
  simp only [atOne,if_pos rfl]
  apply congrArg (bill (exactData v) k j z (l z) f a * ·)
  refine prod_congr rfl fun i hi => ?_
  simp only [if_neg (mem_erase.mp hi).1]

def changeAt :=
  ∑ i : Fin 4, (free v j (time z i) * total v k j l (atOne z none) (atOne z (some i)) +
    force v j (time z i) * total v k j l (atOne z (some i)) (atOne z none))

theorem modified_eq :
    modified (exactData v) k j z (l z) * rest v k j l z = changeAt v k j l z := by
  rw [modified,sum_mul,changeAt]
  apply sum_congr rfl
  intro i _
  rw [atOne_total,atOne_total,add_mul,mul_assoc,mul_assoc]
  rfl

def plain := total v k j l (fun _ => none) (fun _ => none)

theorem plain_eq :
    bill (exactData v) k j z (l z) none none * rest v k j l z = plain v k j l :=
  mul_prod_erase univ (fun i => bill (exactData v) k j i (l i) none none) (mem_univ z)

#print axioms atOne_total
#print axioms modified_eq
#print axioms plain_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
