import Uniform2754HighSourceOrderedEventOrdGuardArrival

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
variable (k : Fin 3) (x : Ticket)

theorem arrival_sum : ∑ s, arrivalLaw k x s = 1 := by
  unfold arrivalLaw
  rw [←sum_div]
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset Residual))
    (t := (univ : Finset (Finset (Fin 3)))) (f := arrivalAtoms k x) (fun _ _ => mem_univ _)
  rw [←Nat.cast_sum,←h]
  norm_num [card_univ,Fintype.card_prod,Residual]

def singleMass (i : Fin 3) (s : Finset (Fin 3)) (w : ℚ) := if s = {i} then w else 0

def background (s : Finset (Fin 3)) : ℚ :=
  singleMass 0 s (2/2048) + singleMass 1 s (2/2048) + singleMass 2 s (4/2048) +
  arrivalLaw k x s / 2048 + (if s = ∅ then 2039/2048 else 0)

theorem background_nn (s : Finset (Fin 3)) : 0 ≤ background k x s := by
  unfold background arrivalLaw singleMass
  split_ifs <;> positivity

theorem background_sum : ∑ s, background k x s = 1 := by
  simp only [background,singleMass,sum_add_distrib,←sum_div,arrival_sum]
  norm_num

#print axioms background_sum
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
