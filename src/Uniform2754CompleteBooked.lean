import Uniform2754CompletePooled
import Uniform2754CompleteSchedule

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.CompleteInvoice
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

/-- Sum the retained ticks and the separate pruning reserve only once. -/
theorem bookedTotal (i : Fin 25) : (booked i).total ≤ completeTicks i := by
  fin_cases i <;> decide +kernel

/-- A route only has to cover cells assigned to it. Its losses are in
micro-G, so the reserve pays a single rounding after summation. -/
structure RoutePaid (i : Fin 25) (route : Prop → Prop) (loss : Losses) : Prop where
  cell : ∀ j, inRange j → ∀ k m, Sizes.possible j.val ((interiorLoad i).val+1) k m →
    route ((booked i).ordered j k m) →
    charge i j k m ≤ ((booked i).ticks j k m : ℚ)/2^20 + loss j k m
  nn : ∀ j k m, 0 ≤ loss j k m

theorem bookedRow {i : Fin 25} {O P : Losses}
    (ordered : RoutePaid i id O) (projected : RoutePaid i Not P)
    (debit : (∑ j, ∑ k, ∑ m, O j k m) + (∑ j, ∑ k, ∑ m, P j k m) ≤
      ((booked i).reserve : ℚ)/2^20) :
    Pooled i (booked i).ticks (fun j k m => O j k m + P j k m) (booked i).reserve := by
  constructor
  · intro j hj k m hm
    by_cases use : (booked i).ordered j k m
    · exact (ordered.cell j hj k m hm use).trans
        (add_le_add_right (le_add_of_nonneg_right (projected.nn j k m)) _)
    exact (projected.cell j hj k m hm use).trans
      (add_le_add_right (le_add_of_nonneg_left (ordered.nn j k m)) _)
  · exact fun j k m => add_nonneg (ordered.nn j k m) (projected.nn j k m)
  · simpa only [sum_add_distrib] using debit
  · rw [← Schedule.total_eq]
    exact bookedTotal i

theorem completeBooked (four : Paid 0 (fun _ _ _ => 0))
    (rows : ∀ i : Fin 25, 0 < i.val → ∃ O P, RoutePaid i id O ∧ RoutePaid i Not P ∧
      (∑ j, ∑ k, ∑ m, O j k m) + (∑ j, ∑ k, ∑ m, P j k m) ≤ ((booked i).reserve : ℚ)/2^20) :
    totalCost otherRows ≤ (Prices.targets exactRows).complete := by
  apply completePooled four
  intro i hi
  obtain ⟨O,P,o,p,d⟩ := rows i hi
  exact ⟨_,_,_,bookedRow o p d⟩

#print axioms bookedTotal
#print axioms completeBooked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.CompleteInvoice
