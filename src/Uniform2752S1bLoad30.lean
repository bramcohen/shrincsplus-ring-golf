import Uniform2752S1bLoad30Data

/-! `C5+.2` load-slab verification for `q = 30` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load30
open Finset FirstCover Contacts Batch MiddleBand
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 200000

private def ratesList : List Nat := [31,32,33,34,35,36,37,38,39,41,42,44,46,47,51,53,54,64,66,67]

private def slotSpec : List (Nat × Nat × Nat) := [(31,2,47),(32,0,50),(32,1,48),(32,2,0),(33,0,54),(33,1,53),(33,2,52),(34,0,8),(34,1,57),(34,2,56),(35,0,4),(35,1,2),(35,2,1),(36,0,11),(36,1,10),(36,2,9),(37,0,15),(37,1,14),(37,2,13),(38,0,22),(39,0,19),(39,1,18),(39,2,17),(41,0,28),(42,0,25),(42,1,24),(42,2,23),(44,0,60),(44,1,59),(44,2,58),(46,0,34),(47,0,31),(47,1,30),(47,2,29),(51,0,64),(51,1,63),(51,2,62),(53,0,40),(54,0,37),(54,1,36),(54,2,35),(64,0,68),(64,1,67),(64,2,66),(66,0,46),(67,0,43),(67,1,42),(67,2,41)]

private def slotTable : List (Nat × Nat × Nat) :=
  slotSpec.map fun p => (p.1, p.2.1, fronts.getD p.2.2 0)

private def rateSpecs : List (Nat × List (Nat × Nat) × List (Nat × Nat × Nat)) :=
  CheckLoadFast.buildRateSpecs ratesList slotTable

private def slotOfEJ (k : Fin 3) : List (List Nat) :=
  match k.val with
  | 0 => [
    [3,3,12,12,12,11,10,10,10,10,10,10,10,10,10,10,10,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
    [3,3,15,15,15,14,13,13,13,13,13,13,13,13,13,13,13,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
    [3,3,18,18,18,17,16,16,16,16,16,16,16,16,16,16,16,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],
    [3,3,22,22,22,21,20,20,20,20,20,20,20,20,20,20,20,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19],
    [3,3,26,26,26,25,24,24,24,24,24,24,24,24,24,24,24,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23],
    [3,3,33,33,33,32,31,31,31,31,31,31,31,31,31,31,31,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30],
    [3,3,40,40,40,39,38,38,38,38,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37],
    [3,3,47,47,47,46,45,45,45,45,45,45,45,45,45,45,45,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44]
  ]
  | 1 => [
    [0,0,3,3,2,1,10,10,10,10,10,10,10,10,10,10,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
    [0,0,6,6,5,4,13,13,13,13,13,13,13,13,13,13,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
    [0,0,9,9,8,7,16,16,16,16,16,16,16,16,16,16,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],
    [0,0,15,15,14,13,20,20,20,20,20,20,20,20,20,20,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19],
    [0,0,22,22,21,20,24,24,24,24,24,24,24,24,24,24,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23],
    [0,0,29,29,28,27,31,31,31,31,31,31,31,31,31,31,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30],
    [0,0,36,36,35,34,38,38,38,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37],
    [0,0,43,43,42,41,45,45,45,45,45,45,45,45,45,45,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44]
  ]
  | _ => [
    [0,0,3,2,1,10,10,10,10,10,10,10,10,10,10,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
    [0,0,6,5,4,13,13,13,13,13,13,13,13,13,13,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
    [0,0,9,8,7,16,16,16,16,16,16,16,16,16,16,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],
    [0,0,15,14,13,20,20,20,20,20,20,20,20,20,20,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19],
    [0,0,22,21,20,24,24,24,24,24,24,24,24,24,24,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23],
    [0,0,29,28,27,31,31,31,31,31,31,31,31,31,31,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30],
    [0,0,36,35,34,38,38,38,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37],
    [0,0,43,42,41,45,45,45,45,45,45,45,45,45,45,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44]
  ]

/-- Hoisted decl 1/4: all `b = false` front rates via `partialArr` + `univMenuAll`. -/
theorem front_ok : CheckFrontFast.checkFrontLoad 30 capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad 30 Wave.cap30 Contacts.Sieve.Small.FirstBooks.Q30.u
      Contacts.Sieve.Small.FirstBooks.Q30.d cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad 30 cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    (CheckConcreteFast.checkConcreteLoad 30 cellDataOf earlyOf middleOf CheckLoadFast.endpointsList &&
      CheckLoadFast.slotsMatchRates slotTable rateSpecs) &&
      CheckLoadFast.checkDispatchLoad 30 cellDataOf slotTable slotOfEJ = true := by
  decide +kernel

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k 30 Wave.cap30 Contacts.Sieve.Small.FirstBooks.Q30.u
      Contacts.Sieve.Small.FirstBooks.Q30.d (earlyOf k) (middleOf k) :=
  CheckLoadFast.tables_of_load caps_K wave_valid cyclic_book words_complete
    front_ok sel_ok trans_ok concrete_and_dispatch_ok k (by fin_cases k <;> decide +kernel)

theorem first_retained (k : Fin 3) :
    W k 30 * ((∑ j ∈ range 26, prob 30 (fun a r =>
      deepAt j k 30 a r ∧ MiddleBand.allowed (MiddleBand.physical k 30) a r)) +
        spillS (Event.width k) 30) ≤ firstPrice k 30 :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k 30 * (∑ j ∈ Ico 26 36, prob 30 (fun a r =>
      deepAt j k 30 a r ∧ MiddleBand.allowed (MiddleBand.physical k 30) a r)) ≤
      midPrice k 30 :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load30
