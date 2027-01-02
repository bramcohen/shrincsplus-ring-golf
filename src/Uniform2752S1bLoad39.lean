import Uniform2752S1bLoad39Data

/-! `C5+.2` load-slab verification for `q = 39` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load39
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

private def ratesList : List Nat := [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,60,61,62,63,64,73,74,75,76,77]

private def slotSpec : List (Nat × Nat × Nat) := [(40,2,81),(41,0,84),(41,1,82),(41,2,57),(42,0,60),(42,1,58),(42,2,0),(43,0,10),(43,1,63),(43,2,62),(44,0,7),(44,1,65),(44,2,64),(45,0,4),(45,1,2),(45,2,1),(46,0,13),(46,1,12),(46,2,11),(47,0,17),(47,1,16),(47,2,15),(48,0,23),(48,1,87),(48,2,86),(49,0,21),(49,1,20),(49,2,19),(50,0,32),(51,0,29),(52,0,27),(52,1,26),(52,2,25),(53,0,90),(53,1,89),(53,2,88),(54,0,68),(54,1,67),(54,2,66),(55,0,40),(56,0,37),(57,0,35),(57,1,34),(57,2,33),(60,0,93),(60,1,92),(60,2,91),(61,0,73),(61,1,72),(61,2,71),(62,0,48),(63,0,45),(64,0,43),(64,1,42),(64,2,41),(73,0,96),(73,1,95),(73,2,94),(74,0,78),(74,1,77),(74,2,76),(75,0,56),(76,0,53),(77,0,51),(77,1,50),(77,2,49)]

private def slotTable : List (Nat × Nat × Nat) :=
  slotSpec.map fun p => (p.1, p.2.1, fronts.getD p.2.2 0)

private def rateSpecs : List (Nat × List (Nat × Nat) × List (Nat × Nat × Nat)) :=
  CheckLoadFast.buildRateSpecs ratesList slotTable

private def slotOfEJ (k : Fin 3) : List (List Nat) :=
  match k.val with
  | 0 => [
    [6,6,15,15,15,14,13,13,13,13,13,10,10,10,10,10,10,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
    [6,6,18,18,18,17,16,16,16,16,16,13,13,13,13,13,13,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
    [6,6,21,21,21,20,19,19,19,19,19,16,16,16,16,16,16,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],
    [6,6,27,27,27,26,25,25,25,25,25,22,22,22,22,22,22,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19],
    [6,6,32,32,32,31,30,30,30,30,30,29,29,29,29,29,29,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28],
    [6,6,43,43,43,42,41,41,41,41,41,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39],
    [6,6,54,54,54,53,52,52,52,52,52,51,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50],
    [6,6,65,65,65,64,63,63,63,63,63,62,62,62,62,62,62,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61]
  ]
  | 1 => [
    [3,3,6,6,5,4,10,10,10,10,10,10,10,10,10,10,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
    [3,3,9,9,8,7,13,13,13,13,13,13,13,13,13,13,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
    [3,3,12,12,11,10,16,16,16,16,16,16,16,16,16,16,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],
    [3,3,18,18,17,16,22,22,22,22,22,22,22,22,22,22,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19],
    [3,3,27,27,26,25,29,29,29,29,29,29,29,29,29,29,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28],
    [3,3,38,38,37,36,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39],
    [3,3,49,49,48,47,51,51,51,51,51,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50],
    [3,3,60,60,59,58,62,62,62,62,62,62,62,62,62,62,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61]
  ]
  | _ => [
    [0,0,3,2,1,10,10,10,10,10,10,10,10,10,10,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
    [0,0,6,5,4,13,13,13,13,13,13,13,13,13,13,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],
    [0,0,9,8,7,16,16,16,16,16,16,16,16,16,16,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],
    [0,0,15,14,13,22,22,22,22,22,22,22,22,22,22,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19],
    [0,0,24,23,22,29,29,29,29,29,29,29,29,29,29,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28],
    [0,0,35,34,33,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39],
    [0,0,46,45,44,51,51,51,51,51,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50],
    [0,0,57,56,55,62,62,62,62,62,62,62,62,62,62,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61]
  ]

/-- Hoisted decl 1/4: all `b = false` front rates via `partialArr` + `univMenuAll`. -/
theorem front_ok : CheckFrontFast.checkFrontLoad 39 capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad 39 Wave.cap39 Contacts.Sieve.Small.FirstBooks.Q39.u
      Contacts.Sieve.Small.FirstBooks.Q39.d cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad 39 cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    (CheckConcreteFast.checkConcreteLoad 39 cellDataOf earlyOf middleOf CheckLoadFast.endpointsList &&
      CheckLoadFast.slotsMatchRates slotTable rateSpecs) &&
      CheckLoadFast.checkDispatchLoad 39 cellDataOf slotTable slotOfEJ = true := by
  decide +kernel

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k 39 Wave.cap39 Contacts.Sieve.Small.FirstBooks.Q39.u
      Contacts.Sieve.Small.FirstBooks.Q39.d (earlyOf k) (middleOf k) :=
  CheckLoadFast.tables_of_load caps_K wave_valid cyclic_book words_complete
    front_ok sel_ok trans_ok concrete_and_dispatch_ok k (by fin_cases k <;> decide +kernel)

theorem first_retained (k : Fin 3) :
    W k 39 * ((∑ j ∈ range 26, prob 39 (fun a r =>
      deepAt j k 39 a r ∧ MiddleBand.allowed (MiddleBand.physical k 39) a r)) +
        spillS (Event.width k) 39) ≤ firstPrice k 39 :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k 39 * (∑ j ∈ Ico 26 36, prob 39 (fun a r =>
      deepAt j k 39 a r ∧ MiddleBand.allowed (MiddleBand.physical k 39) a r)) ≤
      midPrice k 39 :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load39
