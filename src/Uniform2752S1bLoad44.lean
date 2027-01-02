import Uniform2752S1bLoad44Data

/-! `C5+.2` load-slab verification for `q = 44` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load44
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

private def ratesList : List Nat := [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,65,66,67,68,69,78,79,80,81,82]

private def slotSpec : List (Nat × Nat × Nat) := [(45,2,81),(46,0,84),(46,1,82),(46,2,57),(47,0,60),(47,1,58),(47,2,0),(48,0,10),(48,1,63),(48,2,62),(49,0,7),(49,1,65),(49,2,64),(50,0,4),(50,1,2),(50,2,1),(51,0,13),(51,1,12),(51,2,11),(52,0,17),(52,1,16),(52,2,15),(53,0,23),(53,1,87),(53,2,86),(54,0,21),(54,1,20),(54,2,19),(55,0,32),(56,0,29),(57,0,27),(57,1,26),(57,2,25),(58,0,90),(58,1,89),(58,2,88),(59,0,68),(59,1,67),(59,2,66),(60,0,40),(61,0,37),(62,0,35),(62,1,34),(62,2,33),(65,0,93),(65,1,92),(65,2,91),(66,0,73),(66,1,72),(66,2,71),(67,0,48),(68,0,45),(69,0,43),(69,1,42),(69,2,41),(78,0,96),(78,1,95),(78,2,94),(79,0,78),(79,1,77),(79,2,76),(80,0,56),(81,0,53),(82,0,51),(82,1,50),(82,2,49)]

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
theorem front_ok : CheckFrontFast.checkFrontLoad 44 capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad 44 Wave.cap44 Contacts.Sieve.Small.FirstBooks.Q44.u
      Contacts.Sieve.Small.FirstBooks.Q44.d cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad 44 cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    (CheckConcreteFast.checkConcreteLoad 44 cellDataOf earlyOf middleOf CheckLoadFast.endpointsList &&
      CheckLoadFast.slotsMatchRates slotTable rateSpecs) &&
      CheckLoadFast.checkDispatchLoad 44 cellDataOf slotTable slotOfEJ = true := by
  decide +kernel

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k 44 Wave.cap44 Contacts.Sieve.Small.FirstBooks.Q44.u
      Contacts.Sieve.Small.FirstBooks.Q44.d (earlyOf k) (middleOf k) :=
  CheckLoadFast.tables_of_load caps_K wave_valid cyclic_book words_complete
    front_ok sel_ok trans_ok concrete_and_dispatch_ok k (by fin_cases k <;> decide +kernel)

theorem first_retained (k : Fin 3) :
    W k 44 * ((∑ j ∈ range 26, prob 44 (fun a r =>
      deepAt j k 44 a r ∧ MiddleBand.allowed (MiddleBand.physical k 44) a r)) +
        spillS (Event.width k) 44) ≤ firstPrice k 44 :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k 44 * (∑ j ∈ Ico 26 36, prob 44 (fun a r =>
      deepAt j k 44 a r ∧ MiddleBand.allowed (MiddleBand.physical k 44) a r)) ≤
      midPrice k 44 :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load44
