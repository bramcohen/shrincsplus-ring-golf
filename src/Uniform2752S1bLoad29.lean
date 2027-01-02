import Uniform2752S1bLoad29Data

/-! `C5+.2` load-slab verification for `q = 29` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load29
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

private def ratesList : List Nat := [30,31,32,33,34,35,36,37,38,40,41,43,45,46,50,52,53,63,65,66]

private def slotSpec : List (Nat × Nat × Nat) := [(30,2,47),(31,0,50),(31,1,48),(31,2,0),(32,0,54),(32,1,53),(32,2,52),(33,0,8),(33,1,57),(33,2,56),(34,0,4),(34,1,2),(34,2,1),(35,0,11),(35,1,10),(35,2,9),(36,0,15),(36,1,14),(36,2,13),(37,0,22),(38,0,19),(38,1,18),(38,2,17),(40,0,28),(41,0,25),(41,1,24),(41,2,23),(43,0,60),(43,1,59),(43,2,58),(45,0,34),(46,0,31),(46,1,30),(46,2,29),(50,0,64),(50,1,63),(50,2,62),(52,0,40),(53,0,37),(53,1,36),(53,2,35),(63,0,68),(63,1,67),(63,2,66),(65,0,46),(66,0,43),(66,1,42),(66,2,41)]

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
theorem front_ok : CheckFrontFast.checkFrontLoad 29 capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad 29 Wave.cap29 Contacts.Sieve.Small.FirstBooks.Q29.u
      Contacts.Sieve.Small.FirstBooks.Q29.d cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad 29 cellDataOf CheckLoadFast.endpointsList = true := by
  decide +kernel

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    (CheckConcreteFast.checkConcreteLoad 29 cellDataOf earlyOf middleOf CheckLoadFast.endpointsList &&
      CheckLoadFast.slotsMatchRates slotTable rateSpecs) &&
      CheckLoadFast.checkDispatchLoad 29 cellDataOf slotTable slotOfEJ = true := by
  decide +kernel

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k 29 Wave.cap29 Contacts.Sieve.Small.FirstBooks.Q29.u
      Contacts.Sieve.Small.FirstBooks.Q29.d (earlyOf k) (middleOf k) :=
  CheckLoadFast.tables_of_load caps_K wave_valid cyclic_book words_complete
    front_ok sel_ok trans_ok concrete_and_dispatch_ok k (by fin_cases k <;> decide +kernel)

theorem first_retained (k : Fin 3) :
    W k 29 * ((∑ j ∈ range 26, prob 29 (fun a r =>
      deepAt j k 29 a r ∧ MiddleBand.allowed (MiddleBand.physical k 29) a r)) +
        spillS (Event.width k) 29) ≤ firstPrice k 29 :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k 29 * (∑ j ∈ Ico 26 36, prob 29 (fun a r =>
      deepAt j k 29 a r ∧ MiddleBand.allowed (MiddleBand.physical k 29) a r)) ≤
      midPrice k 29 :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load29
