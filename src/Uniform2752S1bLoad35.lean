import Uniform2752S1bLoad35Data

/-! `C5+.2` load-slab verification for `q = 35` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load35
open Finset FirstCover Contacts Batch MiddleBand
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Uniform2752InteriorBandSieveUpperRef
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

private def endpointsList : List Nat := [1, 2, 3, 5, 8, 13, 20, 33]

private def rateSpecs : List (Nat × List (Nat × Nat) × List (Nat × Nat × Nat)) :=
  [
    (36, [(0, 2)], [(0, 2, fronts.getD 81 0)]),
    (37, [(1, 0), (2, 1), (3, 2)], [(1, 0, fronts.getD 84 0), (2, 1, fronts.getD 82 0), (3, 2, fronts.getD 57 0)]),
    (38, [(4, 0), (5, 1), (6, 2)], [(4, 0, fronts.getD 60 0), (5, 1, fronts.getD 58 0), (6, 2, fronts.getD 0 0)]),
    (39, [(7, 0), (8, 1), (9, 2)], [(7, 0, fronts.getD 10 0), (8, 1, fronts.getD 63 0), (9, 2, fronts.getD 62 0)]),
    (40, [(10, 0), (11, 1), (12, 2)], [(10, 0, fronts.getD 7 0), (11, 1, fronts.getD 65 0), (12, 2, fronts.getD 64 0)]),
    (41, [(13, 0), (14, 1), (15, 2)], [(13, 0, fronts.getD 4 0), (14, 1, fronts.getD 2 0), (15, 2, fronts.getD 1 0)]),
    (42, [(16, 0), (17, 1), (18, 2)], [(16, 0, fronts.getD 13 0), (17, 1, fronts.getD 12 0), (18, 2, fronts.getD 11 0)]),
    (43, [(19, 0), (20, 1), (21, 2)], [(19, 0, fronts.getD 17 0), (20, 1, fronts.getD 16 0), (21, 2, fronts.getD 15 0)]),
    (44, [(22, 0), (23, 1), (24, 2)], [(22, 0, fronts.getD 23 0), (23, 1, fronts.getD 87 0), (24, 2, fronts.getD 86 0)]),
    (45, [(25, 0), (26, 1), (27, 2)], [(25, 0, fronts.getD 21 0), (26, 1, fronts.getD 20 0), (27, 2, fronts.getD 19 0)]),
    (46, [(28, 0)], [(28, 0, fronts.getD 32 0)]),
    (47, [(29, 0)], [(29, 0, fronts.getD 29 0)]),
    (48, [(30, 0), (31, 1), (32, 2)], [(30, 0, fronts.getD 27 0), (31, 1, fronts.getD 26 0), (32, 2, fronts.getD 25 0)]),
    (49, [(33, 0), (34, 1), (35, 2)], [(33, 0, fronts.getD 90 0), (34, 1, fronts.getD 89 0), (35, 2, fronts.getD 88 0)]),
    (50, [(36, 0), (37, 1), (38, 2)], [(36, 0, fronts.getD 68 0), (37, 1, fronts.getD 67 0), (38, 2, fronts.getD 66 0)]),
    (51, [(39, 0)], [(39, 0, fronts.getD 40 0)]),
    (52, [(40, 0)], [(40, 0, fronts.getD 37 0)]),
    (53, [(41, 0), (42, 1), (43, 2)], [(41, 0, fronts.getD 35 0), (42, 1, fronts.getD 34 0), (43, 2, fronts.getD 33 0)]),
    (56, [(44, 0), (45, 1), (46, 2)], [(44, 0, fronts.getD 93 0), (45, 1, fronts.getD 92 0), (46, 2, fronts.getD 91 0)]),
    (57, [(47, 0), (48, 1), (49, 2)], [(47, 0, fronts.getD 73 0), (48, 1, fronts.getD 72 0), (49, 2, fronts.getD 71 0)]),
    (58, [(50, 0)], [(50, 0, fronts.getD 48 0)]),
    (59, [(51, 0)], [(51, 0, fronts.getD 45 0)]),
    (60, [(52, 0), (53, 1), (54, 2)], [(52, 0, fronts.getD 43 0), (53, 1, fronts.getD 42 0), (54, 2, fronts.getD 41 0)]),
    (69, [(55, 0), (56, 1), (57, 2)], [(55, 0, fronts.getD 96 0), (56, 1, fronts.getD 95 0), (57, 2, fronts.getD 94 0)]),
    (70, [(58, 0), (59, 1), (60, 2)], [(58, 0, fronts.getD 78 0), (59, 1, fronts.getD 77 0), (60, 2, fronts.getD 76 0)]),
    (71, [(61, 0)], [(61, 0, fronts.getD 56 0)]),
    (72, [(62, 0)], [(62, 0, fronts.getD 53 0)]),
    (73, [(63, 0), (64, 1), (65, 2)], [(63, 0, fronts.getD 51 0), (64, 1, fronts.getD 50 0), (65, 2, fronts.getD 49 0)])
  ]

private def slotTable : List (Nat × Nat × Nat) :=
  [
    (36, 2, fronts.getD 81 0),
    (37, 0, fronts.getD 84 0),
    (37, 1, fronts.getD 82 0),
    (37, 2, fronts.getD 57 0),
    (38, 0, fronts.getD 60 0),
    (38, 1, fronts.getD 58 0),
    (38, 2, fronts.getD 0 0),
    (39, 0, fronts.getD 10 0),
    (39, 1, fronts.getD 63 0),
    (39, 2, fronts.getD 62 0),
    (40, 0, fronts.getD 7 0),
    (40, 1, fronts.getD 65 0),
    (40, 2, fronts.getD 64 0),
    (41, 0, fronts.getD 4 0),
    (41, 1, fronts.getD 2 0),
    (41, 2, fronts.getD 1 0),
    (42, 0, fronts.getD 13 0),
    (42, 1, fronts.getD 12 0),
    (42, 2, fronts.getD 11 0),
    (43, 0, fronts.getD 17 0),
    (43, 1, fronts.getD 16 0),
    (43, 2, fronts.getD 15 0),
    (44, 0, fronts.getD 23 0),
    (44, 1, fronts.getD 87 0),
    (44, 2, fronts.getD 86 0),
    (45, 0, fronts.getD 21 0),
    (45, 1, fronts.getD 20 0),
    (45, 2, fronts.getD 19 0),
    (46, 0, fronts.getD 32 0),
    (47, 0, fronts.getD 29 0),
    (48, 0, fronts.getD 27 0),
    (48, 1, fronts.getD 26 0),
    (48, 2, fronts.getD 25 0),
    (49, 0, fronts.getD 90 0),
    (49, 1, fronts.getD 89 0),
    (49, 2, fronts.getD 88 0),
    (50, 0, fronts.getD 68 0),
    (50, 1, fronts.getD 67 0),
    (50, 2, fronts.getD 66 0),
    (51, 0, fronts.getD 40 0),
    (52, 0, fronts.getD 37 0),
    (53, 0, fronts.getD 35 0),
    (53, 1, fronts.getD 34 0),
    (53, 2, fronts.getD 33 0),
    (56, 0, fronts.getD 93 0),
    (56, 1, fronts.getD 92 0),
    (56, 2, fronts.getD 91 0),
    (57, 0, fronts.getD 73 0),
    (57, 1, fronts.getD 72 0),
    (57, 2, fronts.getD 71 0),
    (58, 0, fronts.getD 48 0),
    (59, 0, fronts.getD 45 0),
    (60, 0, fronts.getD 43 0),
    (60, 1, fronts.getD 42 0),
    (60, 2, fronts.getD 41 0),
    (69, 0, fronts.getD 96 0),
    (69, 1, fronts.getD 95 0),
    (69, 2, fronts.getD 94 0),
    (70, 0, fronts.getD 78 0),
    (70, 1, fronts.getD 77 0),
    (70, 2, fronts.getD 76 0),
    (71, 0, fronts.getD 56 0),
    (72, 0, fronts.getD 53 0),
    (73, 0, fronts.getD 51 0),
    (73, 1, fronts.getD 50 0),
    (73, 2, fronts.getD 49 0)
  ]

private def slotOfEJ (k : Fin 3) : List (List Nat) :=
  match k.val with
  | 0 =>
    [
      [6, 6, 15, 15, 15, 14, 13, 13, 13, 13, 13, 10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
      [6, 6, 18, 18, 18, 17, 16, 16, 16, 16, 16, 13, 13, 13, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
      [6, 6, 21, 21, 21, 20, 19, 19, 19, 19, 19, 16, 16, 16, 16, 16, 16, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13],
      [6, 6, 27, 27, 27, 26, 25, 25, 25, 25, 25, 22, 22, 22, 22, 22, 22, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19],
      [6, 6, 32, 32, 32, 31, 30, 30, 30, 30, 30, 29, 29, 29, 29, 29, 29, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28],
      [6, 6, 43, 43, 43, 42, 41, 41, 41, 41, 41, 40, 40, 40, 40, 40, 40, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39],
      [6, 6, 54, 54, 54, 53, 52, 52, 52, 52, 52, 51, 51, 51, 51, 51, 51, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50],
      [6, 6, 65, 65, 65, 64, 63, 63, 63, 63, 63, 62, 62, 62, 62, 62, 62, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61]
    ]
  | 1 =>
    [
      [3, 3, 6, 6, 5, 4, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
      [3, 3, 9, 9, 8, 7, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
      [3, 3, 12, 12, 11, 10, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13],
      [3, 3, 18, 18, 17, 16, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19],
      [3, 3, 27, 27, 26, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28],
      [3, 3, 38, 38, 37, 36, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39],
      [3, 3, 49, 49, 48, 47, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50],
      [3, 3, 60, 60, 59, 58, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61]
    ]
  | _ =>
    [
      [0, 0, 3, 2, 1, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
      [0, 0, 6, 5, 4, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
      [0, 0, 9, 8, 7, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13],
      [0, 0, 15, 14, 13, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19],
      [0, 0, 24, 23, 22, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28],
      [0, 0, 35, 34, 33, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39],
      [0, 0, 46, 45, 44, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50],
      [0, 0, 57, 56, 55, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61]
    ]

/-- Hoisted decl 1/4: all `b = false` front rates via `partialArr` + `univMenuAll`. -/
theorem front_ok : CheckFrontFast.checkFrontLoad 35 capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad 35 Wave.cap35 Contacts.Sieve.Small.FirstBooks.Q35.u
      Contacts.Sieve.Small.FirstBooks.Q35.d cellDataOf endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad 35 cellDataOf endpointsList = true := by
  decide +kernel

private def checkDispatch : Bool :=
  (List.finRange 3).all fun k =>
    (List.range 8).all fun ei =>
      let e := endpointsList.getD ei 0
      (List.range 36).all fun j =>
        let s := ((slotOfEJ k).getD ei []).getD j 0
        let entry := slotTable.getD s (0, 0, 0)
        decide (s < 66) &&
        decide (entry.1 = (cellDataOf k).firstRate e j false) &&
        decide (entry.2.1 = min (6 - k.val - j) 2) &&
        decide (entry.2.2 = ((cellDataOf k).rates e j false).fronts) &&
        (!(decide (5 - k.val ≤ j)) ||
          (List.range 7).all fun z =>
            decide ((upperRef 35 ((cellDataOf k).firstRate e j true) (6 - k.val - j) true (fun _ => 0)).getD z 0 ≤
              FirstCover.Rank.Packed.Raw.read ((cellDataOf k).rates e j true).fronts 225 z))

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    CheckConcreteFast.checkConcreteLoad 35 cellDataOf earlyOf middleOf endpointsList &&
      checkDispatch = true := by
  decide +kernel

private theorem slot_bound (s : Nat) (hs : s < 66) (z : Nat) (hz : z < 7) :
    let entry := slotTable.getD s (0, 0, 0)
    ((sieveRef 35 entry.1 Contacts.Sieve.Small.FirstBooks.Q35.K).getD entry.2.1 []).getD z 0 ≤
      FirstCover.Rank.Packed.Raw.read entry.2.2 225 z := by
  interval_cases s
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 36 _ _ (by decide) 0 2 (fronts.getD 81 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 37 _ _ (by decide) 1 0 (fronts.getD 84 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 37 _ _ (by decide) 2 1 (fronts.getD 82 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 37 _ _ (by decide) 3 2 (fronts.getD 57 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 38 _ _ (by decide) 4 0 (fronts.getD 60 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 38 _ _ (by decide) 5 1 (fronts.getD 58 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 38 _ _ (by decide) 6 2 (fronts.getD 0 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 39 _ _ (by decide) 7 0 (fronts.getD 10 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 39 _ _ (by decide) 8 1 (fronts.getD 63 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 39 _ _ (by decide) 9 2 (fronts.getD 62 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 40 _ _ (by decide) 10 0 (fronts.getD 7 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 40 _ _ (by decide) 11 1 (fronts.getD 65 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 40 _ _ (by decide) 12 2 (fronts.getD 64 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 41 _ _ (by decide) 13 0 (fronts.getD 4 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 41 _ _ (by decide) 14 1 (fronts.getD 2 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 41 _ _ (by decide) 15 2 (fronts.getD 1 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 42 _ _ (by decide) 16 0 (fronts.getD 13 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 42 _ _ (by decide) 17 1 (fronts.getD 12 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 42 _ _ (by decide) 18 2 (fronts.getD 11 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 43 _ _ (by decide) 19 0 (fronts.getD 17 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 43 _ _ (by decide) 20 1 (fronts.getD 16 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 43 _ _ (by decide) 21 2 (fronts.getD 15 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 44 _ _ (by decide) 22 0 (fronts.getD 23 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 44 _ _ (by decide) 23 1 (fronts.getD 87 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 44 _ _ (by decide) 24 2 (fronts.getD 86 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 45 _ _ (by decide) 25 0 (fronts.getD 21 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 45 _ _ (by decide) 26 1 (fronts.getD 20 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 45 _ _ (by decide) 27 2 (fronts.getD 19 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 46 _ _ (by decide) 28 0 (fronts.getD 32 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 47 _ _ (by decide) 29 0 (fronts.getD 29 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 48 _ _ (by decide) 30 0 (fronts.getD 27 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 48 _ _ (by decide) 31 1 (fronts.getD 26 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 48 _ _ (by decide) 32 2 (fronts.getD 25 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 49 _ _ (by decide) 33 0 (fronts.getD 90 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 49 _ _ (by decide) 34 1 (fronts.getD 89 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 49 _ _ (by decide) 35 2 (fronts.getD 88 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 50 _ _ (by decide) 36 0 (fronts.getD 68 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 50 _ _ (by decide) 37 1 (fronts.getD 67 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 50 _ _ (by decide) 38 2 (fronts.getD 66 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 51 _ _ (by decide) 39 0 (fronts.getD 40 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 52 _ _ (by decide) 40 0 (fronts.getD 37 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 53 _ _ (by decide) 41 0 (fronts.getD 35 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 53 _ _ (by decide) 42 1 (fronts.getD 34 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 53 _ _ (by decide) 43 2 (fronts.getD 33 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 56 _ _ (by decide) 44 0 (fronts.getD 93 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 56 _ _ (by decide) 45 1 (fronts.getD 92 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 56 _ _ (by decide) 46 2 (fronts.getD 91 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 57 _ _ (by decide) 47 0 (fronts.getD 73 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 57 _ _ (by decide) 48 1 (fronts.getD 72 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 57 _ _ (by decide) 49 2 (fronts.getD 71 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 58 _ _ (by decide) 50 0 (fronts.getD 48 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 59 _ _ (by decide) 51 0 (fronts.getD 45 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 60 _ _ (by decide) 52 0 (fronts.getD 43 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 60 _ _ (by decide) 53 1 (fronts.getD 42 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 60 _ _ (by decide) 54 2 (fronts.getD 41 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 69 _ _ (by decide) 55 0 (fronts.getD 96 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 69 _ _ (by decide) 56 1 (fronts.getD 95 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 69 _ _ (by decide) 57 2 (fronts.getD 94 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 70 _ _ (by decide) 58 0 (fronts.getD 78 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 70 _ _ (by decide) 59 1 (fronts.getD 77 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 70 _ _ (by decide) 60 2 (fronts.getD 76 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 71 _ _ (by decide) 61 0 (fronts.getD 56 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 72 _ _ (by decide) 62 0 (fronts.getD 53 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 73 _ _ (by decide) 63 0 (fronts.getD 51 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 73 _ _ (by decide) 64 1 (fronts.getD 50 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 35 capsQ slotSplits rateSpecs front_ok 73 _ _ (by decide) 65 2 (fronts.getD 49 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q35.K caps_K z hz

private theorem endpoints_mem (k : Fin 3) (e : ℕ)
    (he : e ∈ MiddleBand.endpoints false (fourth k 35)) : e ∈ endpointsList := by
  have h : e ∈ ({1, 2, 3, 5, 8, 13, 20, 33} : Finset ℕ) := by
    have hEq : MiddleBand.endpoints false (fourth k 35) = ({1, 2, 3, 5, 8, 13, 20, 33} : Finset ℕ) := by
      fin_cases k <;> decide +kernel
    rwa [hEq] at he
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k 35 Wave.cap35 Contacts.Sieve.Small.FirstBooks.Q35.u
      Contacts.Sieve.Small.FirstBooks.Q35.d (earlyOf k) (middleOf k) := by
  have hcd := Bool.and_eq_true_iff.mp concrete_and_dispatch_ok
  have hconc := CheckConcreteFast.concrete_of_load hcd.1 k
  have hdisp := hcd.2
  refine
    { wave_valid := wave_valid
       cyclic_book := cyclic_book
       words := words_complete
       side := fun e he j hj b hb => (hconc.2.2 e (endpoints_mem k e he) j hj b hb).1
       front := fun e he j hj b hb => ?_
       middle := fun e he j hj b hb s hjs hs =>
         CheckSelFast.selection_of_load sel_ok k (endpoints_mem k e he) hj hb hjs hs
       transport := fun e he j hj b hb =>
         CheckTransFast.transport_of_load trans_ok k (endpoints_mem k e he) hj hb
       budget_early := fun e he j hj b hb => by
         have hc := hconc.2.2 e (endpoints_mem k e he) j (hj.trans (by decide)) b hb
         simpa [hj] using And.intro hc.2.1 hc.2.2
       budget_middle := fun e he j hlo hhi b hb => by
         have hc := hconc.2.2 e (endpoints_mem k e he) j hhi b hb
         have hn : ¬ j < 26 := by omega
         simpa [hn] using And.intro hc.2.1 hc.2.2
       early_cap := hconc.1
       middle_cap := hconc.2.1 }
  intro i
  have hm := endpoints_mem k e he
  rcases List.mem_iff_getElem.mp hm with ⟨ei, hei8, rfl⟩
  have h1 := List.all_eq_true.mp hdisp k (List.mem_finRange k)
  have h2 := List.all_eq_true.mp h1 ei (List.mem_range.mpr hei8)
  have h3 := List.all_eq_true.mp h2 j (List.mem_range.mpr hj)
  have heEq : endpointsList.getD ei 0 = endpointsList[ei] := by
    simp [List.getD_eq_getElem?_getD, hei8]
  rw [heEq] at h3
  simp only [Bool.and_eq_true] at h3
  obtain ⟨⟨⟨⟨hs, hr⟩, hf⟩, hfw⟩, htrue⟩ := h3
  change (upperRef 35 ((cellDataOf k).firstRate endpointsList[ei] j b) (6 - k.val - j) b
    Contacts.Sieve.Small.FirstBooks.Q35.K).getD i.val 0 ≤
    FirstCover.Rank.Packed.Raw.read ((cellDataOf k).rates endpointsList[ei] j b).fronts 225 i.val
  cases b
  · have hsb := slot_bound (((slotOfEJ k).getD ei []).getD j 0) (of_decide_eq_true hs) i.val i.isLt
    dsimp only at hsb
    rw [of_decide_eq_true hr, of_decide_eq_true hf, of_decide_eq_true hfw] at hsb
    simpa [upperRef] using hsb
  · have hjlo : 5 - k.val ≤ j := by
      unfold FirstCover.supported at hb
      simp at hb; omega
    simp only [hjlo, decide_true, Bool.not_true, Bool.false_or] at htrue
    exact of_decide_eq_true (List.all_eq_true.mp htrue i.val (List.mem_range.mpr i.isLt))

theorem first_retained (k : Fin 3) :
    W k 35 * ((∑ j ∈ range 26, prob 35 (fun a r =>
      deepAt j k 35 a r ∧ MiddleBand.allowed (MiddleBand.physical k 35) a r)) +
        spillS (Event.width k) 35) ≤ firstPrice k 35 :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k 35 * (∑ j ∈ Ico 26 36, prob 35 (fun a r =>
      deepAt j k 35 a r ∧ MiddleBand.allowed (MiddleBand.physical k 35) a r)) ≤
      midPrice k 35 :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load35
