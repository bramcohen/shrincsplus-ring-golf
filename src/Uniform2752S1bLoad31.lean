import Uniform2752S1bLoad31Data

/-! `C5+.2` load-slab verification for `q = 31` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load31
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
    (32, [(0, 2)], [(0, 2, fronts.getD 57 0)]),
    (33, [(1, 0), (2, 1), (3, 2)], [(1, 0, fronts.getD 61 0), (2, 1, fronts.getD 59 0), (3, 2, fronts.getD 58 0)]),
    (34, [(4, 0), (5, 1), (6, 2)], [(4, 0, fronts.getD 65 0), (5, 1, fronts.getD 64 0), (6, 2, fronts.getD 0 0)]),
    (35, [(7, 0), (8, 1), (9, 2)], [(7, 0, fronts.getD 10 0), (8, 1, fronts.getD 67 0), (9, 2, fronts.getD 66 0)]),
    (36, [(10, 0)], [(10, 0, fronts.getD 7 0)]),
    (37, [(11, 0), (12, 1), (13, 2)], [(11, 0, fronts.getD 4 0), (12, 1, fronts.getD 2 0), (13, 2, fronts.getD 1 0)]),
    (38, [(14, 0), (15, 1), (16, 2)], [(14, 0, fronts.getD 13 0), (15, 1, fronts.getD 12 0), (16, 2, fronts.getD 11 0)]),
    (39, [(17, 0), (18, 1), (19, 2)], [(17, 0, fronts.getD 17 0), (18, 1, fronts.getD 16 0), (19, 2, fronts.getD 15 0)]),
    (40, [(20, 0), (21, 1), (22, 2)], [(20, 0, fronts.getD 23 0), (21, 1, fronts.getD 69 0), (22, 2, fronts.getD 68 0)]),
    (41, [(23, 0), (24, 1), (25, 2)], [(23, 0, fronts.getD 21 0), (24, 1, fronts.getD 20 0), (25, 2, fronts.getD 19 0)]),
    (42, [(26, 0)], [(26, 0, fronts.getD 32 0)]),
    (43, [(27, 0)], [(27, 0, fronts.getD 29 0)]),
    (44, [(28, 0), (29, 1), (30, 2)], [(28, 0, fronts.getD 27 0), (29, 1, fronts.getD 26 0), (30, 2, fronts.getD 25 0)]),
    (45, [(31, 0), (32, 1), (33, 2)], [(31, 0, fronts.getD 72 0), (32, 1, fronts.getD 71 0), (33, 2, fronts.getD 70 0)]),
    (47, [(34, 0)], [(34, 0, fronts.getD 40 0)]),
    (48, [(35, 0)], [(35, 0, fronts.getD 37 0)]),
    (49, [(36, 0), (37, 1), (38, 2)], [(36, 0, fronts.getD 35 0), (37, 1, fronts.getD 34 0), (38, 2, fronts.getD 33 0)]),
    (52, [(39, 0), (40, 1), (41, 2)], [(39, 0, fronts.getD 76 0), (40, 1, fronts.getD 75 0), (41, 2, fronts.getD 74 0)]),
    (54, [(42, 0)], [(42, 0, fronts.getD 48 0)]),
    (55, [(43, 0)], [(43, 0, fronts.getD 45 0)]),
    (56, [(44, 0), (45, 1), (46, 2)], [(44, 0, fronts.getD 43 0), (45, 1, fronts.getD 42 0), (46, 2, fronts.getD 41 0)]),
    (65, [(47, 0), (48, 1), (49, 2)], [(47, 0, fronts.getD 80 0), (48, 1, fronts.getD 79 0), (49, 2, fronts.getD 78 0)]),
    (67, [(50, 0)], [(50, 0, fronts.getD 56 0)]),
    (68, [(51, 0)], [(51, 0, fronts.getD 53 0)]),
    (69, [(52, 0), (53, 1), (54, 2)], [(52, 0, fronts.getD 51 0), (53, 1, fronts.getD 50 0), (54, 2, fronts.getD 49 0)])
  ]

private def slotTable : List (Nat × Nat × Nat) :=
  [
    (32, 2, fronts.getD 57 0),
    (33, 0, fronts.getD 61 0),
    (33, 1, fronts.getD 59 0),
    (33, 2, fronts.getD 58 0),
    (34, 0, fronts.getD 65 0),
    (34, 1, fronts.getD 64 0),
    (34, 2, fronts.getD 0 0),
    (35, 0, fronts.getD 10 0),
    (35, 1, fronts.getD 67 0),
    (35, 2, fronts.getD 66 0),
    (36, 0, fronts.getD 7 0),
    (37, 0, fronts.getD 4 0),
    (37, 1, fronts.getD 2 0),
    (37, 2, fronts.getD 1 0),
    (38, 0, fronts.getD 13 0),
    (38, 1, fronts.getD 12 0),
    (38, 2, fronts.getD 11 0),
    (39, 0, fronts.getD 17 0),
    (39, 1, fronts.getD 16 0),
    (39, 2, fronts.getD 15 0),
    (40, 0, fronts.getD 23 0),
    (40, 1, fronts.getD 69 0),
    (40, 2, fronts.getD 68 0),
    (41, 0, fronts.getD 21 0),
    (41, 1, fronts.getD 20 0),
    (41, 2, fronts.getD 19 0),
    (42, 0, fronts.getD 32 0),
    (43, 0, fronts.getD 29 0),
    (44, 0, fronts.getD 27 0),
    (44, 1, fronts.getD 26 0),
    (44, 2, fronts.getD 25 0),
    (45, 0, fronts.getD 72 0),
    (45, 1, fronts.getD 71 0),
    (45, 2, fronts.getD 70 0),
    (47, 0, fronts.getD 40 0),
    (48, 0, fronts.getD 37 0),
    (49, 0, fronts.getD 35 0),
    (49, 1, fronts.getD 34 0),
    (49, 2, fronts.getD 33 0),
    (52, 0, fronts.getD 76 0),
    (52, 1, fronts.getD 75 0),
    (52, 2, fronts.getD 74 0),
    (54, 0, fronts.getD 48 0),
    (55, 0, fronts.getD 45 0),
    (56, 0, fronts.getD 43 0),
    (56, 1, fronts.getD 42 0),
    (56, 2, fronts.getD 41 0),
    (65, 0, fronts.getD 80 0),
    (65, 1, fronts.getD 79 0),
    (65, 2, fronts.getD 78 0),
    (67, 0, fronts.getD 56 0),
    (68, 0, fronts.getD 53 0),
    (69, 0, fronts.getD 51 0),
    (69, 1, fronts.getD 50 0),
    (69, 2, fronts.getD 49 0)
  ]

private def slotOfEJ (k : Fin 3) : List (List Nat) :=
  match k.val with
  | 0 =>
    [
      [6, 6, 13, 13, 13, 12, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
      [6, 6, 16, 16, 16, 15, 14, 14, 14, 14, 14, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
      [6, 6, 19, 19, 19, 18, 17, 17, 17, 17, 17, 14, 14, 14, 14, 14, 14, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11],
      [6, 6, 25, 25, 25, 24, 23, 23, 23, 23, 23, 20, 20, 20, 20, 20, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17],
      [6, 6, 30, 30, 30, 29, 28, 28, 28, 28, 28, 27, 27, 27, 27, 27, 27, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26],
      [6, 6, 38, 38, 38, 37, 36, 36, 36, 36, 36, 35, 35, 35, 35, 35, 35, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34],
      [6, 6, 46, 46, 46, 45, 44, 44, 44, 44, 44, 43, 43, 43, 43, 43, 43, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42],
      [6, 6, 54, 54, 54, 53, 52, 52, 52, 52, 52, 51, 51, 51, 51, 51, 51, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50]
    ]
  | 1 =>
    [
      [0, 0, 3, 3, 2, 1, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
      [0, 0, 6, 6, 5, 4, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
      [0, 0, 9, 9, 8, 7, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11],
      [0, 0, 13, 13, 12, 11, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17],
      [0, 0, 22, 22, 21, 20, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26],
      [0, 0, 33, 33, 32, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34],
      [0, 0, 41, 41, 40, 39, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42],
      [0, 0, 49, 49, 48, 47, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50]
    ]
  | _ =>
    [
      [0, 0, 3, 2, 1, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7],
      [0, 0, 6, 5, 4, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
      [0, 0, 9, 8, 7, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11],
      [0, 0, 13, 12, 11, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17],
      [0, 0, 22, 21, 20, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26],
      [0, 0, 33, 32, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34],
      [0, 0, 41, 40, 39, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42],
      [0, 0, 49, 48, 47, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50]
    ]

/-- Hoisted decl 1/4: all `b = false` front rates via `partialArr` + `univMenuAll`. -/
theorem front_ok : CheckFrontFast.checkFrontLoad 31 capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad 31 Wave.cap31 Contacts.Sieve.Small.FirstBooks.Q31.u
      Contacts.Sieve.Small.FirstBooks.Q31.d cellDataOf endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad 31 cellDataOf endpointsList = true := by
  decide +kernel

private def checkDispatch : Bool :=
  (List.finRange 3).all fun k =>
    (List.range 8).all fun ei =>
      let e := endpointsList.getD ei 0
      (List.range 36).all fun j =>
        let s := ((slotOfEJ k).getD ei []).getD j 0
        let entry := slotTable.getD s (0, 0, 0)
        decide (s < 55) &&
        decide (entry.1 = (cellDataOf k).firstRate e j false) &&
        decide (entry.2.1 = min (6 - k.val - j) 2) &&
        decide (entry.2.2 = ((cellDataOf k).rates e j false).fronts) &&
        (!(decide (5 - k.val ≤ j)) ||
          (List.range 7).all fun z =>
            decide ((upperRef 31 ((cellDataOf k).firstRate e j true) (6 - k.val - j) true (fun _ => 0)).getD z 0 ≤
              FirstCover.Rank.Packed.Raw.read ((cellDataOf k).rates e j true).fronts 225 z))

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    CheckConcreteFast.checkConcreteLoad 31 cellDataOf earlyOf middleOf endpointsList &&
      checkDispatch = true := by
  decide +kernel

private theorem slot_bound (s : Nat) (hs : s < 55) (z : Nat) (hz : z < 7) :
    let entry := slotTable.getD s (0, 0, 0)
    ((sieveRef 31 entry.1 Contacts.Sieve.Small.FirstBooks.Q31.K).getD entry.2.1 []).getD z 0 ≤
      FirstCover.Rank.Packed.Raw.read entry.2.2 225 z := by
  interval_cases s
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 32 _ _ (by decide) 0 2 (fronts.getD 57 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 33 _ _ (by decide) 1 0 (fronts.getD 61 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 33 _ _ (by decide) 2 1 (fronts.getD 59 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 33 _ _ (by decide) 3 2 (fronts.getD 58 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 34 _ _ (by decide) 4 0 (fronts.getD 65 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 34 _ _ (by decide) 5 1 (fronts.getD 64 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 34 _ _ (by decide) 6 2 (fronts.getD 0 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 35 _ _ (by decide) 7 0 (fronts.getD 10 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 35 _ _ (by decide) 8 1 (fronts.getD 67 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 35 _ _ (by decide) 9 2 (fronts.getD 66 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 36 _ _ (by decide) 10 0 (fronts.getD 7 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 37 _ _ (by decide) 11 0 (fronts.getD 4 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 37 _ _ (by decide) 12 1 (fronts.getD 2 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 37 _ _ (by decide) 13 2 (fronts.getD 1 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 38 _ _ (by decide) 14 0 (fronts.getD 13 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 38 _ _ (by decide) 15 1 (fronts.getD 12 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 38 _ _ (by decide) 16 2 (fronts.getD 11 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 39 _ _ (by decide) 17 0 (fronts.getD 17 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 39 _ _ (by decide) 18 1 (fronts.getD 16 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 39 _ _ (by decide) 19 2 (fronts.getD 15 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 40 _ _ (by decide) 20 0 (fronts.getD 23 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 40 _ _ (by decide) 21 1 (fronts.getD 69 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 40 _ _ (by decide) 22 2 (fronts.getD 68 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 41 _ _ (by decide) 23 0 (fronts.getD 21 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 41 _ _ (by decide) 24 1 (fronts.getD 20 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 41 _ _ (by decide) 25 2 (fronts.getD 19 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 42 _ _ (by decide) 26 0 (fronts.getD 32 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 43 _ _ (by decide) 27 0 (fronts.getD 29 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 44 _ _ (by decide) 28 0 (fronts.getD 27 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 44 _ _ (by decide) 29 1 (fronts.getD 26 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 44 _ _ (by decide) 30 2 (fronts.getD 25 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 45 _ _ (by decide) 31 0 (fronts.getD 72 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 45 _ _ (by decide) 32 1 (fronts.getD 71 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 45 _ _ (by decide) 33 2 (fronts.getD 70 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 47 _ _ (by decide) 34 0 (fronts.getD 40 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 48 _ _ (by decide) 35 0 (fronts.getD 37 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 49 _ _ (by decide) 36 0 (fronts.getD 35 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 49 _ _ (by decide) 37 1 (fronts.getD 34 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 49 _ _ (by decide) 38 2 (fronts.getD 33 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 52 _ _ (by decide) 39 0 (fronts.getD 76 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 52 _ _ (by decide) 40 1 (fronts.getD 75 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 52 _ _ (by decide) 41 2 (fronts.getD 74 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 54 _ _ (by decide) 42 0 (fronts.getD 48 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 55 _ _ (by decide) 43 0 (fronts.getD 45 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 56 _ _ (by decide) 44 0 (fronts.getD 43 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 56 _ _ (by decide) 45 1 (fronts.getD 42 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 56 _ _ (by decide) 46 2 (fronts.getD 41 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 65 _ _ (by decide) 47 0 (fronts.getD 80 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 65 _ _ (by decide) 48 1 (fronts.getD 79 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 65 _ _ (by decide) 49 2 (fronts.getD 78 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 67 _ _ (by decide) 50 0 (fronts.getD 56 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 68 _ _ (by decide) 51 0 (fronts.getD 53 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 69 _ _ (by decide) 52 0 (fronts.getD 51 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 69 _ _ (by decide) 53 1 (fronts.getD 50 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 31 capsQ slotSplits rateSpecs front_ok 69 _ _ (by decide) 54 2 (fronts.getD 49 0) (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q31.K caps_K z hz

private theorem endpoints_mem (k : Fin 3) (e : ℕ)
    (he : e ∈ MiddleBand.endpoints false (fourth k 31)) : e ∈ endpointsList := by
  have h : e ∈ ({1, 2, 3, 5, 8, 13, 20, 33} : Finset ℕ) := by
    have hEq : MiddleBand.endpoints false (fourth k 31) = ({1, 2, 3, 5, 8, 13, 20, 33} : Finset ℕ) := by
      fin_cases k <;> decide +kernel
    rwa [hEq] at he
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k 31 Wave.cap31 Contacts.Sieve.Small.FirstBooks.Q31.u
      Contacts.Sieve.Small.FirstBooks.Q31.d (earlyOf k) (middleOf k) := by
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
  change (upperRef 31 ((cellDataOf k).firstRate endpointsList[ei] j b) (6 - k.val - j) b
    Contacts.Sieve.Small.FirstBooks.Q31.K).getD i.val 0 ≤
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
    W k 31 * ((∑ j ∈ range 26, prob 31 (fun a r =>
      deepAt j k 31 a r ∧ MiddleBand.allowed (MiddleBand.physical k 31) a r)) +
        spillS (Event.width k) 31) ≤ firstPrice k 31 :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k 31 * (∑ j ∈ Ico 26 36, prob 31 (fun a r =>
      deepAt j k 31 a r ∧ MiddleBand.allowed (MiddleBand.physical k 31) a r)) ≤
      midPrice k 31 :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load31
