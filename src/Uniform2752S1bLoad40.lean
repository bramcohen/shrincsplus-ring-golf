import Uniform2752S1bLoad40Data

/-! `C5+.2` load-slab verification for `q = 40` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load40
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
    (41, [(0, 2)], [(0, 2, front81)]),
    (42, [(1, 0), (2, 1), (3, 2)], [(1, 0, front84), (2, 1, front82), (3, 2, front57)]),
    (43, [(4, 0), (5, 1), (6, 2)], [(4, 0, front60), (5, 1, front58), (6, 2, front0)]),
    (44, [(7, 0), (8, 1), (9, 2)], [(7, 0, front10), (8, 1, front63), (9, 2, front62)]),
    (45, [(10, 0), (11, 1), (12, 2)], [(10, 0, front7), (11, 1, front65), (12, 2, front64)]),
    (46, [(13, 0), (14, 1), (15, 2)], [(13, 0, front4), (14, 1, front2), (15, 2, front1)]),
    (47, [(16, 0), (17, 1), (18, 2)], [(16, 0, front13), (17, 1, front12), (18, 2, front11)]),
    (48, [(19, 0), (20, 1), (21, 2)], [(19, 0, front17), (20, 1, front16), (21, 2, front15)]),
    (49, [(22, 0), (23, 1), (24, 2)], [(22, 0, front23), (23, 1, front87), (24, 2, front86)]),
    (50, [(25, 0), (26, 1), (27, 2)], [(25, 0, front21), (26, 1, front20), (27, 2, front19)]),
    (51, [(28, 0)], [(28, 0, front32)]),
    (52, [(29, 0)], [(29, 0, front29)]),
    (53, [(30, 0), (31, 1), (32, 2)], [(30, 0, front27), (31, 1, front26), (32, 2, front25)]),
    (54, [(33, 0), (34, 1), (35, 2)], [(33, 0, front90), (34, 1, front89), (35, 2, front88)]),
    (55, [(36, 0), (37, 1), (38, 2)], [(36, 0, front68), (37, 1, front67), (38, 2, front66)]),
    (56, [(39, 0)], [(39, 0, front40)]),
    (57, [(40, 0)], [(40, 0, front37)]),
    (58, [(41, 0), (42, 1), (43, 2)], [(41, 0, front35), (42, 1, front34), (43, 2, front33)]),
    (61, [(44, 0), (45, 1), (46, 2)], [(44, 0, front93), (45, 1, front92), (46, 2, front91)]),
    (62, [(47, 0), (48, 1), (49, 2)], [(47, 0, front73), (48, 1, front72), (49, 2, front71)]),
    (63, [(50, 0)], [(50, 0, front48)]),
    (64, [(51, 0)], [(51, 0, front45)]),
    (65, [(52, 0), (53, 1), (54, 2)], [(52, 0, front43), (53, 1, front42), (54, 2, front41)]),
    (74, [(55, 0), (56, 1), (57, 2)], [(55, 0, front96), (56, 1, front95), (57, 2, front94)]),
    (75, [(58, 0), (59, 1), (60, 2)], [(58, 0, front78), (59, 1, front77), (60, 2, front76)]),
    (76, [(61, 0)], [(61, 0, front56)]),
    (77, [(62, 0)], [(62, 0, front53)]),
    (78, [(63, 0), (64, 1), (65, 2)], [(63, 0, front51), (64, 1, front50), (65, 2, front49)])
  ]

private def slotTable : List (Nat × Nat × Nat) :=
  [
    (41, 2, front81),
    (42, 0, front84),
    (42, 1, front82),
    (42, 2, front57),
    (43, 0, front60),
    (43, 1, front58),
    (43, 2, front0),
    (44, 0, front10),
    (44, 1, front63),
    (44, 2, front62),
    (45, 0, front7),
    (45, 1, front65),
    (45, 2, front64),
    (46, 0, front4),
    (46, 1, front2),
    (46, 2, front1),
    (47, 0, front13),
    (47, 1, front12),
    (47, 2, front11),
    (48, 0, front17),
    (48, 1, front16),
    (48, 2, front15),
    (49, 0, front23),
    (49, 1, front87),
    (49, 2, front86),
    (50, 0, front21),
    (50, 1, front20),
    (50, 2, front19),
    (51, 0, front32),
    (52, 0, front29),
    (53, 0, front27),
    (53, 1, front26),
    (53, 2, front25),
    (54, 0, front90),
    (54, 1, front89),
    (54, 2, front88),
    (55, 0, front68),
    (55, 1, front67),
    (55, 2, front66),
    (56, 0, front40),
    (57, 0, front37),
    (58, 0, front35),
    (58, 1, front34),
    (58, 2, front33),
    (61, 0, front93),
    (61, 1, front92),
    (61, 2, front91),
    (62, 0, front73),
    (62, 1, front72),
    (62, 2, front71),
    (63, 0, front48),
    (64, 0, front45),
    (65, 0, front43),
    (65, 1, front42),
    (65, 2, front41),
    (74, 0, front96),
    (74, 1, front95),
    (74, 2, front94),
    (75, 0, front78),
    (75, 1, front77),
    (75, 2, front76),
    (76, 0, front56),
    (77, 0, front53),
    (78, 0, front51),
    (78, 1, front50),
    (78, 2, front49)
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
theorem front_ok : CheckFrontFast.checkFrontLoad 40 capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad 40 Wave.cap40 Contacts.Sieve.Small.FirstBooks.Q40.u
      Contacts.Sieve.Small.FirstBooks.Q40.d cellDataOf endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad 40 cellDataOf endpointsList = true := by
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
            decide ((upperRef 40 ((cellDataOf k).firstRate e j true) (6 - k.val - j) true (fun _ => 0)).getD z 0 ≤
              FirstCover.Rank.Packed.Raw.read ((cellDataOf k).rates e j true).fronts 225 z))

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    CheckConcreteFast.checkConcreteLoad 40 cellDataOf earlyOf middleOf endpointsList &&
      checkDispatch = true := by
  decide +kernel

private theorem slot_bound (s : Nat) (hs : s < 66) (z : Nat) (hz : z < 7) :
    let entry := slotTable.getD s (0, 0, 0)
    ((sieveRef 40 entry.1 Contacts.Sieve.Small.FirstBooks.Q40.K).getD entry.2.1 []).getD z 0 ≤
      FirstCover.Rank.Packed.Raw.read entry.2.2 225 z := by
  interval_cases s
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 41 _ _ (by decide) 0 2 front81 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 42 _ _ (by decide) 1 0 front84 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 42 _ _ (by decide) 2 1 front82 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 42 _ _ (by decide) 3 2 front57 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 43 _ _ (by decide) 4 0 front60 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 43 _ _ (by decide) 5 1 front58 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 43 _ _ (by decide) 6 2 front0 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 44 _ _ (by decide) 7 0 front10 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 44 _ _ (by decide) 8 1 front63 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 44 _ _ (by decide) 9 2 front62 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 45 _ _ (by decide) 10 0 front7 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 45 _ _ (by decide) 11 1 front65 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 45 _ _ (by decide) 12 2 front64 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 46 _ _ (by decide) 13 0 front4 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 46 _ _ (by decide) 14 1 front2 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 46 _ _ (by decide) 15 2 front1 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 47 _ _ (by decide) 16 0 front13 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 47 _ _ (by decide) 17 1 front12 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 47 _ _ (by decide) 18 2 front11 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 48 _ _ (by decide) 19 0 front17 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 48 _ _ (by decide) 20 1 front16 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 48 _ _ (by decide) 21 2 front15 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 49 _ _ (by decide) 22 0 front23 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 49 _ _ (by decide) 23 1 front87 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 49 _ _ (by decide) 24 2 front86 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 50 _ _ (by decide) 25 0 front21 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 50 _ _ (by decide) 26 1 front20 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 50 _ _ (by decide) 27 2 front19 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 51 _ _ (by decide) 28 0 front32 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 52 _ _ (by decide) 29 0 front29 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 53 _ _ (by decide) 30 0 front27 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 53 _ _ (by decide) 31 1 front26 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 53 _ _ (by decide) 32 2 front25 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 54 _ _ (by decide) 33 0 front90 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 54 _ _ (by decide) 34 1 front89 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 54 _ _ (by decide) 35 2 front88 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 55 _ _ (by decide) 36 0 front68 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 55 _ _ (by decide) 37 1 front67 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 55 _ _ (by decide) 38 2 front66 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 56 _ _ (by decide) 39 0 front40 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 57 _ _ (by decide) 40 0 front37 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 58 _ _ (by decide) 41 0 front35 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 58 _ _ (by decide) 42 1 front34 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 58 _ _ (by decide) 43 2 front33 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 61 _ _ (by decide) 44 0 front93 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 61 _ _ (by decide) 45 1 front92 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 61 _ _ (by decide) 46 2 front91 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 62 _ _ (by decide) 47 0 front73 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 62 _ _ (by decide) 48 1 front72 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 62 _ _ (by decide) 49 2 front71 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 63 _ _ (by decide) 50 0 front48 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 64 _ _ (by decide) 51 0 front45 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 65 _ _ (by decide) 52 0 front43 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 65 _ _ (by decide) 53 1 front42 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 65 _ _ (by decide) 54 2 front41 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 74 _ _ (by decide) 55 0 front96 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 74 _ _ (by decide) 56 1 front95 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 74 _ _ (by decide) 57 2 front94 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 75 _ _ (by decide) 58 0 front78 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 75 _ _ (by decide) 59 1 front77 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 75 _ _ (by decide) 60 2 front76 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 76 _ _ (by decide) 61 0 front56 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 77 _ _ (by decide) 62 0 front53 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 78 _ _ (by decide) 63 0 front51 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 78 _ _ (by decide) 64 1 front50 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz
  · exact CheckFrontFast.rate_slot_bound_fast 40 capsQ slotSplits rateSpecs front_ok 78 _ _ (by decide) 65 2 front49 (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q40.K caps_K z hz

private theorem endpoints_mem (k : Fin 3) (e : ℕ)
    (he : e ∈ MiddleBand.endpoints false (fourth k 40)) : e ∈ endpointsList := by
  have h : e ∈ ({1, 2, 3, 5, 8, 13, 20, 33} : Finset ℕ) := by
    have hEq : MiddleBand.endpoints false (fourth k 40) = ({1, 2, 3, 5, 8, 13, 20, 33} : Finset ℕ) := by
      fin_cases k <;> decide +kernel
    rwa [hEq] at he
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k 40 Wave.cap40 Contacts.Sieve.Small.FirstBooks.Q40.u
      Contacts.Sieve.Small.FirstBooks.Q40.d (earlyOf k) (middleOf k) := by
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
  change (upperRef 40 ((cellDataOf k).firstRate endpointsList[ei] j b) (6 - k.val - j) b
    Contacts.Sieve.Small.FirstBooks.Q40.K).getD i.val 0 ≤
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
    W k 40 * ((∑ j ∈ range 26, prob 40 (fun a r =>
      deepAt j k 40 a r ∧ MiddleBand.allowed (MiddleBand.physical k 40) a r)) +
        spillS (Event.width k) 40) ≤ firstPrice k 40 :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k 40 * (∑ j ∈ Ico 26 36, prob 40 (fun a r =>
      deepAt j k 40 a r ∧ MiddleBand.allowed (MiddleBand.physical k 40) a r)) ≤
      midPrice k 40 :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load40
