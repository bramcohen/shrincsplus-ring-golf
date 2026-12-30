# Audit of HeavyLean2752.md (worker 20)

Sources only. Note and Lean read at the tip 09e0a409c8 of bramcohen/astra-w20-heavy. Lean: HeavySplit, HeavyBaskets, HeavyFinalRound, HeavyFinalPrune, HeavyFinalLoss, HeavyFinalProfiles, HeavyFinalCheck, HeavyMiddleFold (suffix 2752), plus Uniform2752LargeDateCaps, Uniform2752LargePortTotals and Uniform2752LargeRetained on the same tree. No Lean build was run. No sorry, axiom, admit or native_decide text in src/Heavy*.lean.

## 0. Verdict

The design is consistent with the installed tables and with the shared lemmas already on the branch. The installed dateCap table sums to exactly 114,961,936, date by date equal to dateTicks, so there is no slack and H3 has to meet every one of the 408 cells. The eight shared modules state what steps 1 to 4 of the note describe. What I could not do is the exact replay of the 408 cells: the existing replay script did not finish inside my 10-minute command limit. So "H3 reproduces 114,961,936 exactly" is confirmed here only at the level of the installed table and its totals, not cell by cell from first principles.

## 1. The total 114,961,936

Read from Uniform2752LargeDateCaps.lean: 24 lists of 17 entries (8 dates × 3 widths, loads 29 to 45), 408 cells. Summed outside Lean:

- per date 36 to 43: 39501586, 20972593, 11118340, 8579399, 16184995, 8411261, 5758921, 4434841;
- total 114961936.

These equal dateTicks (Uniform2752LargePortTotals 61: 39501534+52, 20972542+51, 11118289+51, 8579348+51, 16184995, 8411261, 5758921, 4434841). In Lean, perDate (LargeDateCaps) proves each date's sum equals dateTicks and dateTotal (LargePortTotals 66) proves the eight sum to 114961936, both by decide +kernel; finalCap and dateBounds carry pointwise cell bounds to the total. So the installed total is exact and a single cell missed by one tick breaks finalDate. MATCHES "no independent aggregate slack is available". The date-37 total 20,972,593 quoted in FinalDate2752.md also matches.

## 2. Targets and counts

- heavy_of_retained (Uniform2752LargeRetained 20) has binders sweepRetained, firstRetained, middleRetained, finalDate. The last two are H2m and H3. MATCHES.
- finalDate is: for live k i with i+1 < 46 and j in Ico 36 44, W k (i+1) · prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j.
- HeavySplit2752.live_grid (40): the side conditions are equivalent to i ∈ Ico 28 45, that is 29 ≤ q ≤ 45. final_iff (48): finalDate is equivalent to the statement over k : Fin 3, u : Fin 17, t : Fin 8. So 3·17 = 51 loads and 51·8 = 408 comparisons; 408·9 = 3672 products. MATCHES.
- A search of src for modules named FinalDate or RetainedContact finds only doc comments. MATCHES the note.

## 3. Steps 1 to 4 against the shared modules

1. Physical split. HeavySplit2752.late_exact (21): for j ≥ 36, W k q · prob q (deepAt j k q) = outerWeight k q · Σ_m piece k q j m, an equality, so the residual has vanished. HeavyBaskets2752.weighted_occurrence (21), fourth_heavy (49, dates 36 to 39, piece by piece for m < 8) and close_heavy (34, dates 40 to 43, on the whole probability, not on pieces). MATCHES "at 40 to 43 compare the sum, never individual physical pieces".
2. Finite layers. HeavyFinalRound2752: round_diff (the difference of two ceilings is at most the linear part plus one), Edge with weight 5 when pending, edge_diff (plus 5), source_diff. HeavyFinalPrune2752: deficit, discard (full minus kept = previous deficit + newly discarded), layer (bound g·z + C, and 0 when z = 0, using positive source weights), propagate (induction over T layers). MATCHES, including "no C is charged" at zero difference.
3. Terminal pairing. HeavyFinalProfiles2752.two (48) and width (61): at most two profiles fit a state. HeavyFinalLoss2752: census_loss (factor 2), price_loss and charge (extra term 2·E·top). HeavyFinalCheck2752: bucket d = min 8 (d − 3), so degrees 3 to 10 get their own group and all degrees ≥ 11 share the ninth; Bill with num, den, ticks; valid is 0 < den and num ≤ ticks·den; verify checks validity of nine bills and that the ticks sum to at most cap; sound, regroup and close. MATCHES "check N ≤ bD, sum b ≤ dateCap" and "lower bounds on ceilings are unnecessary": only upper certificates appear.
4. H2m. HeavyMiddleFold2752: push is (V X, Z X + V Y), pull is (X g, X h + Y g), pair s t = V·h + Z·g, step and fold prove the invariant, guard_value and bracket. MATCHES the stated recurrences exactly. The width 32 load 29 saving and the 21242 spill are not in these modules; not checked.

These are abstract lemmas over arbitrary finite index types. No module instantiates them at the physical histories or produces the 3672 operands. The note says the same (its size estimate is a plan, not a measurement).

## 4. The cell replay was attempted and did not finish

docs/reduction/scripts/heavy_review.py is described as an independent FinalDate price calculation, and HeavyReview2752.md reports that all 408 cells match. I read the script and its C++ helper (stdin and stdout only), extracted them with the four Lean sources they parse into a scratch tree, and ran it with python3 -I -B. It produced no output in 570 seconds and was stopped by the timeout. I cannot run longer than that here. So I have not reproduced the per-cell ceilings.

## 5. Observation

The note's time estimate (1 to 10 ms per product, 4 to 40 kernel seconds) is explicitly an assumption. Given that the Python replay of the same quantities exceeds ten minutes before printing anything, the operand generation is likely the real cost, as the note itself says.

## Not checked

- Lean build, axiom report, time and memory.
- The 408 cells against the nine ceilings (replay did not finish).
- Proof bodies of the Heavy modules.
- FinalDate2752.md, RetainedContact2752.md, HeavyReview2752.md, DeepFinal.md.
- Forest.Physical.partition, InteriorFold.occurrence_eq, Close.aggregate44, Fourth.aggregate40.
- H2m numbers (9256927, 21242, LargePortExit's saving).
