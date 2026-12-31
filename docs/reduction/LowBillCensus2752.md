# Retained, joint and late bill proof census

661 steps at main 9b5586cc3 with SourceFinalCheck2752 at 275c88ebb
and Uniform2752InteriorParamMenu at 5efba78c4.

Stages 0 through 6 have 26, 41, 179, 86, 1, 65, 263 steps respectively.
Risk counts are 363 low, 252 medium and 46 high.

Stage 5 records written implications even where their inputs are open.
Stage 6 follows the main proof inventory in LeanRemaining2752 and the
main sources. There was no new validation run. Each comparison is a
direct computational obligation, with the shared soundness argument
counted separately. The individual walk rows use the equivalent
unpacked check. The interior numbers use InteriorJointClosure2752 §4.4.
All 75 interior cells must use the same kernel as the physical checks.
The single-rate condition at 6.2.2.1 remains provisional. None of these
three bills requires an independent second trial. The gate rows report
local contributions to the global gates, not separate global budgets.

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---|---|---|---|
| 6 | Supply retain, joint and late to images2752_low_bill_of_bands | 1.2 | 5 | astra-w17 | med | M |
| 6.1 | retain via retain_of_numerators at F=1136 gives ∑ retainedAt ≤ 1136.123 | 6 | 5 | astra-w17 | med | M |
| 6.1.1 | retainOfCommon consumes CommonPairRows and dutyPrice at the installed grid | 6.1 | 5 | astra-w17 | low | S |
| 6.1.1.1 | Uniform2752RetainAssembly.retainOfCommon | 6.1.1 | 6 | astra-w17 | low | S |
| 6.1.1.2 | CommonPairRows follows by applying direct_budget to 6.1.2 | 6.1.1 | 5 | astra-w17 | low | S |
| 6.1.1.2.1 | directLimit divides pairTicks·2^512 down by 10^6 so direct_budget by Nat.div_mul_le_self | 6.1.1.2 | 5 | astra-w17 | low | S |
| 6.1.1.3 | source_walk gives dutyPrice ≤ 117578906/10^6 | 6.1.1 | 5 | astra-w17 | low | S |
| 6.1.1.3.1 | WidthRows via FixedUnit.receipts on bound 6.1.3 and pay first_budget | 6.1.1.3 | 5 | astra-w17 | low | S |
| 6.1.1.3.1.1 | first_budget by floor division of widthTicks times the population denominator | 6.1.1.3.1 | 5 | astra-w17 | low | S |
| 6.1.1.3.1.2 | FixedUnit.total_eq identifies the rational cost after cancelling the positive population unit | 6.1.1.3.1 | 5 | astra-w17 | low | S |
| 6.1.1.3.1.2.1 | positive_unit for every installed width and load by positivity of its factors | 6.1.1.3.1.2 | 5 | astra-w17 | low | S |
| 6.1.1.3.2 | source_joined sums the three widths at sourceCuts for q≥6 | 6.1.1.3 | 5 | astra-w17 | low | S |
| 6.1.1.3.2.1 | joined_eq_sum at settingsAt up to load 19 | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.2 | Sources.joined_large and flightUpper give eight subtotals for larger loads via entire | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.2.1 | Capped.validated supplies Correct grid | 6.1.1.3.2.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.2.2 | flightUpper uses the Check and ready proofs of 6.1.1.3.2.3–4 | 6.1.1.3.2.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.2.3 | entire bounds the measured cost by the eight subtotals | 6.1.1.3.2.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3 | Reuse.check_grid verifies the cuts | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1 | check_of_links applies tests_all for every requested stage | 6.1.1.3.2.3 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.1 | la identifies grid.a with Cube16B1.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.2 | lb identifies grid.b with Cube32B1.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.3 | lc identifies grid.c with Cube64B1.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.4 | lm identifies grid.m with Cube16B7.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.5 | curve_cube and LeanBridge.stage dispatch early widths and shared late book | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.6 | seed_bound for q≤28 and u in {16,32,64} | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4 | Reuse.ready_grid supplies grid readiness | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4.1 | ready_of_links uses the same la, lb, lc, lm identities at 6.1.1.3.2.3.1 | 6.1.1.3.2.4 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4.2 | mass_lt_all bounds every saved mass from cubes and seed | 6.1.1.3.2.4 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4.3 | tests_all and reflexivity produce Stream.Saved | 6.1.1.3.2.4 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4.4 | column_lt controls each gross column of the eligible state | 6.1.1.3.2.4 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4.5 | fromSaved combines the column bounds and the saved stream | 6.1.1.3.2.4 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.5 | glue combines structural subtotal bound and three width bounds | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.6 | joinedBound gives measured t ≤ joined t | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.7 | RetainRefinedCaps2752.ticks sums widthTicks by reduction at q≥6 | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.3 | paidThree, paidFourOnce and FiveCandidate.paidFive cover q=3,4,5 | 6.1.1.3 | 6 | astra-w17 | low | S |
| 6.1.1.3.3.1 | paidThree at q=3 gives measured 2 ≤ 350957700/10^9 | 6.1.1.3.3 | 6 | astra-w17 | low | S |
| 6.1.1.3.3.2 | paidFourOnce at q=4 gives measured 3 ≤ 54626071/10^9 | 6.1.1.3.3 | 6 | astra-w17 | low | S |
| 6.1.1.3.3.3 | FiveCandidate.paidFive at q=5 gives measured 4 ≤ 976935797/10^9 | 6.1.1.3.3 | 6 | astra-w17 | low | S |
| 6.1.1.3.4 | q≤2 has zero forward rate and refinedSum fits the duty budget by finite arithmetic | 6.1.1.3 | 5 | astra-w17 | low | S |
| 6.1.1.3.5 | measuredBound supplies the measured sum bound for dutyPrice | 6.1.1.3 | 6 | astra-w17 | low | S |
| 6.1.2 | DirectNumerators for t=q−1 from final_sound.1 and 6.1.4 | 6.1 | 3 | astra-w17 | med | M |
| 6.1.2.1 | direct_checked turns DirectChecks into commonPairRow ≤ directLimit/2^512 | 6.1.2 | 5 | astra-w17 | low | S |
| 6.1.2.1.1 | Substitute packedNat_eq, jointNat_eq and pooledNat_eq in PackedChecks | 6.1.2.1 | 5 | astra-w17 | low | S |
| 6.1.2.1.1.1 | SourceCertificate.certificate_iff extracts PackedChecks by List.all and Boolean conjunction | 6.1.2.1.1 | 5 | astra-w17 | low | S |
| 6.1.2.1.2 | sourceRow_le bounds commonPairRow via the upper prefix and terminal ranks | 6.1.2.1 | 5 | astra-w17 | low | S |
| 6.1.2.1.2.1 | upper applies at 3≤q | 6.1.2.1.2 | 5 | astra-w17 | low | S |
| 6.1.2.1.2.2 | ledger uses allRanks, HistU16B8N1.checked and positive scale 2^500 | 6.1.2.1.2 | 5 | astra-w17 | low | S |
| 6.1.2.1.2.3 | commonPrefix_mono uses terminalNat_eq on sound nonzero starts and zero otherwise | 6.1.2.1.2 | 5 | astra-w17 | low | S |
| 6.1.2.1.3 | direct_eq combines the three widths using source_sum and combine_three | 6.1.2.1 | 5 | astra-w17 | low | S |
| 6.1.2.1.4 | directDen_pos by widthDen and three positive root units | 6.1.2.1 | 5 | astra-w17 | low | S |
| 6.1.2.2 | All active direct conjuncts of finalRow by load | 6.1.2 | 3 | astra-w17 | med | S |
| 6.1.2.2.1 | q=3 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.2 | q=4 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.3 | q=5 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.4 | q=6 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.5 | q=7 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.6 | q=8 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.7 | q=9 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.8 | q=10 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.9 | q=11 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.10 | q=12 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.11 | q=13 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.12 | q=14 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.13 | q=15 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.14 | q=16 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.15 | q=17 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.16 | q=18 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.17 | q=19 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.18 | q=20 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.19 | q=21 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.20 | q=22 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.21 | q=23 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.22 | q=24 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.23 | q=25 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.24 | q=26 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.25 | q=27 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.26 | q=28 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.3 | WalkNumerators for t=q−1 from final_sound.2 and 6.1.4 | 6.1 | 3 | astra-w17 | med | M |
| 6.1.3.1 | walk_checked converts WalkChecks to FixedUnit.total ≤ firstLimit | 6.1.3 | 5 | astra-w17 | low | S |
| 6.1.3.1.1 | checkWidths_iff and certificate_iff unpack three checks at each active load | 6.1.3.1 | 5 | astra-w17 | low | S |
| 6.1.3.1.1.1 | Extract each width by the protected weights in the triple check | 6.1.3.1.1 | 5 | astra-w17 | low | S |
| 6.1.3.1.1.1.1 | separateWalk_eq follows by unionScore_eq and expansion of the three protected weights | 6.1.3.1.1.1 | 5 | astra-w17 | low | S |
| 6.1.3.1.2 | FixedUnit.content_score identifies each scoreContent with its total | 6.1.3.1 | 5 | astra-w17 | low | S |
| 6.1.3.2 | All active finalWidths conjuncts by load and width | 6.1.3 | 3 | astra-w17 | med | S |
| 6.1.3.2.1 | q=6, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.2 | q=6, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.3 | q=6, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.4 | q=7, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.5 | q=7, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.6 | q=7, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.7 | q=8, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.8 | q=8, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.9 | q=8, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.10 | q=9, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.11 | q=9, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.12 | q=9, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.13 | q=10, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.14 | q=10, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.15 | q=10, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.16 | q=11, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.17 | q=11, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.18 | q=11, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.19 | q=12, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.20 | q=12, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.21 | q=12, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.22 | q=13, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.23 | q=13, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.24 | q=13, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.25 | q=14, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.26 | q=14, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.27 | q=14, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.28 | q=15, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.29 | q=15, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.30 | q=15, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.31 | q=16, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.32 | q=16, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.33 | q=16, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.34 | q=17, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.35 | q=17, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.36 | q=17, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.37 | q=18, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.38 | q=18, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.39 | q=18, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.40 | q=19, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.41 | q=19, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.42 | q=19, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.43 | q=20, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.44 | q=20, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.45 | q=20, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.46 | q=21, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.47 | q=21, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.48 | q=21, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.49 | q=22, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.50 | q=22, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.51 | q=22, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.52 | q=23, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.53 | q=23, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.54 | q=23, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.55 | q=24, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.56 | q=24, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.57 | q=24, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.58 | q=25, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.59 | q=25, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.60 | q=25, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.61 | q=26, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.62 | q=26, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.63 | q=26, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.64 | q=27, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.65 | q=27, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.66 | q=27, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.67 | q=28, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.68 | q=28, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.69 | q=28, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.4 | final_sound transports the two sets of comparisons 6.1.2.2 and 6.1.3.2 to numeratorCertificate | 6.1 | 5 | astra-w17 | low | S |
| 6.1.4.1 | h of final_sound is finalCertificate=true by List.all over 28 rows | 6.1.4 | 5 | astra-w17 | low | S |
| 6.1.4.1.1 | q<3 skips both tests and q=3 through 5 skips the width test by reduction | 6.1.4.1 | 5 | astra-w17 | low | S |
| 6.1.4.2 | Transport by rewriting the following equalities in order | 6.1.4 | 5 | astra-w17 | low | S |
| 6.1.4.2.1 | final_eq rewrites the certificate to scanCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.2 | scan_eq rewrites the certificate to selectedCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.3 | selected_eq rewrites the certificate to zeroPeakCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.4 | zeroPeak_eq rewrites the certificate to sliceCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.5 | slice_eq rewrites the certificate to wordCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.6 | word_eq rewrites the certificate to quickCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.7 | quick_eq rewrites the certificate to adaptiveCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.8 | adaptiveCertificate_eq rewrites the certificate to centralCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.9 | central_eq rewrites the certificate to fusedCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.10 | fused_eq rewrites the certificate to reducedCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.11 | reduced_eq rewrites the certificate to numeratorCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.2 | joint gives 2^20·totalCost exactRows ≤ 2530580843 via ticketJoint at 4271/2 | 6 | 3 | astra-w17 | med | L |
| 6.2.1 | ticketJoint reduces to checks 6.2.2 and price 6.2.3 at the same kernel | 6.2 | 5 | astra-w17 | low | S |
| 6.2.1.1 | integrated specializes unroundedJoint to the physical ticket source | 6.2.1 | 5 | astra-w17 | low | S |
| 6.2.1.1.1 | unroundedPair sums SourceCheck.bound across cases selected with S.covers on the event | 6.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.1 | Uniform2752InteriorJointPaths.Family.cover gives the simultaneous path cover from family fields | 6.2.1.1.1 | 6 | astra-w17 | low | S |
| 6.2.1.1.1.2 | ParamSource.tapeFacts supplies the actual first failure date, first book and slot facts | 6.2.1.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.2.1 | firstLimit gives triple lower date 5−k from minimality | 6.2.1.1.1.2 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.2.2 | bookFirst combines large arcs with clipped legal small tuples | 6.2.1.1.1.2 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.2.3 | bookSlotFacts uses completeAtLoad for the late tariff keys | 6.2.1.1.1.2 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.2.3.1 | completeEverywhere by distinct base-five keys under bounded splitting | 6.2.1.1.1.2.3 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.3 | fromTickets fixes near placement and any compulsory arrival from the least occupying helper | 6.2.1.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.3.1 | actualLabels obtains term-indexed witnesses without assuming at most four sites | 6.2.1.1.1.3 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.3.2 | Classify first oriented turn into direct, outer, entry or arrival by finite frame cases | 6.2.1.1.1.3 | 5 | astra-w17 | low | S |
| 6.2.1.1.2 | exactTotal adds spill to the once-scaled selected sum | 6.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.1.2.1 | spill_ceil_sum gives 3752528 ticks | 6.2.1.1.2 | 6 | astra-w17 | low | S |
| 6.2.1.1.2.2 | (4271·2^19−3752528)·256 = 572283269120 | 6.2.1.1.2 | 5 | astra-w17 | low | S |
| 6.2.1.2 | SourceCheck.bound derives each averaged fibre bound via Certificate | 6.2.1 | 5 | astra-w17 | low | S |
| 6.2.1.2.1 | sourceSlices converts Quoted by guardStrings with physical offsets | 6.2.1.2 | 5 | astra-w17 | low | S |
| 6.2.1.2.1.1 | TokenSlice.bound via slice_bound and Histories.paid after prefix pruning | 6.2.1.2.1 | 5 | astra-w17 | low | S |
| 6.2.1.2.1.1.1 | Geometry.toPrefix uses localBudget and latest_spec for free sites and recorded incoming edges | 6.2.1.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.2.1.1.2 | The empty support case pays zero by inactive with nonnegative weights | 6.2.1.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.2.2 | PhysicalDate.check gives a checked row from Ends, EntryFit, MixFit and b<11 | 6.2.1.2 | 6 | astra-w17 | low | S |
| 6.2.1.2.3 | Uniform2752InteriorBandProgramSound.BandProof.bound prices the trace sum | 6.2.1.2 | 6 | astra-w17 | low | S |
| 6.2.2 | checks for each k and 4≤q≤28 choose one rate for all selected cases with SourceCheck | 6.2 | 1 | astra-w17 | high | L |
| 6.2.2.1 | Match one menuAt rate per pair to all charged first profiles or prove simultaneous domination | 6.2.2 | 1 | astra-w17 | high | M |
| 6.2.2.1.1 | menuExact recovers legal length and clipping identity for arbitrary rate on interiorD | 6.2.2.1 | 5 | astra-w17 | low | S |
| 6.2.2.1.1.1 | menuRoom by injecting large arcs and any legal small tuple into Fin q | 6.2.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.2.1.1.2 | loopLegal preserves size and demand bounds by induction on the remaining fuel | 6.2.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.2.1.2 | Compare tuned rates across bands at fixed pair and common first set | 6.2.2.1 | 0 | astra-w17 | high | M |
| 6.2.2.2 | Fix SourceCheck.p, rate, w, phys, H and firstDate from matrixInputs and physical draw | 6.2.2 | 3 | astra-w17 | med | M |
| 6.2.2.2.1 | atDate by firstDate=c.date/4 with c.date<28 | 6.2.2.2 | 3 | astra-w17 | low | S |
| 6.2.2.2.2 | pos by guard rate numerators and positive divisors | 6.2.2.2 | 3 | astra-w17 | low | S |
| 6.2.2.2.3 | nn on all eleven steps by nonnegative row weights including inactive states | 6.2.2.2 | 3 | astra-w17 | med | S |
| 6.2.2.2.4 | ends for reversed block list and guardRate | 6.2.2.2 | 3 | astra-w17 | low | S |
| 6.2.2.2.4.1 | blocks length equals 11 by list construction | 6.2.2.2.4 | 3 | astra-w17 | low | S |
| 6.2.2.2.4.2 | rows by checking mix lengths against width at reversed index | 6.2.2.2.4 | 3 | astra-w17 | low | S |
| 6.2.2.2.4.3 | initial equals binomial u q by evaluating the starting vector | 6.2.2.2.4 | 3 | astra-w17 | low | S |
| 6.2.2.2.4.4 | T0 terminal vector covers guard at zero by component comparisons | 6.2.2.2.4 | 3 | astra-w17 | low | S |
| 6.2.2.2.4.5 | T4 terminal vector covers guard at four by component comparisons | 6.2.2.2.4 | 3 | astra-w17 | low | S |
| 6.2.2.3 | fit at DEN_FOLD for every stored mode and position | 6.2.2 | 3 | astra-w17 | med | M |
| 6.2.2.3.1 | Response.fits_of_overflow bounds physical coefficients by stored entries | 6.2.2.3 | 6 | astra-w17 | low | S |
| 6.2.2.3.2 | Verify absence of overflow on all installed block inputs | 6.2.2.3 | 2 | astra-w17 | med | S |
| 6.2.2.4 | mix at FRONT=2^231 for first-date rows | 6.2.2 | 3 | astra-w17 | med | L |
| 6.2.2.4.1 | Bound the first-date profile sums at fixed h and near age by the common H quote | 6.2.2.4 | 3 | astra-w17 | med | M |
| 6.2.2.4.1.1 | Check integer shard shares 65535·N ≤ t·d·H including zero H | 6.2.2.4.1 | 3 | astra-w17 | med | S |
| 6.2.2.4.1.2 | Sum additive shares consistently across columns before the competing-profile maximum | 6.2.2.4.1 | 3 | astra-w17 | low | S |
| 6.2.2.4.1.3 | Check total share per key against the 257/256 allowance by integer comparison | 6.2.2.4.1 | 3 | astra-w17 | low | S |
| 6.2.2.4.2 | Compare the unscaled H table with stored mixes for all flags and destinations | 6.2.2.4 | 3 | astra-w17 | med | S |
| 6.2.2.5 | slices produce finite alphabets and Quoted on every supported trace | 6.2.2 | 1 | astra-w17 | high | L |
| 6.2.2.5.1 | Quoted.code partitions each draw by a finite block string at every trace index | 6.2.2.5 | 1 | astra-w17 | med | M |
| 6.2.2.5.1.1 | Read ordered exits, masks, first markers and guard offsets from the actual tapes | 6.2.2.5.1 | 3 | astra-w17 | med | S |
| 6.2.2.5.1.2 | Strip exactly the compulsory label when present and retain the order of every extra | 6.2.2.5.1 | 3 | astra-w17 | med | S |
| 6.2.2.5.1.3 | Check the 13·8·29·2 trace addresses and all boundary marks | 6.2.2.5.1 | 2 | astra-w17 | low | S |
| 6.2.2.5.2 | Quoted.law gives nonnegative weight and an upper price for each finite alphabet | 6.2.2.5 | 1 | astra-w17 | med | M |
| 6.2.2.5.2.1 | Empty extra string has one term and denominator one by emptyRow | 6.2.2.5.2 | 5 | astra-w17 | low | S |
| 6.2.2.5.2.2 | mandatoryRow leaves the compulsory factor outside the rank product and divisor | 6.2.2.5.2 | 5 | astra-w17 | low | S |
| 6.2.2.5.2.3 | ordinaryRow charges the first extra separately and uses the remaining tail | 6.2.2.5.2 | 5 | astra-w17 | low | S |
| 6.2.2.5.2.4 | Check cap on each digit and nonnegative factors of all three laws | 6.2.2.5.2 | 2 | astra-w17 | med | S |
| 6.2.2.5.3 | Quoted.fit gives law.price ≤ rowWeight at each index | 6.2.2.5 | 1 | astra-w17 | high | M |
| 6.2.2.5.3.1 | Identify the entry flag, center count, previous band and next mark | 6.2.2.5.3 | 1 | astra-w17 | med | M |
| 6.2.2.5.3.1.1 | Evaluate addr on the supported trace and check transition indexing | 6.2.2.5.3.1 | 3 | astra-w17 | med | S |
| 6.2.2.5.3.2 | Compare the joint law including multiplicities with each stored ordinary and first contribution | 6.2.2.5.3 | 0 | astra-w17 | high | M |
| 6.2.2.5.4 | Quoted.price for each string, initial subset of specified cardinality and offsets | 6.2.2.5 | 1 | astra-w17 | high | L |
| 6.2.2.5.4.1 | Construct TokenSlice.ofRecords on the entire splitDraw fibre | 6.2.2.5.4 | 1 | astra-w17 | high | L |
| 6.2.2.5.4.1.1 | Histories plan and src for all roots, terms, incoming heads and tails | 6.2.2.5.4.1 | 1 | astra-w17 | med | M |
| 6.2.2.5.4.1.1.1 | Enumerate supported configurations and labels in tape order | 6.2.2.5.4.1.1 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.1.2 | pos from the local base formula | 6.2.2.5.4.1.1 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.1.3 | unique recovers the record from fixed terms and labels on present sites | 6.2.2.5.4.1.1 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.1.3.1 | Check reconstruction when the legacy late witness is absent and several labels can occupy a term | 6.2.2.5.4.1.1.3 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.2 | fallback label exists since q≥4 and nn follows by nonnegative common factors | 6.2.2.5.4.1 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.3 | cover by grouping every contributing description into its actual history without dropping multiplicity | 6.2.2.5.4.1 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.3.1 | Check preimages with repeated marker sites, suppressed edges and guard permutations | 6.2.2.5.4.1.3 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.4 | positive bounds normalized history mass via TapePrice.intervals | 6.2.2.5.4.1 | 1 | astra-w17 | high | L |
| 6.2.2.5.4.1.4.1 | inj gives distinct active labels per digit vector and nn bounds tests below by zero | 6.2.2.5.4.1.4 | 3 | astra-w17 | med | M |
| 6.2.2.5.4.1.4.1.1 | Check disjoint active roles and group repeated uses of the same helper into one vector | 6.2.2.5.4.1.4.1 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.4.2 | vectors gives pointwise factorization after splitAll | 6.2.2.5.4.1.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.4.2.1 | Check the selected case indicator and string conditions survive the projection to outside bits | 6.2.2.5.4.1.4.2 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.4.3 | turns gives OriginalCover on disjoint bit intervals per helper | 6.2.2.5.4.1.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.4.3.1 | Check interval endpoints, shared turn, last record, guard and any empty interval | 6.2.2.5.4.1.4.3 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.4.4 | owners separates the owner tests from the remaining column average | 6.2.2.5.4.1.4 | 1 | astra-w17 | med | M |
| 6.2.2.5.4.1.4.4.1 | Check per-label thresholds against splitOwners projections | 6.2.2.5.4.1.4.4 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.4.5 | factors covers the averaged product scaled by u^q·2^200 | 6.2.2.5.4.1.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.4.5.1 | Verify cancellation of initial, digit, turn and path denominators on all supported types | 6.2.2.5.4.1.4.5 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.5 | h supplies Model.Hyp for actual roots | 6.2.2.5.4.1 | 3 | astra-w17 | med | M |
| 6.2.2.5.4.1.5.1 | B0 from denominator 2048 | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.5.2 | κ0 by nonnegative term weights | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.5.3 | δ0 by nonnegative edge charges | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.5.4 | a0 by nonnegative selection factors | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.5.5 | Y0 by separating unrooted sites | 6.2.2.5.4.1.5 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.5.6 | mon by the root tag of each monomial site | 6.2.2.5.4.1.5 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.5.7 | sel bounds all terms containing a fixed set of sites | 6.2.2.5.4.1.5 | 3 | astra-w17 | med | M |
| 6.2.2.5.4.1.5.7.1 | Layout.priced_sel at the physical slot layout | 6.2.2.5.4.1.5.7 | 6 | astra-w17 | low | S |
| 6.2.2.5.4.1.5.7.2 | Check selection at first, late and empty sites with installed tariff keys | 6.2.2.5.4.1.5.7 | 2 | astra-w17 | med | S |
| 6.2.2.5.4.1.6 | geom supplies Geometry for every compatible prefix | 6.2.2.5.4.1 | 1 | astra-w17 | high | L |
| 6.2.2.5.4.1.6.1 | den by normalization to 2048 | 6.2.2.5.4.1.6 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.6.2 | inj orders present sites by date, role and tie index | 6.2.2.5.4.1.6 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.3 | last identifies the most recent equal label at every charged head | 6.2.2.5.4.1.6 | 3 | astra-w17 | med | M |
| 6.2.2.5.4.1.6.3.1 | Check tail precedes the head and no intervening equal label survives | 6.2.2.5.4.1.6.3 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4 | site gives RecordLocal or Seeded at every free site with an agreeing extension | 6.2.2.5.4.1.6 | 1 | astra-w17 | high | L |
| 6.2.2.5.4.1.6.4.1 | enough counts d exclusions in E | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4.2 | live uses L≥q only at live dates with u·2^s>1024 | 6.2.2.5.4.1.6.4 | 4 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4.3 | bill equals max(L−d,0)+A at each site | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4.4 | pos gives nonnegative allowances on available tails | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4.5 | allow sums the allowances within A | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4.6 | avoid excludes E uniformly over agreeing extensions | 6.2.2.5.4.1.6.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.6.4.6.1 | Check excluded labels remain determined when only prefix labels are fixed | 6.2.2.5.4.1.6.4.6 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.6.4.7 | transition bounds base by the fresh term or the latest available tail allowance | 6.2.2.5.4.1.6.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.6.4.7.1 | Check suppressed incoming edges, owners and exits for each site type | 6.2.2.5.4.1.6.4.7 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.7 | hit gives nonnegative p bounded by recorded charge plus base | 6.2.2.5.4.1 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.7.1 | Check the split for forced, extra, near-shared and guard requests | 6.2.2.5.4.1.7 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.8 | b0 and budget bound Model.total by cap | 6.2.2.5.4.1 | 3 | astra-w17 | med | M |
| 6.2.2.5.4.1.8.1 | Check nonnegative basic budgets for all free sites | 6.2.2.5.4.1.8 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.8.2 | Fanout.physical_bill bounds the site fee including transport | 6.2.2.5.4.1.8 | 6 | astra-w17 | low | S |
| 6.2.2.5.4.1.8.2.1 | Cert and Positive for installed tables by checking rates and prices | 6.2.2.5.4.1.8.2 | 2 | astra-w17 | med | S |
| 6.2.2.5.4.1.8.2.2 | shape by length eight and first by the first date index | 6.2.2.5.4.1.8.2 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.8.2.3 | cert checks Certified on each installed table | 6.2.2.5.4.1.8.2 | 2 | astra-w17 | med | S |
| 6.2.2.5.4.1.8.2.4 | date and guard from the site role, live by checking the active date | 6.2.2.5.4.1.8.2 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.8.2.5 | real and endpt from tape positions and terminal offsets | 6.2.2.5.4.1.8.2 | 1 | astra-w17 | med | M |
| 6.2.2.5.4.1.8.2.5.1 | Check guard offset lies between 512 and 1537 | 6.2.2.5.4.1.8.2.5 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.8.2.6 | fee bounds firstFee by directFee | 6.2.2.5.4.1.8.2 | 1 | astra-w17 | med | M |
| 6.2.2.5.4.1.8.2.6.1 | Compare installed first sharing and direct schedules | 6.2.2.5.4.1.8.2.6 | 2 | astra-w17 | med | S |
| 6.2.2.5.4.1.8.2.7 | fit supplies enabled preceding lags and injective representing ports | 6.2.2.5.4.1.8.2 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.8.2.7.1 | Check port injection against every represented term including five-marker terms | 6.2.2.5.4.1.8.2.7 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.8.2.7.2 | Check donor bounds against each eligible column of v | 6.2.2.5.4.1.8.2.7 | 0 | astra-w17 | med | M |
| 6.2.2.5.4.1.8.3 | Pass from site and selection bounds to the full Model.total budget | 6.2.2.5.4.1.8 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.8.3.1 | Check the matching elimination hypotheses for the actual root and donor sets | 6.2.2.5.4.1.8.3 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.9 | price gives common·cap ≤ cost | 6.2.2.5.4.1 | 1 | astra-w17 | med | M |
| 6.2.2.5.4.1.9.1 | Compare normalized matching, rank and guard factors on installed rows | 6.2.2.5.4.1.9 | 2 | astra-w17 | med | S |
| 6.2.2.5.4.2 | Bound cost by (u−1)^(q−initial) times guardCost times the string weights | 6.2.2.5.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.2.1 | Check the handoff to product weights before summing initial choices and offsets | 6.2.2.5.4.2 | 0 | astra-w17 | high | M |
| 6.2.2.6 | first gives PhysicalDate for the once-scaled program at firstDate | 6.2.2 | 1 | astra-w17 | high | L |
| 6.2.2.6.1 | addr has zero change at entry and the correct flag and center count | 6.2.2.6 | 3 | astra-w17 | med | S |
| 6.2.2.6.2 | atB looks up block 10−b with b=firstDate | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.3 | nd by checking flag distinctness | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.4 | hf by flag membership | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.5 | fst by checking the first block indicator | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.6 | hc by center count ≤28 | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.7 | r0 by nonnegative rates on alternatives | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.8 | cap puts all alternative rates below H using the same scaling as 6.2.2.4 | 6.2.2.6 | 1 | astra-w17 | high | M |
| 6.2.2.6.8.1 | Check passage from the physical menu to the tuned first-date samples | 6.2.2.6.8 | 0 | astra-w17 | high | M |
| 6.2.2.6.9 | steps produces PhysicalStep for every ChangeSource | 6.2.2.6 | 1 | astra-w17 | med | M |
| 6.2.2.6.9.1 | stored checks mode and operator membership | 6.2.2.6.9 | 3 | astra-w17 | med | S |
| 6.2.2.6.9.2 | nn checks nonnegative transition weights | 6.2.2.6.9 | 3 | astra-w17 | low | S |
| 6.2.2.6.9.3 | cost bounds sidePair at every position by the corresponding PhysicalRow | 6.2.2.6.9 | 1 | astra-w17 | high | M |
| 6.2.2.6.9.3.1 | Compare marked and unmarked totals after summing all same-destination transitions | 6.2.2.6.9.3 | 0 | astra-w17 | high | M |
| 6.2.2.6.9.4 | link checks next change and shifted flag on nonzero transitions | 6.2.2.6.9 | 3 | astra-w17 | med | S |
| 6.2.2.6.10 | up bounds the scaled weight by scale times the alternative mixture | 6.2.2.6 | 1 | astra-w17 | high | M |
| 6.2.2.6.10.1 | Check the factor 257/256 occurs exactly once in the first mixture | 6.2.2.6.10 | 0 | astra-w17 | high | M |
| 6.2.2.6.11 | inactive uses dead when every outgoing weight vanishes | 6.2.2.6 | 3 | astra-w17 | med | S |
| 6.2.2.7 | other gives PhysicalDate for every different b<11 | 6.2.2 | 1 | astra-w17 | med | L |
| 6.2.2.7.1 | addr gives current change, flag and center count | 6.2.2.7 | 3 | astra-w17 | med | S |
| 6.2.2.7.2 | atB checks the reversed index for each ordinary block | 6.2.2.7 | 3 | astra-w17 | low | S |
| 6.2.2.7.3 | nd checks distinct flags | 6.2.2.7 | 3 | astra-w17 | low | S |
| 6.2.2.7.4 | hf checks stored flag membership | 6.2.2.7 | 3 | astra-w17 | low | S |
| 6.2.2.7.5 | ord checks the first indicator is false | 6.2.2.7 | 3 | astra-w17 | low | S |
| 6.2.2.7.6 | unique checks distinct alternative change keys | 6.2.2.7 | 3 | astra-w17 | med | S |
| 6.2.2.7.7 | src selects plain, local or carried ChangeSource | 6.2.2.7 | 3 | astra-w17 | med | S |
| 6.2.2.7.8 | plain at change zero uses the default operator and continuation | 6.2.2.7 | 3 | astra-w17 | med | S |
| 6.2.2.7.9 | step supplies PhysicalStep for this source | 6.2.2.7 | 1 | astra-w17 | med | M |
| 6.2.2.7.9.1 | stored checks default or local operator | 6.2.2.7.9 | 3 | astra-w17 | med | S |
| 6.2.2.7.9.2 | nn for ordinary weights by direct arithmetic | 6.2.2.7.9 | 3 | astra-w17 | low | S |
| 6.2.2.7.9.3 | cost bounds both components of the ordinary sidePair | 6.2.2.7.9 | 1 | astra-w17 | med | M |
| 6.2.2.7.9.3.1 | Check all mark and destination fibres including carried changes | 6.2.2.7.9.3 | 0 | astra-w17 | med | M |
| 6.2.2.7.9.4 | link preserves the correct next change and shifted flag | 6.2.2.7.9 | 3 | astra-w17 | med | S |
| 6.2.2.7.10 | up compares ordinary row weights with the scaled physical step | 6.2.2.7 | 1 | astra-w17 | med | S |
| 6.2.2.7.10.1 | Check scale and index for all nonzero weights | 6.2.2.7.10 | 2 | astra-w17 | med | S |
| 6.2.2.7.11 | inactive uses dead outside the ordinary support | 6.2.2.7 | 3 | astra-w17 | med | S |
| 6.2.2.8 | recur proves rounded value exists and covers ratValue | 6.2.2 | 3 | astra-w17 | med | M |
| 6.2.2.8.1 | Check all intermediate value options succeed for the selected cases | 6.2.2.8 | 3 | astra-w17 | med | S |
| 6.2.2.8.2 | Backward induction through plain, changed and mixed advances preserves upper rounding | 6.2.2.8 | 3 | astra-w17 | low | M |
| 6.2.2.9 | eval returns some (f k q c (previous k q c)) for the same case inputs | 6.2.2 | 3 | astra-w17 | med | M |
| 6.2.2.9.1 | Compute previous from the selected order without dropping tied dates | 6.2.2.9 | 3 | astra-w17 | low | S |
| 6.2.2.9.2 | Check roundedValue against the reference evaluator in every case | 6.2.2.9 | 3 | astra-w17 | med | S |
| 6.2.3 | price gives 257·exactSum f ≤ 572283269120 | 6.2 | 3 | astra-w17 | med | M |
| 6.2.3.1 | Sum cs75 to 2220768243 and multiply by 257 to check the budget | 6.2.3 | 3 | astra-w17 | low | S |
| 6.2.3.2 | Bound W·pairY / ((16·2^k)^q·2^200) by cs75 over 75 pairs | 6.2.3 | 3 | astra-w17 | med | M |
| 6.2.3.2.1 | q=4, width 16 check exactPair f 0 4 ≤ 2967 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.2 | q=4, width 32 check exactPair f 1 4 ≤ 125 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.3 | q=4, width 64 check exactPair f 2 4 ≤ 2 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.4 | q=5, width 16 check exactPair f 0 5 ≤ 51058 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.5 | q=5, width 32 check exactPair f 1 5 ≤ 2402 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.6 | q=5, width 64 check exactPair f 2 5 ≤ 22 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.7 | q=6, width 16 check exactPair f 0 6 ≤ 551535 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.8 | q=6, width 32 check exactPair f 1 6 ≤ 28989 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.9 | q=6, width 64 check exactPair f 2 6 ≤ 258 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.10 | q=7, width 16 check exactPair f 0 7 ≤ 3212286 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.11 | q=7, width 32 check exactPair f 1 7 ≤ 246342 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.12 | q=7, width 64 check exactPair f 2 7 ≤ 2170 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.13 | q=8, width 16 check exactPair f 0 8 ≤ 3897056 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.14 | q=8, width 32 check exactPair f 1 8 ≤ 1444635 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.15 | q=8, width 64 check exactPair f 2 8 ≤ 12729 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.16 | q=9, width 16 check exactPair f 0 9 ≤ 5064699 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.17 | q=9, width 32 check exactPair f 1 9 ≤ 3047211 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.18 | q=9, width 64 check exactPair f 2 9 ≤ 64359 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.19 | q=10, width 16 check exactPair f 0 10 ≤ 7022851 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.20 | q=10, width 32 check exactPair f 1 10 ≤ 2919533 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.21 | q=10, width 64 check exactPair f 2 10 ≤ 269060 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.22 | q=11, width 16 check exactPair f 0 11 ≤ 11768961 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.23 | q=11, width 32 check exactPair f 1 11 ≤ 2816488 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.24 | q=11, width 64 check exactPair f 2 11 ≤ 965926 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.25 | q=12, width 16 check exactPair f 0 12 ≤ 18612618 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.26 | q=12, width 32 check exactPair f 1 12 ≤ 5031196 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.27 | q=12, width 64 check exactPair f 2 12 ≤ 2612666 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.28 | q=13, width 16 check exactPair f 0 13 ≤ 28594227 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.29 | q=13, width 32 check exactPair f 1 13 ≤ 7917636 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.30 | q=13, width 64 check exactPair f 2 13 ≤ 3603951 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.31 | q=14, width 16 check exactPair f 0 14 ≤ 43254278 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.32 | q=14, width 32 check exactPair f 1 14 ≤ 10388030 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.33 | q=14, width 64 check exactPair f 2 14 ≤ 1872417 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.34 | q=15, width 16 check exactPair f 0 15 ≤ 60186537 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.35 | q=15, width 32 check exactPair f 1 15 ≤ 14482458 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.36 | q=15, width 64 check exactPair f 2 15 ≤ 798011 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.37 | q=16, width 16 check exactPair f 0 16 ≤ 84648084 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.38 | q=16, width 32 check exactPair f 1 16 ≤ 20427540 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.39 | q=16, width 64 check exactPair f 2 16 ≤ 521547 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.40 | q=17, width 16 check exactPair f 0 17 ≤ 105792250 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.41 | q=17, width 32 check exactPair f 1 17 ≤ 24797455 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.42 | q=17, width 64 check exactPair f 2 17 ≤ 790235 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.43 | q=18, width 16 check exactPair f 0 18 ≤ 125578544 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.44 | q=18, width 32 check exactPair f 1 18 ≤ 31502097 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.45 | q=18, width 64 check exactPair f 2 18 ≤ 826465 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.46 | q=19, width 16 check exactPair f 0 19 ≤ 145946976 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.47 | q=19, width 32 check exactPair f 1 19 ≤ 38805614 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.48 | q=19, width 64 check exactPair f 2 19 ≤ 1218044 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.49 | q=20, width 16 check exactPair f 0 20 ≤ 160592153 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.50 | q=20, width 32 check exactPair f 1 20 ≤ 45735612 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.51 | q=20, width 64 check exactPair f 2 20 ≤ 1532298 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.52 | q=21, width 16 check exactPair f 0 21 ≤ 169350537 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.53 | q=21, width 32 check exactPair f 1 21 ≤ 53248078 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.54 | q=21, width 64 check exactPair f 2 21 ≤ 1807124 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.55 | q=22, width 16 check exactPair f 0 22 ≤ 164986658 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.56 | q=22, width 32 check exactPair f 1 22 ≤ 57546385 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.57 | q=22, width 64 check exactPair f 2 22 ≤ 2052805 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.58 | q=23, width 16 check exactPair f 0 23 ≤ 119561937 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.59 | q=23, width 32 check exactPair f 1 23 ≤ 46661788 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.60 | q=23, width 64 check exactPair f 2 23 ≤ 1765689 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.61 | q=24, width 16 check exactPair f 0 24 ≤ 109612373 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.62 | q=24, width 32 check exactPair f 1 24 ≤ 47611078 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.63 | q=24, width 64 check exactPair f 2 24 ≤ 2010571 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.64 | q=25, width 16 check exactPair f 0 25 ≤ 87253211 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.65 | q=25, width 32 check exactPair f 1 25 ≤ 42314120 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.66 | q=25, width 64 check exactPair f 2 25 ≤ 1501595 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.67 | q=26, width 16 check exactPair f 0 26 ≤ 68062300 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.68 | q=26, width 32 check exactPair f 1 26 ≤ 36457016 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.69 | q=26, width 64 check exactPair f 2 26 ≤ 1276600 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.70 | q=27, width 16 check exactPair f 0 27 ≤ 59420111 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.71 | q=27, width 32 check exactPair f 1 27 ≤ 35299189 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.72 | q=27, width 64 check exactPair f 2 27 ≤ 1307753 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.73 | q=28, width 16 check exactPair f 0 28 ≤ 49507255 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.74 | q=28, width 32 check exactPair f 1 28 ≤ 31753215 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.75 | q=28, width 64 check exactPair f 2 28 ≤ 940252 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.4 | Convert 4271/2 to the Bands premise by 2^20·4271/2=2239234048≤2530580843 | 6.2 | 3 | astra-w17 | low | S |
| 6.3 | late via Uniform2752LatePort.lateSum2752 gives lateSum ≤ 1144 | 6 | 6 | astra-w17 | low | S |
| 6.3.1 | lateBatched2752 via weightedLate gives Edge.late·10^6 ≤ batchedTargets.late | 6.3 | 6 | astra-w17 | low | S |
| 6.3.1.1 | lateDirect2752 uses Six.weighted to give pooled direct ≤ 723609753 | 6.3.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1 | lo2752 rewrites early directTicks then invokes lowTicks2752 at q=3 through 6 | 6.3.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.1 | q=3, width 16 via totalTrace3U16 gives pooled charge ≤ 78 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.2 | q=3, width 32 via totalTrace3U32 gives pooled charge ≤ 6 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.3 | q=3, width 64 via totalTrace3U64 gives pooled charge ≤ 1 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.4 | q=4, width 16 via totalRoll4U16 gives pooled charge ≤ 745299 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.5 | q=4, width 32 via totalSimple4U32 gives pooled charge ≤ 39544 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.6 | q=4, width 64 via totalSimple4U64 gives pooled charge ≤ 320 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.7 | q=5, width 16 via totalMiddle5U16 gives pooled charge ≤ 3870819 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.8 | q=5, width 32 via totalLeanOnly5U32 gives pooled charge ≤ 596996 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.9 | q=5, width 64 via totalLeanOnly5U64 gives pooled charge ≤ 8515 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.10 | q=6, width 16 via totalRollSix gives pooled charge ≤ 8189112 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.11 | q=6, width 32 via totalLeanOnly6U32 gives pooled charge ≤ 2774833 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.12 | q=6, width 64 via totalLeanOnly6U64 gives pooled charge ≤ 109062 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.2 | LateDirectChecked.verified via from_loads bounds acrossDates by directFee for q≥7 | 6.3.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.1 | tables_ok verifies the shared direct bank | 6.3.1.1.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2 | loads supplies all direct Load certificates by width and load | 6.3.1.1.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.1 | N7.load16 verifies direct Load at q=7, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.2 | N7.load32 verifies direct Load at q=7, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.3 | N7.load64 verifies direct Load at q=7, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.4 | N8.load16 verifies direct Load at q=8, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.5 | N8.load32 verifies direct Load at q=8, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.6 | N8.load64 verifies direct Load at q=8, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.7 | N9.load16 verifies direct Load at q=9, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.8 | N9.load32 verifies direct Load at q=9, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.9 | N9.load64 verifies direct Load at q=9, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.10 | N10.load16 verifies direct Load at q=10, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.11 | N10.load32 verifies direct Load at q=10, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.12 | N10.load64 verifies direct Load at q=10, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.13 | N11.load16 verifies direct Load at q=11, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.14 | N11.load32 verifies direct Load at q=11, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.15 | N11.load64 verifies direct Load at q=11, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.16 | N12.load16 verifies direct Load at q=12, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.17 | N12.load32 verifies direct Load at q=12, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.18 | N12.load64 verifies direct Load at q=12, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.19 | N13.load16 verifies direct Load at q=13, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.20 | N13.load32 verifies direct Load at q=13, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.21 | N13.load64 verifies direct Load at q=13, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.22 | N14.load16 verifies direct Load at q=14, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.23 | N14.load32 verifies direct Load at q=14, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.24 | N14.load64 verifies direct Load at q=14, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.25 | N15.load16 verifies direct Load at q=15, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.26 | N15.load32 verifies direct Load at q=15, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.27 | N15.load64 verifies direct Load at q=15, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.28 | N16.load16 verifies direct Load at q=16, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.29 | N16.load32 verifies direct Load at q=16, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.30 | N16.load64 verifies direct Load at q=16, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.31 | N17.load16 verifies direct Load at q=17, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.32 | N17.load32 verifies direct Load at q=17, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.33 | N17.load64 verifies direct Load at q=17, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.34 | N18.load16 verifies direct Load at q=18, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.35 | N18.load32 verifies direct Load at q=18, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.36 | N18.load64 verifies direct Load at q=18, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.37 | N19.load16 verifies direct Load at q=19, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.38 | N19.load32 verifies direct Load at q=19, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.39 | N19.load64 verifies direct Load at q=19, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.40 | N20.load16 verifies direct Load at q=20, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.41 | N20.load32 verifies direct Load at q=20, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.42 | N20.load64 verifies direct Load at q=20, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.43 | N21.load16 verifies direct Load at q=21, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.44 | N21.load32 verifies direct Load at q=21, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.45 | N21.load64 verifies direct Load at q=21, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.46 | N22.load16 verifies direct Load at q=22, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.47 | N22.load32 verifies direct Load at q=22, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.48 | N22.load64 verifies direct Load at q=22, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.49 | N23.load16 verifies direct Load at q=23, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.50 | N23.load32 verifies direct Load at q=23, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.51 | N23.load64 verifies direct Load at q=23, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.52 | N24.load16 verifies direct Load at q=24, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.53 | N24.load32 verifies direct Load at q=24, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.54 | N24.load64 verifies direct Load at q=24, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.55 | N25.load16 verifies direct Load at q=25, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.56 | N25.load32 verifies direct Load at q=25, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.57 | N25.load64 verifies direct Load at q=25, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.58 | N26.load16 verifies direct Load at q=26, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.59 | N26.load32 verifies direct Load at q=26, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.60 | N26.load64 verifies direct Load at q=26, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.61 | N27.load16 verifies direct Load at q=27, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.62 | N27.load32 verifies direct Load at q=27, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.63 | N27.load64 verifies direct Load at q=27, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.64 | N28.load16 verifies direct Load at q=28, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.65 | N28.load32 verifies direct Load at q=28, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.66 | N28.load64 verifies direct Load at q=28, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2 | weightedIncompleteClosed gives pooled incomplete ≤ 384789314 | 6.3.1 | 6 | astra-w17 | low | S |
| 6.3.1.2.1 | weightedIncomplete_of_series reduces the last rows by terminal_all and series_start | 6.3.1.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2 | SeriesChecks.ofRows supplies series at every width, q=7 through 28 and c<2 | 6.3.1.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.1 | Fast.words_of_matrices uses lateMatrices | 6.3.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2 | Fast.allRows dispatches the installed RowChecks | 6.3.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.1 | rowsN7U16C0 gives RowChecks words 7 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.2 | rowsN7U16C1 gives RowChecks words 7 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.3 | rowsN7U32C0 gives RowChecks words 7 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.4 | rowsN7U32C1 gives RowChecks words 7 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.5 | rowsN7U64C0 gives RowChecks words 7 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.6 | rowsN7U64C1 gives RowChecks words 7 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.7 | rowsN8U16C0 gives RowChecks words 8 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.8 | rowsN8U16C1 gives RowChecks words 8 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.9 | rowsN8U32C0 gives RowChecks words 8 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.10 | rowsN8U32C1 gives RowChecks words 8 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.11 | rowsN8U64C0 gives RowChecks words 8 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.12 | rowsN8U64C1 gives RowChecks words 8 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.13 | rowsN9U16C0 gives RowChecks words 9 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.14 | rowsN9U16C1 gives RowChecks words 9 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.15 | rowsN9U32C0 gives RowChecks words 9 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.16 | rowsN9U32C1 gives RowChecks words 9 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.17 | rowsN9U64C0 gives RowChecks words 9 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.18 | rowsN9U64C1 gives RowChecks words 9 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.19 | rowsN10U16C0 gives RowChecks words 10 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.20 | rowsN10U16C1 gives RowChecks words 10 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.21 | rowsN10U32C0 gives RowChecks words 10 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.22 | rowsN10U32C1 gives RowChecks words 10 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.23 | rowsN10U64C0 gives RowChecks words 10 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.24 | rowsN10U64C1 gives RowChecks words 10 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.25 | rowsN11U16C0 gives RowChecks words 11 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.26 | rowsN11U16C1 gives RowChecks words 11 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.27 | rowsN11U32C0 gives RowChecks words 11 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.28 | rowsN11U32C1 gives RowChecks words 11 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.29 | rowsN11U64C0 gives RowChecks words 11 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.30 | rowsN11U64C1 gives RowChecks words 11 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.31 | rowsN12U16C0 gives RowChecks words 12 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.32 | rowsN12U16C1 gives RowChecks words 12 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.33 | rowsN12U32C0 gives RowChecks words 12 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.34 | rowsN12U32C1 gives RowChecks words 12 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.35 | rowsN12U64C0 gives RowChecks words 12 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.36 | rowsN12U64C1 gives RowChecks words 12 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.37 | rowsN13U16C0 gives RowChecks words 13 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.38 | rowsN13U16C1 gives RowChecks words 13 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.39 | rowsN13U32C0 gives RowChecks words 13 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.40 | rowsN13U32C1 gives RowChecks words 13 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.41 | rowsN13U64C0 gives RowChecks words 13 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.42 | rowsN13U64C1 gives RowChecks words 13 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.43 | rowsN14U16C0 gives RowChecks words 14 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.44 | rowsN14U16C1 gives RowChecks words 14 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.45 | rowsN14U32C0 gives RowChecks words 14 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.46 | rowsN14U32C1 gives RowChecks words 14 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.47 | rowsN14U64C0 gives RowChecks words 14 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.48 | rowsN14U64C1 gives RowChecks words 14 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.49 | rowsN15U16C0 gives RowChecks words 15 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.50 | rowsN15U16C1 gives RowChecks words 15 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.51 | rowsN15U32C0 gives RowChecks words 15 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.52 | rowsN15U32C1 gives RowChecks words 15 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.53 | rowsN15U64C0 gives RowChecks words 15 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.54 | rowsN15U64C1 gives RowChecks words 15 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.55 | rowsN16U16C0 gives RowChecks words 16 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.56 | rowsN16U16C1 gives RowChecks words 16 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.57 | rowsN16U32C0 gives RowChecks words 16 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.58 | rowsN16U32C1 gives RowChecks words 16 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.59 | rowsN16U64C0 gives RowChecks words 16 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.60 | rowsN16U64C1 gives RowChecks words 16 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.61 | rowsN17U16C0 gives RowChecks words 17 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.62 | rowsN17U16C1 gives RowChecks words 17 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.63 | rowsN17U32C0 gives RowChecks words 17 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.64 | rowsN17U32C1 gives RowChecks words 17 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.65 | rowsN17U64C0 gives RowChecks words 17 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.66 | rowsN17U64C1 gives RowChecks words 17 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.67 | rowsN18U16C0 gives RowChecks words 18 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.68 | rowsN18U16C1 gives RowChecks words 18 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.69 | rowsN18U32C0 gives RowChecks words 18 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.70 | rowsN18U32C1 gives RowChecks words 18 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.71 | rowsN18U64C0 gives RowChecks words 18 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.72 | rowsN18U64C1 gives RowChecks words 18 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.73 | rowsN19U16C0 gives RowChecks words 19 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.74 | rowsN19U16C1 gives RowChecks words 19 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.75 | rowsN19U32C0 gives RowChecks words 19 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.76 | rowsN19U32C1 gives RowChecks words 19 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.77 | rowsN19U64C0 gives RowChecks words 19 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.78 | rowsN19U64C1 gives RowChecks words 19 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.79 | rowsN20U16C0 gives RowChecks words 20 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.80 | rowsN20U16C1 gives RowChecks words 20 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.81 | rowsN20U32C0 gives RowChecks words 20 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.82 | rowsN20U32C1 gives RowChecks words 20 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.83 | rowsN20U64C0 gives RowChecks words 20 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.84 | rowsN20U64C1 gives RowChecks words 20 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.85 | rowsN21U16C0 gives RowChecks words 21 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.86 | rowsN21U16C1 gives RowChecks words 21 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.87 | rowsN21U32C0 gives RowChecks words 21 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.88 | rowsN21U32C1 gives RowChecks words 21 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.89 | rowsN21U64C0 gives RowChecks words 21 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.90 | rowsN21U64C1 gives RowChecks words 21 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.91 | rowsN22U16C0 gives RowChecks words 22 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.92 | rowsN22U16C1 gives RowChecks words 22 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.93 | rowsN22U32C0 gives RowChecks words 22 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.94 | rowsN22U32C1 gives RowChecks words 22 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.95 | rowsN22U64C0 gives RowChecks words 22 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.96 | rowsN22U64C1 gives RowChecks words 22 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.97 | rowsN23U16C0 gives RowChecks words 23 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.98 | rowsN23U16C1 gives RowChecks words 23 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.99 | rowsN23U32C0 gives RowChecks words 23 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.100 | rowsN23U32C1 gives RowChecks words 23 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.101 | rowsN23U64C0 gives RowChecks words 23 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.102 | rowsN23U64C1 gives RowChecks words 23 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.103 | rowsN24U16C0 gives RowChecks words 24 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.104 | rowsN24U16C1 gives RowChecks words 24 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.105 | rowsN24U32C0 gives RowChecks words 24 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.106 | rowsN24U32C1 gives RowChecks words 24 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.107 | rowsN24U64C0 gives RowChecks words 24 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.108 | rowsN24U64C1 gives RowChecks words 24 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.109 | rowsN25U16C0 gives RowChecks words 25 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.110 | rowsN25U16C1 gives RowChecks words 25 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.111 | rowsN25U32C0 gives RowChecks words 25 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.112 | rowsN25U32C1 gives RowChecks words 25 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.113 | rowsN25U64C0 gives RowChecks words 25 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.114 | rowsN25U64C1 gives RowChecks words 25 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.115 | rowsN26U16C0 gives RowChecks words 26 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.116 | rowsN26U16C1 gives RowChecks words 26 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.117 | rowsN26U32C0 gives RowChecks words 26 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.118 | rowsN26U32C1 gives RowChecks words 26 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.119 | rowsN26U64C0 gives RowChecks words 26 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.120 | rowsN26U64C1 gives RowChecks words 26 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.121 | rowsN27U16C0 gives RowChecks words 27 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.122 | rowsN27U16C1 gives RowChecks words 27 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.123 | rowsN27U32C0 gives RowChecks words 27 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.124 | rowsN27U32C1 gives RowChecks words 27 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.125 | rowsN27U64C0 gives RowChecks words 27 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.126 | rowsN27U64C1 gives RowChecks words 27 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.127 | rowsN28U16C0 gives RowChecks words 28 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.128 | rowsN28U16C1 gives RowChecks words 28 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.129 | rowsN28U32C0 gives RowChecks words 28 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.130 | rowsN28U32C1 gives RowChecks words 28 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.131 | rowsN28U64C0 gives RowChecks words 28 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.132 | rowsN28U64C1 gives RowChecks words 28 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.2 | batched_late_le_cap checks 1199570944/2^20 ≤ 1144 | 6.3 | 6 | astra-w17 | low | S |
| 6.3.3 | lateSum and Edge.late·10^6 coincide by definition on the Bands input | 6.3 | 6 | astra-w17 | low | S |
| 6.4 | LowBalance2752.images2752_low_bill_of_bands applies hM1_of_balance | 6 | 6 | astra-w17 | low | S |
| 6.4.1 | Ledger scale 5713/4002 by reflexivity | 6.4 | 6 | astra-w17 | low | S |
| 6.4.2 | Tick denominator 2^20 is positive | 6.4 | 6 | astra-w17 | low | S |
| 6.4.3 | Check 1136 + 2530580843/2^20 + 1144 ≤ 4711.5 | 6.4 | 6 | astra-w17 | low | S |
| 6.8 | Section 6 contribution to source, time and memory gates | 6 | 1 | astra-w17 | high | M |
| 6.8.1 | Closure contribution fits the 32 MiB root limit | 6.8 | 1 | astra-w17 | high | M |
| 6.8.1.1 | Measure retained closure against the 1 MB working allocation after import pruning | 6.8.1 | 0 | astra-w17 | high | M |
| 6.8.1.2 | Measure interior source and tables after deduplicating shared dependencies | 6.8.1 | 0 | astra-w17 | high | M |
| 6.8.1.3 | Measure late and fold closure not already counted | 6.8.1 | 0 | astra-w17 | med | S |
| 6.8.2 | Total kernel contribution fits the 10 h root limit | 6.8 | 1 | astra-w17 | high | L |
| 6.8.2.1 | Reduce retained computation to about 30 minutes or less and measure all 95 cells | 6.8.2 | 0 | astra-w17 | high | L |
| 6.8.2.2 | Measure all interior load and matrix shards including shared checks | 6.8.2 | 0 | astra-w17 | high | L |
| 6.8.2.3 | Measure incremental late and fold time | 6.8.2 | 0 | astra-w17 | med | S |
| 6.8.3 | Every module stays within 24 GiB | 6.8 | 1 | astra-w17 | med | M |
| 6.8.3.1 | Record peak retained shard memory for all loads | 6.8.3 | 0 | astra-w17 | med | S |
| 6.8.3.2 | Record peak interior shard memory for all case groups | 6.8.3 | 0 | astra-w17 | med | S |
| 6.8.3.3 | Verify late and fold module peaks on the final closure | 6.8.3 | 0 | astra-w17 | low | S |
