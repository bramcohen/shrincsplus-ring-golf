# Chain and Front first-pass audit

Read against cee444f0a except for the SelectionCheck interface at
2a54a2d0d. Pass means the stated argument works on its stated domain.
Each exact substitution adds 0 μG. A bound keeps the existing cap only
under the listed conditions. No build, timing or integration credit.

| Paper at revision | Claim | Verdict | Note |
|---|---|---|---|
| ChainAge 4786fa8d5d | Repair clock, Warm paired step | Pass | For positive r the two thresholds on release blocks are 3 and 4 even with truncated subtraction. Advancing needs r ≤ t. Keep release equality separately. Warm keeps both marks, n < k, all j through live+n and the same row chooser. At the top, soundness needs z = 0. Leave fallback intact. |
| ChainLate 1fab0ef567 | Exact Sat fold | Pass | For j=s=6 the depth-one cap gives min 4 (up4 1) = 4 versus min 4 (up4 0) = 0. This refutes raw age erasure only. The pool starts at 11. Appending t applies advance at 10−t last, including the initial b=10 step, both roundings and +12. No transfer of the separate physical bill. |
| ChainPrice 13a6c44076 | Occupancy telescope | Pass, conditional billing | Expanding gives current spend minus next spend. The exact f contributions cancel, including at D=0. Signed data suffice for equality. Coverage needs every action and nonnegative propagation. Keep predecessor charges, seed, and f slack if present. Apply original ceilings per billed entry to both totals. No free arbitrary merge follows. |
| ChainHybrid 9409d621b7 | Masked walk between exact and certified pages | Pass | nextTagged transfers only valid true-lane comparisons. At zero use first. At a dropped successor use later, at a kept one use the same child column m. More kept rows lower the bound through m=6. Neither launch nor the false lane is replaced. |
| ChainPacket 92630c1059 | Both tariffs by countdown | Pass | Remaining 0,1,2,≥3 give ceilings 1,2,4,8. Repeated clipping works because the ceiling cannot increase. Require nonzero released offset, including at expiry where offset zero would pay 4 instead of 1. Keep pending, centered, prepaid credit and uniqueness distinct. |
| ChainPeak d069ce81b0 | Cheapest keyed offer preserves peak | Pass | Tag, exact date and distance fix membership in the requested tag and fix the numerator. Zero covers empty and nonpositive cases. Positive credits permit minimization for positive terms. Keep slot-zero restrictions and both uses of away in ceilingRates. |
| ChainResidual d929079500 | Scalar bound, Bins swap, Prefix move | Pass | After j draws use k+j, even when thinning leaves fewer. Scalar transfer needs the nonnegative tower and upper quote. Bins folds the c,d block first and addSecond commutes the blocks even for signed coefficients. Prefix clears the last tag at zero. Overflow and physical price obligations stay separate. |
| FrontReach e8d22b8ee6 | Ordered path equality | Pass | The minimum includes stopping. Relaxing only the lower bound preserves every feasible child. A rejected old child with a completion would contradict lower_le. Ordered flatMap keeps multiplicities. Exceptions and deletion stay downstream. |
| FrontMenu b2e03c189a | Trim and collect after profile maxima | Pass | Keep the full deletion key until menu formation. The i > h branch sums zeros. Within range the sublist membership direction and pointwise cap give opposite inequalities, outside both are zero. Trim must preserve the queried coordinate, with identity available. Fees distribute before the unchanged rounding. |
| FrontSelect dcecb0e917 | Shared monomial lookup and row test | Pass, example caveat | A missing index decodes to the empty exponent list with value 1. Coefficients stay local. Only a positive-degree empty column is automatically true. Keep both direct checks and require decoded-table equality and dispatch. See below. |

The zero-fee example in FrontSelect distinguishes the column predicate
alone. Positive dated spots already fail the direct tests at fee zero.
For an abstract row passing both direct tests, take dated spots 1 and 1,
donors both 2^25, fee 2^72 and one zero-degree column with no entries.
Each direct test is equality at 2^97, yet the column requires
2^129 ≤ 2^128. This is a test of the arithmetic, with no claim that
such a row occurs in the supplied tables.

Replayed the published scripts and matched the stated summary SHA-256
digests (prefixes below). Packet afb93c88 covers 21,648 observations
on the restricted domain. Peak cb9e6357 covers all 44 dates. Reach
215fc272 preserves 42,806 paths before exceptions. Menu 8b87ce70
keeps 5,785 terms. Prices 47386da8 covers 4,284 coordinates at
2a54a2d0d. Selection c7da9cac covers 10,134 rows at e9265d769.
These replays check data, leaving kernel verification separate.
