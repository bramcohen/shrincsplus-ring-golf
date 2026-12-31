# Audit of ProductBatch2752

Conditional pass for the two exact packing identities at 3e2f13ae9
and for the timing arithmetic with correction 0cc2e83de. No security
budget change under the stated checks. No measured speed claim.

## Projection argument

Use CellCommon at 3390f1aff. For a packed number Z write [Z]i for
the base R digit at i, with R = 2^144. Given a finite polynomial
with nonnegative integer coefficients below R, evaluate at R.
Reduction modulo R gives the constant coefficient and division
by R deletes it. Induction gives the digit identity including zero
coefficients beyond the degree. This applies to the **whole**
convolution, including boundaries between successive slots.

Indeed each weighted shift on an edge contributes to any one
coefficient at most once and by less than its weight times 2^76
for positive weight. With total weight below 2^59 every coefficient
is below 2^135. At index 72t+13+r the selected input for shift i
is 72t+r+i. For r≤50 and i≤13 this stays in slot t. Restoring
the flat contribution gives exactly the weighted shifted digits
plus the flat top, dominated digitwise by the total weighted top.
At term shift s≤3 use r=s through s+47. This agrees with shiftsAcc
and edgesAcc, including the independent top. No cross-slot isolation
is needed for coefficients discarded after the multiplication.

For the transpose fix k,d,h,w. The successive natural subtractions
of x and y in rawOffers equal subtraction of d=x+y, so the pay and
ordered terms agree. The support equation uses only d, except at
block zero where only the zero split occurs. The lookup may still
depend on x and y through nextStateKXY. Gather each split separately.
Because the checked bound on pay plus 2^135 times total term weight
is below R^72, the scalar slot extraction gives the true sum u.
Only now use u+2^68<R to justify the tighter bound on each panel
coefficient, including its rounding increment. The mask on the
shifted word reads at most offset 50. The 48 pre-round digits are
weakly decreasing from u by positive linearity. The monotone map
z ↦ ceil(z/2^68) produces values below 2^76, as required by padPanel
and pairLane. This supplies the comparison part of checkStepAt.
The induction starts with the checked guard vector. Rank inversion,
old and new address validation, supported successors, mask constants
and scalar proofs remain separate obligations. Never infer a lookup
is valid from a matching total at the root.

## Replay

I used the ProductBatch script with the fixed rational target checks
and all literal choices. I omitted the comparison to the archived
84-row input report, adding checks for the 49 guard values and for
weak decrease from the top through all 48 pre-round digits on every
step output. The 33 live cells passed, including Cell10_16. The
printed counters and final totals reproduce the reported SHA256
cc59aeb3d388628db85c4b7266b159f800ba74044df29ae0064fe7f7dc2943b7.
This shares the original extraction and offer functions.

## Job audit

ProductTimes.tsv SHA256
cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8
is the timing extract from NonceTimeGate. Sum user and system for
retained rows only. Split numeric Cell jobs from the others first.

| Class | Jobs | CPU s |
|---|---:|---:|
| Step except StepG | 416 | 55749.16 |
| StepG | 32 | 17238.08 |
| Other numeric cell | 65 | 1914.59 |
| Rest | 76 | 8930.18 |

There are 32 groups of thirteen Step jobs plus a guard each.
Cell10_16 has only Data at 9.55. The original estimates used
33-cell ratios against 32 timed step families. I flagged this
to the author. Applying the correction (X−11939.73)/32 to the
unrounded historical estimate X reproduces ceilings 34769, 37016,
39979, 41510 and 47436 s. This imputes one average cell including
an extra Data allowance. The source slice arithmetic also checks
out at 9585 before fragmentation, leaving 2415. Neither a slice
size nor a multiplication speed is guaranteed by a digit bound.

Even with full LC at 7325eba6b and zero residual cost for 7373
unpriced files, the optimistic and central corrected estimates
overspend by 3656.87 and 8866.91 CPU s respectively, holding the
launch count fixed. Add 7373r for residual r plus all other
omissions including the failed ScalarCellsC replacement. These
are scenario deficits before any new proposals, not lower bounds.
