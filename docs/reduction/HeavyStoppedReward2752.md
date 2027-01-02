# A common stopped reward at the heavy certificate boundary

## Exact result required by the build

On the existing pin, LargePort.heavy_of_retained
starts from four pointwise fields. The final
proof uses them only to obtain three sweep
totals by width, the first and middle totals,
and the total for dates 36 through 43. This
provides a boundary at which a different
certificate could avoid the old pointwise
prices.

There is also a single exact target. Write
H = 2^20 · 10^6 · largeBill (during deepRate).
By large_cut, H is the sum on the existing
live width/load pairs of W(k,q) multiplied by
unionProb(k,q). For a fixed pair use
deepSum_ind to identify that probability with
the expected indicator of the unique selected
date below 44. An outcome with no selected
date contributes zero. The existing proof
checks H ≤ 520025277. A replacement proving
that inequality supplies the same final
heavy bound by coreSplit, both_le, and the
same numerical comparison in hH1_of_rows.
This statement does not depend on a revised
credit or an intermediate bill cap.

## Preserve the spill obligations in an upper recurrence

If the new recurrence counts only retained
outcomes, it must add their existing omitted
mass estimates. The following gives the
exact bridge to the six original consumers.

1. For each width, on q ≥ 46 use the retained
   regular-event indicator and sweepCharge.
   In sweep_unrestricted take t equal to the
   weighted retained estimate plus its charge
   as in the theorem's left side. The premise
   is reflexive. Sum on live rows to obtain
   the three regular totals. Keep sweep_row
   for their comparison to the union total.
2. For q < 46 count the retained selected-date
   indicator on dates 0 through 25. Duplicate
   counting is excluded by deepSum_ind.
   Take t in early_unrestricted equal to the
   weighted retained mass plus weighted spillS.
   Sum the resulting row inequalities.
3. On dates 26 through 35 use the retained
   indicator and the existing unrestricted
   comparison. Add the total for W·middleSpill
   exactly once, using spillTotal ≤ 21242 if
   that comparison is retained.
4. On dates 36 through 43 count the selected-date
   indicator without the retained filter.
   Sum on all live pairs below 46. No pointwise
   dateCap is needed if this total is certified.

The resulting six aggregates are sufficient
for the proof body of LargePort.heavy, with
the same pointwise reflexivity on rp and
keepAll as in the current call. This removes
the need to recreate firstPrice, midPrice
and dateCap as theorem premises. The proofs
of their replacement aggregate inequalities
are still required.

## Finite recurrence contract

A single probability calculation can carry
multiple terminal rewards under one stopped
law. At a terminal state take the appropriate
selected-date and retained indicators. At
an internal state take the exact probability
weighted sum of the successor rewards.
Linearity of the finite averages gives each
original expected indicator as a component.
One may also carry a scalar weighted sum of
components when the fixed weight and the
spill terms are accounted at the root.

To make this a smaller certificate the state
summary must determine the conditional mass
of each summarized successor for all full
states with that summary. Alternatively, a
verified nonnegative dominating row suffices
for an upper checker. The summary must also
determine the terminal rewards, including
the retained predicates. Well-founded
induction then proves the common recurrence:
each edge reads an already bounded successor,
and the checked mass row bounds the sum.
A sampled histogram of successful outcomes
cannot supply the conditional transitions.

Combine rewards and routing coefficients at
the exact fixed law. Later maxima and directed
roundings still need their original one-sided
comparisons. For example, max(1,0) + max(0,1)
is 2, while the maximum after combining the
two coordinate vectors is 1. The latter
cannot stand in for a proved upper bound on
the sum of the two maxima.

This connects a possible common checker to
the actual heavy consumer. It still needs
a concrete summarized transition law for
Sweep, First, Middle and Final. In particular
the algebra by itself does not show that the
S1b tables or the final slabs leave the
closure. Assign zero packed credit to this
boundary alone. The installed image and
final 71358/100 bound are preserved.
