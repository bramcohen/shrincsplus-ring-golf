# Six sparse transitions at 2,752

Use the same batch representation for both initial entries and ordinary
outputs. At step b, read each state through its continuation, add the
new mass prescribed for b, and emit a list of weighted next states.
The list need only dominate the unrounded sum on the actual input to
this step. A two-stage expansion can therefore combine equal intermediate
keys before emitting any next states.

For b from 1 through 6 use the radix sweep at unit advanceUnit(u,b,q,1).
The first batch is empty. The [forward trials](RetainForward2752.md)
use this same rounding location. Combining keys exactly before division
does not change those trials. In the presence of unmerged duplicates
the rounded total can increase, so the final numerical comparison must
use the actual replay.

For the proof apply the sweep inequality to the emitted list with
the continuation as price. Transitivity gives the natural forward
inequality. The last batch contributes its value at the terminal price.
Add the first-position numerator, then apply the joint width budget.
This leaves one unrounded expansion obligation at each reachable batch
and one integer mass bound per width. No ordering or completeness
predicate on the list is assumed.
