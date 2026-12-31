# Audit of the H3 release majorant and output projections

**Verdict: sound on paper.** This covers HeavyGroupMajorant2752 at
d15b41f5a7, HeavyProjectedLoads2752 at 92cc58b4f and the endpoint
aggregation in HeavyLoadCuts2752. The new run_loss and numerical
certificates still require Lean. I have no kernel time or memory
measurements for them.

## Backward argument

Use centerFuture and credit at aa5d12e5a. In the following comparison
the continuation is the original rational onSet. For t past last,
natural subtraction in centerFuture gives centerBack at zero, whose
center test and terminal predicate ignore group. This also covers
the unbounded t in the proposed theorem.

Otherwise apply set_step. In expand the reset on both sides sees
the same count and busy, so at start the outputs agree and away
from start the group inequality persists. In State.total the
nonfresh case is independent of group. In the fresh case set P
to the selected rate and V to the virgin rate. P ≥ V since the
first term of point is common and the virgin floor is zero.
At size x the increment on changing stale from a to b is exactly

    (min x b − min x a) (P − V).

The step 6 to 7 is valid because 12 ≤ lanes. Both slot counts,
the subtraction for a repeated class, the checks and shifts are
unchanged. Thus even for pairs each coefficient increases weakly.
Pair the terms in expand by their enumeration indices. This
avoids any injection problem for repeated masks. In particular
a zero coefficient contributes zero. In Uniform2754LatePrefixStep
the multiplier depends on the marks and check, unchanged here.
The targets differ at most by ordered group fields. Apply induction
to their continuation and set_nn to justify the product comparison.

For d15b41f5a7 use this move comparison at the reset output,
before taking rates. Applying onSet_group_mono to the input at
that date alone would fail to justify the change because reset
would erase it. For 92cc58b4f apply onSet_group_mono at the **next**
date on the output instead. The low-bit projection works at dates
37 and 41 since the terminal extra test is disabled and each
subsequent flag exponent is positive. The two pending activation
coefficients add to 4 or 15 and only the idle alternatives inspect
serves independently. Both ordered cross pairs have added count
one, the same check, and denominator shift 96 before thinning.
These identifications hold in each price column separately.

In HeavyEarlyCredit2752.fund the omitted mass belongs to the
incoming layer. Charge it there with the old continuation bound.
For retained terms compare to the exact rational step before
rounding and use value_collect after summation. The phase-zero
projections do not occur within the pooled pair at phases two
and three. In double use both budget recurrences and no second
discard. Neither count validity nor pending weight depends on
the changed group or low flag bit. This proves the same credit
invariant for the modified schedule. In particular it does not
compare rounded layers termwise after collecting destinations.
The mask at a shared reset is constant across the eight dates.
Bit clearing occurs at 28 or 32, after the corresponding prefix
has been saved for the odd run.

## Aggregation and independent checks

At j with First, choose a missing Immediate bit b from the old
sample. The two parents of the sibling exclude both a fresh
GoodSend and a direct visit at j+1, by using opposite and actual
directions respectively. The parents of its b-child are the
sibling itself and otherPar. Exclude only the latter additionally
at j+1. The three unconditional bounds on the independent fresh
ticket cost 3/2048 even when their events overlap. The last date
accessed is 44. Old positive witnesses, including those under the
universal quantifier of Guard, survive the injection. This checks
the increment with denominator 2045.

I ran the checked Boost evaluator at 92cc58b4f. I reconstructed
the older evaluator separately from that version by moving the
mask loop before stale, keeping the low bit, and undoing both
activation mergers. I used the same rank and date pricing routine,
including nine separate ceilings per date. In table order the
two 72-date raw transcript hashes, including line endings, are

    650db4ac74829eca72a27b879107fd653832ddcf1537a58c0dc63ed12b02dece
    8542deb77412b13445085a5c0283f642be48ea089f326179bac19c8b7d376f33

Independently of the evaluator's weight ratios, for each group
[a,b] and recomputed endpoint C I read the pooled integers P from
Alias29Pooled and checked both strict lower and weak upper bounds

    (charge − 1) D < Σᵢ C P[i] 2048^(b−i) 2045^(i−a) ≤ charge D,
    D = P[b] 2045^(b−a).

| Width | Loads | First C | First charge | Projected C | Projected charge |
|---:|---:|---:|---:|---:|---:|
|16|29–30|19358583|77559961|19357683|77556355|
|32|29–31|5888821|67912144|5888280|67905905|
|16|31–33|2323319|34647365|2313675|34503545|
|32|32–36|182674|26345184|181999|26247835|
|64|29–37|934|9978656|918|9807716|
|16|34–39|13692|13315647|13562|13189220|
|16|40–45|93|181706|93|181706|
|32|37–45|109|6268130|109|6268130|
|64|38–45|72|1111053|72|1111053|
|Total|||237319846||236771465|

Adding the common bill gives 112772541429/158334976 and
56344867949/79167488 µG respectively. Both are below 713.58.
The first count was 33599420 runs and the projected count was
23157000. These are operation counts only.

The intermediate replays also matched. Moving only the projection
gave 236773921 ticks and 33578866 runs. Clearing the low bit as
well gave 236771465 ticks and 28658337 runs. Both raw hashes agree
with the corresponding lines in HeavyProjectedLoads2752.
