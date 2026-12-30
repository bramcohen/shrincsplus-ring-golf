# Step E with a parametric prefix charge

The target is [InteriorHistory](InteriorHistory2752.md) §§3–6 and
[the review](InteriorHistoryReview2752.md). Reuse the seven modules
Replay, Transport, Match, Trace, Program, Bridge and Certificate of
[the history branch](https://github.com/bramcohen/shrincsplus-ring-golf/commit/fd8359741acec427f7ffbc6aa466c4f4abbd26bc).
Their layer-free State has 13 · 8 · 29 · 2 = 6032 elements. Date is
the path index. Keep the terminal redirect and the forward d to 0
local transition there. The remaining interfaces of interest are
Histories.Prefix.nonhead, slice_bound.paid and Slices.slices.

## One formula per extendible prefix

Fix a configuration, site y and earlier labels f admitting an
extension. Use the latest earlier site on each label, computed from
the prefix alone. Give eligible exit records a nonnegative allowance
a(x) totalling at most A, including the separate exit at its record.
Set e(l) to the sum of a(x) over records x with latest(l) = some x.
The order is injective, so two different labels cannot claim x.
Interchange the sums to obtain ∑ e ≤ A. This remains true for a
partial set of eligible records. For excluded labels E, charge zero
base. Otherwise charge L/q. The common upper envelope is

    w(l) = ((if l ∈ E then 0 else L/q) + e(l)) / 2048.

An excluded label has no live completion. Require the physical base
at a completed label l to cost at most L/q plus its own latest exit
credit in numerator units. The replay equality for latest transports
this single-record test to f. With d ≤ |E| and q ≤ L, Scaled gives
the budget (max(L−d,0)+A)/2048. Take L from basic only at a live
date, 1024 < u · 2^s. Impossible sites admit no extension, so no
budget there requires q ≤ L. In particular (16,4,6) is outside the
live branch. Matched heads still use the singleton predecessor rule.
The donor replay sets zero on dead prefixes and expands each choice
of excess exactly once into Assignment.amount.

## Whole fibres

Supply the resulting Prefix for each slice, compare its transition
mass to Model.total and apply the local matching cap. Use slice_bound
to sum the normalized draws. Assemble Slices before using full_of_slices,
quantifying over an arbitrary trace. For each block keep the compulsory
day outside the list of m extras. A compulsory day has factor one in
the extra divisor and extras use ranks 0 through m−1. Without it use
the undeducted first coordinate and ranks 1 through m−1, with the
empty list handled separately. These are the two Arrival laws. The
outer scale is restored once, leaving the reviewed 6,023,742 ticks
conditional on the same pair ceilings. No new numerical cap follows
from prefix replay alone.

## Cost and scope

Budget four to six new modules plus the seven reused imports. The
kernel checks one symbolic proof per lemma, with no reduction over
6032 states, 6032^12 traces or lists of concrete histories. A planning
estimate is 1–10 kernel seconds per new module (4–60 seconds total),
excluding dependencies, elaboration and queue time. This is an
unmeasured estimate. Large rational evaluation is outside the estimate.
Concrete word laws, chronological and exclusion data, schedule prices
and physical rows are parameters. In particular the local transition
comparison must hold simultaneously on the specified live fibre.

[ParamCredit](../../src/Uniform2752InteriorParamCredit.lean) proves
the simultaneous exit sum and Scaled envelope at a live prefix.

[ParamPrefix](../../src/Uniform2752InteriorParamPrefix.lean) constructs
Histories.Prefix from Local and Geometry. Local is requested only at an
extendible nonhead. Its transition test is for one completion at a time.

[ParamAmount](../../src/Uniform2752InteriorParamAmount.lean) produces
the actual Assignment witness, then compares it with Model.total.
liveRate requires strict support.

[ParamSlice](../../src/Uniform2752InteriorParamSlice.lean) packages
each active draw with its own history type and proves Slices.slices
from the positive draw comparison, transition data and matching cap.

[ParamTrace.stepE](../../src/Uniform2752InteriorParamTrace.lean) is
the marked trace conclusion for each of the 6032 states at each
boundary. RowsAt contains only supported traces. mandatoryRow keeps
the compulsory factor outside the factorial, ordinaryRow isolates
the first extra, and emptyRow charges one empty string. These laws
are available to establish the block localBound in TokenRows.
