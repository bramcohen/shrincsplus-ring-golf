# Retained list audit at 39ee4d59e

The argument for 6.1.4.1 passes on paper with the source and
replay hypotheses of LowBillAll. Use 275c88ebb for the Lean
targets, including sourceCuts (the definition in
the SourceWalkGrid file). The note branch alone lacks that file.

## Exact integer

In SourceWalkExact strengthen the induction at b to quantify over
all kernels F before stepping. The predecessor at b=0 fails the
guard, so mass 1 is zero. For each b=1,…,6 instantiate the previous
identity at ordinaryStep u b q F. This uses the second input bit
true only on the states weighted by M_b. In contrast the new
ingress starts with false,false, as seen in RetainForwardUnit.
In both expansions the successor has second bit true. For a fixed
successor z the two contributions to its coefficient are

    ∑ a, M_b(a) Ordinary(b,a,z)
    factor b · ∑ s, P_(b−1)(s) Start(b,s,z).

The second expansion needs the storage and decoding premise for
the original marked states in each young fibre. Taking one copy
per distinct young image after decoding would lose multiplicity.
By unit_eq and positivity, factor b is exactly the ratio of the
first unit to the current unit. This gives M_(b+1) by finite sum
exchange, with no division of the continuation. At 7 substitute
terminal with offset false. RetainPosition.numerator at zero uses
offset true, false,false and start of the full state, giving the
other summand with factor 7. Commutativity now gives total = Z.

## Comparison audit

I reran AuditWalkLimits2752.py against the note's data. All 69
bounds pass, with least relative slack about 7.53e−13 at (22,32).
I also regenerated the 27 large-load cut pairs, checked equality
and reproduced the Walk digest b20fb2cc…12f7c. The dispatch changes
at t=19 and defaults to cuts28 only at t=27 on the remaining range.
For upper digits A,B,C bounded by the limits, their sum is below
the radix so all three slots extract exactly. For actual digits use
the three transitive inequalities before applying check_iff.

DirectGroupedLimits checks the pinned digest and matches each cap
to pairTicks[q−1]. Multiplying its floor bound by the same natural
directDen preserves the transferred inequality. Thus q=3,…,5
use one comparison and q=6,…,28 use four each. This supplies both
guards even at q=6, addressing the gap left by the earlier probes.
I reviewed the direct conversion without recomputing the grouped
input or joint digest. I did not rerun the full Walk evaluation
or validate a Lean certificate.
