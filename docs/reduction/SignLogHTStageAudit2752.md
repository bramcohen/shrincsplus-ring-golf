# CERT.3.2.6.2–4 HT stage bound audit

**Verdict SOUND for the conditional stage inequalities.** I
checked `hstage1_of_coupling`, `hstage2_of_coupling` and
`hstage3_of_coupling` in `SignLogCapMomentStages2752` at
`4c3706104e` and the keyed revision `b3a4551ff4`. The following
constants were compared directly in the stage, HTPrice and HTCouple
sources. The hard work column lists the hypothesis on each
active sample.

| Leaf | Stage | Setup | Ordinal offer count | Hard work | Tree price tables |
| --- | --- | ---: | ---: | ---: | --- |
| CERT.3.2.6.2 | HT0 | 570411 | 898520 | 1870411 | T0.c8, T0.c8 |
| CERT.3.2.6.3 | HT1 | 917683 | 1090041 | 2210765 | T1.c9, T1.c16 |
| CERT.3.2.6.4 | HT2 | 570411 | 1328199 | 2100739 | T2.c8, T2.c8 |

## Stage estimates

The HT0 bound is on a fixed HT1-end transcript with the initial
fresh class and previous two successes. The HT1 bound is on a
fixed HT2-end transcript with the initial fresh class and previous
HT2 success. The HT2 bound starts directly on the initial active
fresh class. In all three stages that same event limits the
success, defect and failure integrands and gives their common
mass factor. In the keyed revision the initial transcript in
each of those tests is the same key-aware transcript.

For stage k, the coupling estimates the successful good term by
the corresponding ideal salt-step moment with multiplier b.
The matching `ht*_salt_step_density_bound` uses
`0 ≤ b ≤ htResidueDensity` and the exact setup, offer count and
tables above. It bounds this coefficient by
`ordinaryPrice k * CountScreen.data[k].multiplier / 10^10`.
The successful bad part is capped by `hardPrice k * stageBadQ k`.
The unsuccessful part is capped by `hardPrice k` times
`stageFailQ 1` for HT0, and times
`stageBadQ k + stageVetoQ k` for HT1 and HT2.
Both hard coefficients use monotonicity of the block-rate powers
at the displayed hard work cap.

The two successful parts take the preceding width-dependent
continuation quote, and the failure part takes
`nextValAt quotes15 j`. These are nonnegative. Thus the
pointwise partition and expectation estimates give exactly
`y1AtWidthQ`, `y2AtWidthQ` and `y3AtWidthQ` by their defining
recurrences. The HT0 and HT1 nested tests are the conjunctions
used in the coupling. The HT2 conclusion enlarges its right-hand
mass using `hsub`, which maps the active fresh width-w class
into the initial transcript class with the specified physical
selector. Enlarging that mass is valid since `y3AtWidthQ` is
nonnegative. The proof needs only this direction. Each inequality
is unnormalized and includes zero-mass classes.

## Remaining physical application

The corresponding `ht0_hcouple_concrete`,
`ht1_hcouple_concrete` and `ht2_hcouple_concrete` conclusions
match the displayed moment with `b := htResidueDensity`. Each
requires a disjoint cylinder partition of its exact active
stage event, a valid carry value per cylinder, and domination
of physical cost by the exchanged ordinal cost for every
initial ordinal array. The supplier uses the same success and
Good predicates as the stage terms. The hard bounds and two
defect estimates have to use this same physical event and
cost. The stopping comparison in CERT.3.2.6.S is supplied to
the outer bridge, where the continuation fee is compared with
these priced stages.

For HT2, supplying the same `hclass` as the outer bridge is
enough for `hsub`. Its address, mark and failure history identify
the actual selector exactly as in
[SignLogFreshConcreteAudit2752.md](SignLogFreshConcreteAudit2752.md).
A transcript ending before the scan reply does not in general
give a cylinder for the active fresh event. The installation
still needs the stopping and coverage facts in
[StagePrefixWitness2752.md](StagePrefixWitness2752.md), including
a schedule with correct accounting of the physical reads at a
double tip. The numerical density estimate applies after those
physical hypotheses are supplied.

This audit records no VM or axiom result.
