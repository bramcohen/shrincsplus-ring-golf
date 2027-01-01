# L.4.6 pooled late fee assembly audit

**Verdict SOUND for the source certificate chain.** I checked
`Uniform2752LateProductFastDP.weightedIncompleteFastDP` at
`0f2ed543ee` and `b12e999b10`. The root and its check,
proof and core files agree between those revisions. At the
latter revision the core's direct `Uniform2754LateProductCache`
dependency supplies fastPeak.

The single Boolean certificate checks loads 7 through 28,
widths 16, 32 and 64, and channels 0 and 1. Its 132 cases
are exactly the domain of `RootBound`. The conversion takes
list index `n - 7` and the corresponding one of six
conjuncts. It supplies the width and load bounds and the
same channel to each call of `checkTripleDP_sound`.

A triple check requires the eight proposed bank validations,
the seven adjacent-bank link equalities and ordinary fits,
and the final factor fit. In the successful branch it bounds
the computed block-zero cost by
`(price n u c + 1) * (u^n * 2^20)`.
The soundness proof constructs the recurrence allowance from
the block values and turns the integer inequality into the
root charge comparison. Its normalization divides the
effective average by `u^n` and the `2^212` fixed-point scale.
The checked factor of `2^20` leaves the stipulated root
denominator `2^192`. The proof pays the successor and final
terms using the checked conditions before taking that average.

The root bound is consumed by `amountPaid` on an upper cell
at load `x.2.val + 1`, with `c < 2` and the same width.
`mappedDay` applies it at date `32 + c`, along with the
degree-level cap comparison for that channel. The final theorem
uses precisely the two mapped day bounds and the numerical
sum checked by `incomplete_of_days`. Its rational target is
`pooled incomplete ≤ 384789314`.

`fastDP_132_ok` is itself a `decide +kernel` certificate.
The source wiring and integer normalization are confirmed here;
the expensive Boolean and final numerical sums were not rerun.
The root, check and conversion include axiom print commands.
No VM or axiom report was obtained during this audit.
