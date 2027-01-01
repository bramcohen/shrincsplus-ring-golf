# L.3.2 audit of corrected book selection and tail guard

The two reported corrections check out at
`6d36b31dc26d136689bb018ecdc241c2c947f2d5`.
The overall date-and-ledger assembly is **OPEN** at this revision.
The recorded declaration
`Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers`
does not occur in the tracked Lean sources. The closest theorem
`Certificate.bound` consumes the physical dates, priced slices
and evaluated recurrence as fields of its input certificate.

## Corrected representative

`Uniform2752InteriorJointLedgerBuild` now chooses representatives
0, 1, 2 and 8 for blocks 0, 1, 2–7 and 8–10 respectively.
The corresponding radix and lookup pairs are (255, top),
(255, second), (1445, middle) and (2025, last). The two
equalities `bookOf_radix_eq` and `bookOf_lookup_eq` reduce
precisely those cases. In particular index 1445 belongs to
the corrected uncompressed alphabet for block 8.

Both `bookProfiles` and `buildMaskIn` in the core matrix path
take this representative. On the tail path `blockAtoms` uses
its radix and rank token, and `rawTailStep` uses that same
radix in the count-to-weight denominator. Thus the correction
reaches both the counts and the denominator. The fixed
`buildTailIn` limits are independent of the representative.

## Tail guard

I independently enumerated the actual guard loop over
the three entering limits, both support cases and both
force cases. At each point I checked the divisor against
the decimal mass from the Lean source. It equals
`2^416 * 14!`, whose two-adic valuation is 427.

| Before limit | Center k | Maximum e | Maximum 4e + 17m |
| ---: | ---: | ---: | ---: |
| 33 | 29 | 42 | 406 |
| 18 | 7 | 43 | 410 |
| 12 | 4 | 34 | 374 |

Here e = c + m + forced + max(0, c − k). The actual
divisor is `2^(4e + 17m) * m!`. Both the power of two
and the factorial divide the factors of the mass in the
same order, so their product divides the mass.
This confirms the handoff's replacement argument without the
former uniform product of valuation 533. It proves the
tail divisibility guard under the installed entering limits.

## Remaining dependency

`L.3.3.4` supplies a conditional first-face architecture.
The book identities and tail divisibility take care of
specific M13 inputs. The physical matrix comparison, active
site bounds needed for the packing guard, successful mask
and core construction before the `getD` defaults, and
the corresponding dates and row payments still need
their producers. The 75-pair numerical bound must also
be checked on these corrected book definitions before
taking credit for the physical interior total.

Census 6.2.2.6 and 6.2.2.12–13. Source inspection and exact
integer enumeration only. No VM or axiom result was checked,
and the audit adds no Lean source or certified value change.
