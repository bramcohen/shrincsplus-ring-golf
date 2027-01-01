# L.3.2 book repair and ledger evidence audit

**Verdict SOUND for the local book repair at
`6d36b31dc26d136689bb018ecdc241c2c947f2d5`. The full ledger
leaf remains open.** The checked source revision defines
`jointLedgers` but contains no declaration named
`source_check_dates_and_ledgers`. The intended M13–M16
modules still appear as a transcription plan in the handoff.

## Book selection

The four branches of `Paths.lookup` use blocks 0, 1, 2–7
and 8 onward for top, second, middle and last. Their radices
are 255, 255, 1445 and 2025. The revised representative
function picks 0, 1, 2 and 8 in these branches. It stays in
the same branch for every block, including blocks 8–10.
Both declared equalities, `bookOf_radix_eq` and
`bookOf_lookup_eq`, follow by these four cases.

`buildMaskIn` reads the representative radix,
`buildMatIn` reads the representative profiles and
`blockAtoms` uses the same representative for its exact
rank law. The patched radix and lookup therefore identify
these representative parameters with the intended original
block. The incoming and outgoing centers still use the
actual block indices through `Boundary.centers`. This
does not require replacing a state center by a book enum.

## Tail and packing evidence

I evaluated the integer bounds in the corrected
[M13TailExactHandoff2752.md](M13TailExactHandoff2752.md) from
the source constants. In each row I enumerated zero and
nonzero support, zero and nonzero force, the actual c
range and the resulting m range before any skipped branch.

| before bound | center | Maximum e = c+m+f+(c−k) | Maximum d = 4e+17m | Pairs tested |
| ---: | ---: | ---: | ---: | ---: |
| 33 | 29 | 42 | 406 | 899 |
| 18 | 7 | 43 | 410 | 589 |
| 12 | 4 | 34 | 374 | 403 |

The subtractions here are natural. The enumerated maxima
confirm that `2^d * fact m` divides the concrete mass
`2^416 * fact 14`, since d is at most 410 and m is at most
14. This supports the corrected `tailExact` argument for
the exact three `buildTailIn` cases. The correction is
present in the handoff. It is not yet a new guard theorem
in this commit.

The arithmetic also confirms
`coreK.den = 4096 * 360360 * 32^14` and
`8 * coreK.den * 2^320 < 2^424 < 2^431`. The packing
argument in [JointCorePackingAudit2752.md](JointCorePackingAudit2752.md)
uses this together with its site-rate cap. The actual rates
still need that bound on the intended finite family. The
physical core/tail comparison, crossed row bound and
SourceCheck date and ledger construction remain distinct
obligations.

This audit records no VM check or axiom validation.
