# CERT.3.2.6.1 through CERT.3.2.6.4 stage price audit

All four implications are **SOUND as conditional stage price reductions**
on source inspection at `4c3706104e333653db61cee4717c76b72638bbec`.
The module is `SignLogCapMomentStages2752` and the namespace is
`Alias29.U2752.LogCap.Price`. The corresponding keyed-transcript statements
at `b3a4551ff4f645728c7d498c24fd7bba2b659f4f` use the same proof. The
physical stage laws remain open. No VM build or axiom output is claimed.

## Statements

Each theorem fixes the concrete sign trace, message, cut, level, scan
transcript cell and width, then uses the indicated subevent of that cell.
The event common to the four rows requires the specified transcript, the
live level and a fresh selection of that width.

| Leaf | Theorem | Additional event conditions | Charged cost and pass continuation | Hard block cap | Failure mass cap relative to event |
| --- | --- | --- | --- | --- | --- |
| CERT.3.2.6.1 | `hstage0_of_coupling` | Fixed τHT0 and successful stages 3, 2, 1 | Owner, `priceQ 154` | `widthBlocks (widthIndex w) + 1250000` | `stageFailQ 0` |
| CERT.3.2.6.2 | `hstage1_of_coupling` | Fixed τHT1 and successful stages 3, 2 | HT0, `y0AtWidthQ j w` | 1,870,411 | `stageFailQ 1` |
| CERT.3.2.6.3 | `hstage2_of_coupling` | Fixed τHT2 and successful stage 3 | HT1, `y1AtWidthQ j w` | 2,210,765 | `stageBadQ 2 + stageVetoQ 2` |
| CERT.3.2.6.4 | `hstage3_of_coupling` | Common event | HT2, `y2AtWidthQ j w` | 2,100,739 | `stageBadQ 3 + stageVetoQ 3` |

The left side of each bound is the stage cost moment weighted by the
pass continuation or the common failure continuation
`nextValAt quotes15 j`. The right side is the corresponding
`y0AtWidthQ` through `y3AtWidthQ` times event mass. The last row
uses the larger event given by the scan transcript and the class
selector at `q₀`. It explicitly assumes inclusion into that event
(`hsub`).

## Argument

On the entry event, the three cases are good success, exceptional
success, and failure. The good-success weighted moment is bounded by
`hcouple` and the ideal moment theorem. The owner case uses the finite
ideal spaces, residue balance through nine bits and the acceptance mean
specified in `hcouple`. The HT cases use the supplied density b in
`[0, htResidueDensity]` and apply the HT0, HT1 and HT2 price lemmas at
898,520, 1,090,041 and 1,328,199 offers respectively. These are the
arguments of their geometric means in the `hcouple` hypotheses.

The pointwise hard cap bounds the cost powers on both remaining cases
since `blockRate BUDGET_SIGN ≥ 1`. The exact hard prices bound those
powers, using `zWidth w * priceQ 1250000` for the owner. Multiply the
hard price by `stageBadQ s` for exceptional successes and by the
row's failure mass cap for failures. The two continuations are
nonnegative, so their weighted sum preserves the inequalities.
The resulting coefficient is the definition of the corresponding
`yAtWidth` value after normalizing casts. The nested indicators match
the combined indicators by pointwise partition. For HT2 the final
enlargement to the class selector event uses `hsub` and nonnegativity
of `y3AtWidthQ`. Empty fibers are allowed throughout.

## Checklist edges and open inputs

The recorded premise IDs for each row are `CERT.3.2.1`,
`CERT.3.2.6.H`, `CERT.3.2.6.B`, `CERT.3.2.6.F`,
`CERT.3.2.6.S`, `CERT.3.2.6.C`, and also `CERT.3.2.K` for
the HT2 row. Source inspection gives the following correspondence.

- The hard-budget producer at `829402f9927b6baf62f347a7fef0a6c95088acda`
  is in `SignLogCapMomentStageBounds2752`. The usable lemmas are
  `owner_whole_cache_hard_le`, `owner_first_list_hard_le`,
  and `ht0_hard_budget_le` through `ht2_hard_budget_le`. Their caps
  match these four statements. They still require the physical fee
  decomposition and component bounds for the chosen stage times.
- The exceptional-success and failure producers at that SHA are
  `hbad_of_four_defects`, `hfail_01_of_five_defects` and
  `hfail_23_of_five_defects`, also in `SignLogCapMomentStageBounds2752`.
  Their conclusions match the required caps on specialization. The
  concrete event covers and separate fiber-relative mass bounds are
  hypotheses of those producers.
- The coupling input is an inequality on the actual entry event and
  actual charge, with the ideal law on its right. The source price
  lemmas bound the ideal law. The checklist's coupling leaf has no
  recorded producer SHA. Neither balance of an ideal array nor an
  unconditional bound on an event gives the required physical
  fiber-relative inequality by itself.
- The HT2 inclusion can follow from the selector part of the same
  `hclass` needed by the adapter, with the same class transcript.
  The keyed-prefix results supply ingredients, and the actual class
  identification is still needed.
- `hstop_of_collapsed_times` supplies stopping facts to the parent
  adapter. None of these four reductions takes a stopping premise.
  Keep the stopping edge on the adapter, or name an upstream producer
  that actually consumes it if using a transitive staging view.

The module header advertises a section and theorem
`hfresh_w_of_couplings`. At both audited revisions the module ends
after the four reductions and their axiom-print directives. The audited
conclusions match the parent adapter's four inputs when supplied on the
same trace and with the same stage data.

Census 7.8.5.5.1–4 and 7.8.7. Certified value and Lean source deltas
are zero. Build time unmeasured.
