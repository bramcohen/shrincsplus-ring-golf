# Source audit of the capped signing-moment stages

CERT.3.2.6.0–4 are **SOUND as stated** by independent source inspection. The
audited declarations are in `Alias29.U2752.LogCap.Price`. The table gives
their pinned revisions and the mathematical premises at the Lean boundary.

| Leaf | Pinned declaration | Premises and conclusion |
| --- | --- | --- |
| CERT.3.2.6.1 | `SignLogCapMomentStages2752.hstage0_of_coupling` at `4c3706104e` | On a fixed `τHT0` fiber after HT2, HT1 and HT0 success, the balanced owner comparison, whole-fiber cost bound, exceptional success mass and failure mass imply the moment bound with coefficient `y0AtWidthQ j w`. |
| CERT.3.2.6.2 | `SignLogCapMomentStages2752.hstage1_of_coupling` at `4c3706104e` | On a fixed `τHT1` fiber after HT2 and HT1 success, the HT0 density comparison, whole-fiber cost bound and two mass bounds give `y1AtWidthQ j w`. |
| CERT.3.2.6.3 | `SignLogCapMomentStages2752.hstage2_of_coupling` at `4c3706104e` | On a fixed `τHT2` fiber after HT2 success, the HT1 density comparison, whole-fiber cost bound and two mass bounds give `y2AtWidthQ j w`. |
| CERT.3.2.6.4 | `SignLogCapMomentStages2752.hstage3_of_coupling` at `4c3706104e` | On the scan transcript fiber, the HT2 density comparison, whole-fiber cost bound, two mass bounds and `hsub` give `y3AtWidthQ j w` times the mass of the transcript and physical fresh-width event. |
| CERT.3.2.6.0 | `SignLogCapMomentFreshConcrete2752.hfresh_w_concrete` at `6f82967f2b` | Query coverage `hcov`, per-fiber classification and scan fee `hclass`, stop and continuation `hstop`, and all four stage inequalities give the expected next quote bound on the live fresh width-`w` part of the transcript fiber. |

## The four stage reductions

Write `R = blockRate BUDGET_SIGN` and let `E` be the stage event in the
table, including the fixed transcript, live level, fresh class and width.
The stage pays `R ^ cost` with continuation `Yₛ` on success and `Y𝒻`
on failure. The three disjoint events are good success, exceptional
success and failure inside `E`. If the ordinary moment is at most
`O · Pr[E]`, the whole-fiber power bound is `H`, and the last two masses
are at most `B · Pr[E]` and `F · Pr[E]`, the stage bound is

    ((O + H · B) · Yₛ + H · F · Y𝒻) · Pr[E].

Both continuations and `H` are nonnegative. The proof uses indicator
expectations, so the argument includes fibers of mass zero. For the
first three stages the coefficient multiplies the mass of the same
fiber event. Stage 3 applies `hsub` pointwise and uses nonnegativity of
`y3AtWidthQ j w` to enlarge the event on the right.

| Stage argument | Cost | Hard block cap | Failure mass factor |
| --- | --- | --- | --- |
| 0, owner | `costOwn` | `widthBlocks (widthIndex w) + 1250000` | `stageFailQ 0` |
| 1, HT0 | `costHT0` | `1870411` | `stageFailQ 1` |
| 2, HT1 | `costHT1` | `2210765` | `stageBadQ 2 + stageVetoQ 2` |
| 3, HT2 | `costHT2` | `2100739` | `stageBadQ 3 + stageVetoQ 3` |

Each stage uses `stageBadQ` for exceptional success. `owner_ideal_bound`
uses the supplied balanced residues through nine bits and the specified
acceptance mass. The three HT density bounds use `0 ≤ b ≤ htResidueDensity`
and geometric lengths 898520, 1090041 and 1328199, respectively.
`R ≥ 1` converts the pointwise cost caps to the hard prices. The stage 0
success continuation is `priceQ 154`. The later stage arguments use the
previous `y` coefficient, and every stage uses `nextValAt quotes15 j` on
failure. These are the recurrences for `y0AtWidthQ` through `y3AtWidthQ`.

## The concrete wrapper

`hclass` identifies the query, mark and history on the live fresh fiber
and gives the scan-prefix bound `b₀ + 1`. The subtype coordinate `q₀ : D`
identifies the physical reply with `g q₀` under `extend`. Monotonicity of
`runBlocks` telescopes the first four natural differences.
`costTerm = feeAt (i + 1) - runBlocks tOwn` uses truncated subtraction.
Consequently `runBlocks tOwn + costTerm ≥ feeAt (i + 1)` even when the
subtraction truncates, which is the direction the wrapper needs.

Equal post-stage keys give equal boundary times and equal transcripts at
each recorded time. By `hcov`, every queried coordinate of the reference
run appears in its table, and equality of tables supplies the same reply
in the comparison run. The evaluated runs, hence their compression
counts, agree by `Asked.eval_on_calls`. Thus the earlier block weights
can be taken outside the corresponding fiber expectations during the
three successive replacements in `hfresh_w_of_stages`. The final stage
bound gives the physical fresh-width event mass multiplied by

    blockRate BUDGET_SIGN ^ b₀ * (rate15 : ℝ) *
      (freshSlope j * zWidth w + freshOffset j).

The checklist records CERT.3.2.K and CERT.3.2.CH for concrete trace and
fiber wiring, and CERT.3.2.6.S for the stopping law used by the wrapper.
The stage-local declarations take `hcouple`, `hhard`, `hbad` and `hfail`
directly. Stage 3 also takes `hsub`. CERT.3.2.6.C is still open in the
pinned checklist. The audit verifies the conditional reductions. Actual
coupling, instantiation of the input predicates and their hypotheses,
kernel builds and axiom output remain separate verification steps.
Both pinned modules contain `#print axioms` for the audited declarations.
