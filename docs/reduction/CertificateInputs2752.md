# Conditional certificate for the installed images

[Uniform2752Certificate2752](../../src/Uniform2752Certificate2752.lean) keeps
the cycle count fixed at the existing verifier bound. Its namespace
distinguishes the new theorem from `Alias29.U2752.images2752_certificate`
in `Assembly2752Limits`. This is an assembly of existing statements.
No new bound, validation result or package measurement is claimed.

## Open arguments

The following arguments of `Uniform2752Certificate2752.images2752_certificate`
are gaps. Names in the last column refer to the [theorem checklist](../lean/CHECKLIST.md).

| Argument | Needed by | Supplier |
|---|---|---|
| price | `images2752_compressionBudgets` | CERT.3.2.ASM for every key |
| reader | `images2752_security_of_inputs` | R.1 through R.14.ASM on the same data |
| common | `LowInputs.rows` | L.1.ASM |
| terminal | `LowInputs.terminal` | L.2.ASM |
| joint | `LowInputs.joint` | L.3.ASM |
| walk | `termination_of_walk` | CERT.8.2.ASM for every hash and signing input |

The reader wrapper `ReaderCharge.Log.certificate_of_leaves` exposes each
reader argument separately. A `ReaderRequest` includes the adversary, query
count and both range proofs. Its `CertificateData` fixes the domain, tables,
record key, tag index and population. For example, the transfer inequality
uses the same score as the grid bounds. The wrapper returns the existential
certificate with witness `502029`.

The low rows and terminal estimate can share `finalCertificate_of_rows`.
Importing `SourceLowBridge2752` directly reaches excluded generated tables
via `SourceFinalCheck2752` and `RetainWalkEval2752`. Keep these two arguments
explicit until the source closure is available. The late and heavy inputs
use `lateSum2752` and `heavyInputs_closed` directly.

## Probe

Run `lake env python3 tools/build.py Uniform2752Certificate2752` on the
bundle with its pinned dependencies. Inspect both axiom reports and both
types. The absence of extra axioms does not discharge theorem parameters.

## Reader specialization

[Uniform2752CertificateReader](../../src/Uniform2752CertificateReader.lean)
takes the call family from the type of `ConcreteDirectSpec`. Its
`certificate_issued` uses the same member table and back table as the grid.
The migrated spec takes `h_issued` directly. Its remaining fields are listed below.

`certificate_bounds` supplies R.13.ASM for every panel from the same spec. The direct spec is still required.

`certificate_transfer_of_spec` takes that same spec and uses `S.transfer` with `X := S.B.score a Q`. No separate score equality is assumed.

The standalone `reader_of_certificate_leaves` returns the quantified
reader input of the fixed-cycle theorem. Its arguments `r01_domain`
through `r14_transfer` follow checklist order, including `r07_factors`.
They are still required on one shared choice of data.

## Signing price

[Uniform2752CertificatePrice](../../src/Uniform2752CertificatePrice.lean)
supplies the quantified price via `certificate_price`. The keygen path,
fit and key moment use `KeygenTie`. The remaining inputs are the key and
signing footprint covers, setup, stage laws, replay and owner cost for
the same per-key trace family.

`price_of_sheet` fixes the domain to the union of the key tree footprint and all message footprints. Canonical inner values discharge owner cost and the first two intermediate stage bounds. Setup, frozen, skip, fresh and replay remain gaps. The fresh width result of `hfresh_w_concrete` still requires aggregation over fibers and widths.

## Full-table probe

[Uniform2752CertificateLow](../../src/Uniform2752CertificateLow.lean)
splits the load index at 10 and 20 to prove `certificate_final_rows`.
Both L.1 and L.2 use this result. The resulting `certificate_of_final_rows`
has only price, reader, joint and walk as gaps. This probe requires the
excluded tables described above. The smaller probe remains available.

L.4.ASM is the fourth field in the `LowInputs` constructor in the smaller
probe. The full-table probe passes through that constructor. Neither
signature requires an extra late estimate.

## Interior joint bound

[Uniform2752CertificateJoint](../../src/Uniform2752CertificateJoint.lean)
uses the unchanged `Uniform2752InteriorPairBridge2752` from `b85406219b`.
The remaining L.3 inputs are the per-load source checks and
`PairBound fastJointKernel cs75`. The same kernel is used in both.
The rational comparison scales the existing bound `4271/2` by `2^20`.

## Owner walk

[Uniform2752CertificateWalk](../../src/Uniform2752CertificateWalk.lean)
uses Cedar’s `LivePlus` from `f77e630643`, the seek and tip rules from
`446e5739a3` and the pair rules from `810c4da2c8`. Ordinary edges keep
the current entry witness. The offer case can replace it on resume.
`walk_with_initial` applies the initial supplier. Its remaining gap is the offer edge. In `SignLogCapWalkPhi2752.reserve`, down has additive
constant 18 while seek has 51. The down cut alone cannot justify using
the seek rule at its larger reserve.

`installed_source_and_projection` returns an aligned `TagLeafProjection B` for a fixed source under R.12.1–5. The source-specific interpretation of `VisibleRequirements` and all five facts are gaps. The feasibility predicate must select bids satisfying the balance and mark conditions jointly. This adapter does not establish opening identification for arbitrary sources.

## Combined probe

[Uniform2752CertificateReduced](../../src/Uniform2752CertificateReduced.lean)
combines the full-table, price, joint and walk paths. For a chosen sheet
and segment data, the remaining premises of `certificate_reduced` are

* `setup`, `skip`, `fresh` and `replay` for the sheet trace
* `reader`, obtainable from the numbered reader leaves
* `data` and `pairBound_all_75` for the joint kernel
* `offer` for the walk.

This probe depends on the full-table module. The reader specialization
can be tested separately while its upstream signatures change. The
combined result is conditional even if its axiom report is clean.

## Validation boundary

Measured with `tools/build.py` at `8693f9d98a` on the bundle, the combined
probe reaches 15,442 modules and stops before elaboration at ten excluded
tables. They are the six `Uniform2754ChainRadiusProofJointShiftLight`
tables with suffixes `DueMenus`, `FiveFlat`, `FiveMenus`, `Quote16`,
`Quote32`, `Quote64` and four `Uniform2754ChainWarmProof` tables with
suffixes `Four`, `FourCore`, `FourRates`, `TraceRootRates`.
The generator column is unknown in `tables/EXCLUDED.csv`.

The smaller certificate, reader, walk, price and joint modules together
passed `lake env python3 tools/build.py --check-imports` with no missing
imports. That check reads imports only. The axiom reports remain unverified.

## Live cut adapter

[Uniform2752CertificateCut](../../src/Uniform2752CertificateCut.lean)
specializes the key-read proof to `Top.root Top.scanFull sk`. The entry
and step gaps are required only on live samples. Scan-query membership
in the domain and a live witness for the class remain explicit.

## CERT.8.2.DOWN

The down cut already carries an idle row, space and an internal index.
Use the paid descent directly. The stack power bound gives m < H.
Measured from the phase definitions and descendPaid, the decrease is
64 + 18 − 51 = 31, covering 18 steps with 13 left. The memory and
register preservation argument is the idle branch of edge_seek.

## R.12.3–5

The projection now also gives the six-bid rate and mark comparison of
e8fb56ae87 at every game and atom, conditional on pricing its original
desk. This transports an existing bill. Constructing a feasible priced
desk and its original balance and coverage remains a gap.

## R.14.1

At ba53977386 the population and direct spec take an explicit signing
input. The transfer uses the winner population for pinned reads, with
the ordered-base equality as a gap. The point equalities in
Uniform2752NoncePinnedPoint concern attached menus off-mask. They do
not give the population's all-row counts or shifted-live condition.
The direct spec now takes issued evidence via R.13.4.4.

## R.13.2.2

Specialize the factor composition from 9709e676 (parent of baf00762d3)
to the paid base. The old and shifted counts have the same ticket,
table and decoder factors. This gives the same' field for the indicated
fresh predicate. A uniform seed marginal and the shift are inputs.

## Segment suppliers

The reduced probe uses segment data. The sheet replaces the placeholder
inner field, so only fee and live status enter frozen_of_segments.
This removes CERT.3.2.3. setupTrace_of_segments
needs builder and scan comparison, guard and terminal dominance for the
same runs (CERT.3.2.2 and .8). The unread fiber laws skip_of_unread
and replay_of_unread need a transcript, unread coordinates, fee and
transition bounds (CERT.3.2.4 and .7). None supplies those witnesses
for arbitrary segment data. CERT.3.2.6.C at 37b5916acc is a worked
argument with a script. The Lean coupling and aggregation remain gaps.

## Excluded table provenance

Measured by exact module lookup in the [initial public inventory](https://github.com/bramcohen/shrincsplus-ring-golf/blob/02ff005e56b922f80dbe13a4bb162a81947ffae4/tables/EXCLUDED.csv)
and tables/EXCLUDED.csv on bundle ba53977386. Sizes are inventory bytes.
GitHub main path history for each src/<module>.lean returned no commits.
No matching script was found by module name in generators or
docs/reduction/scripts. The initial commit records omissions only.

| Module | Bytes | First public inventory | Generator |
| --- | ---: | --- | --- |
| Uniform2754ChainRadiusProofJointShiftLightDueMenus | 4320 | 02ff005e56 | unknown |
| Uniform2754ChainRadiusProofJointShiftLightFiveFlat | 19840 | 02ff005e56 | unknown |
| Uniform2754ChainRadiusProofJointShiftLightFiveMenus | 6133 | 02ff005e56 | unknown |
| Uniform2754ChainRadiusProofJointShiftLightQuote16 | 8541 | 02ff005e56 | unknown |
| Uniform2754ChainRadiusProofJointShiftLightQuote32 | 9584 | 02ff005e56 | unknown |
| Uniform2754ChainRadiusProofJointShiftLightQuote64 | 9863 | 02ff005e56 | unknown |
| Uniform2754ChainWarmProofFour | 8821 | 02ff005e56 | unknown |
| Uniform2754ChainWarmProofFourCore | 17638 | 02ff005e56 | unknown |
| Uniform2754ChainWarmProofFourRates | 31681 | 02ff005e56 | unknown |
| Uniform2754ChainWarmProofTraceRootRates | 63578 | 02ff005e56 | unknown |

## Current reduced theorem

Measured by counting the binders of certificate_reduced after 76347d08.
There are two data arguments and eight proof gaps. Owners below come
from docs/lean/CHECKLIST.md on ba53977386 with updates from issue #604.
An owner on a component does not establish that the whole row is proved.

| Argument | Checklist leaves | Owner or remaining assignment |
| --- | --- | --- |
| p, segments | CERT.3.2 sheet and execution data | concrete choice still needed |
| setup | CERT.3.2.2, .8 | neon-1, opus-d1 |
| skip | CERT.3.2.4 | neon-1 |
| fresh | CERT.3.2.6, .6.C | neon-1, carbon-1 for coupling |
| replay | CERT.3.2.7.0, .C, .K, .U | opus-d1, astra-w20, .K and .U unowned in checklist |
| reader | R.1–14 | multiple owners, including astra-w22 and astra-w23 for desk, astra-w21 for posterior and column law |
| data | L.3.2 | carbon-2 |
| pairBound_all_75 | L.3.4.1 | astra-w22 |
| offer | CERT.8.2.4.6 | Cedar |

## R.13.ASM

The named input of certificate_bounds is
`CertificateDirectInput a Q lo hi input sel proj S`, definitionally
`ConcreteDirectSpec a Q lo hi input sel proj S`. The selector belongs
to the paid base for input and S uses exactly proj.panels. Its fields
are gaps until supplied on that same population.

| Leaf | Fields | Checklist owner |
| --- | --- | --- |
| R.13.4.4 | h_issued | astra-w23 |
| R.13.7 | h_direct_agree, upper_basis, h_upper_rows, h_rank_ev | neon-2 |
| R.13.6.2 | famD, famM, famA | neon-1 |
| R.13.3 | η_ev, L_ev, h_usable_tag, h_η_off, h_suffix_fee, h_suffix_hit | neon-3 |
| R.13.5.1 | h_machine | neon-3 |
| R.13.7 | UsE, hUsE, hL_off, Nonterm, PairEv, hcovL, hntL, hpairL | neon-2 |

For winner populations, winnerSpecEvidence covers h_issued and
h_direct_agree and winnerSpecRanks covers h_rank_ev. These results
require the matching ordered population.

## L.3.2 supplier search

Measured by searching bundle ba53977386 for SourceCheck, LedgerTests
and fastJointKernel. The gap in integrated is a single place and menu
per load, chosen before quantifying over selected cases. FixedCase.source
gives a varyingSource for a case-specific traceMenu. liveOfFixed also
requires a hit. fixedOfLedgers itself needs LedgerTests. The equality
fastJointKernel_eq identifies kernels only. None of these provides the
shared witnesses and all selected SourceCheck proofs of CertificateSources.
