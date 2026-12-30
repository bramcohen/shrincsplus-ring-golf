# Computing all slot data in a single forward pass

## Approach

Replace literal selection vectors and charges by a forward
calculation, keeping both transport tables with the state.
The single List.all check on 44 slots with computed tables
took 4.66 seconds. A pass that builds every table row once
and reuses it in finish may cost a similar amount without
the literal data or any per-band equality of lists.

## Estimate before Lean

The first band has 18859 bytes of Lean selection, table and
charge literals. The full 100-band selection module has
1668676 bytes before compression. These figures are for
branch bramcohen/opus-h1-band4, Uniform2752InteriorBandSel0210.lean.
Even omitting the tables leaves a large source requirement.
A shared pass only needs a band case and access to the shared
descriptors. Measure one complete pass against all supplied
values. Target 5 s kernel time and under 6 GiB. The probe
includes the equality with literal data to force all outputs.
The production expression can directly feed the next stage.

## Math for the proof

After t steps, let S be the original State and keep the
following two lists as an invariant, with n the length of
S.sel. The first list is triple I S.sel (10+i) and the second
is six I S.sel i for i in range n. Also n = min 36 t. Appending
a donor v to S.sel leaves every earlier entry unchanged.
For a short row, sources at 10+i have lags 10 through 13.
Each source is either zero or a donor at an index at most i.
For a delayed row only donor i is read. Thus to extend both
lists one only appends their new entries indexed by n using
the extended S.sel. From t = 36 on the lists stay fixed.

Pad the two lists for evaluation by appending the suffix
starting at n of bandTables I S.sel. This yields exactly
bandTables I S.sel by the range split at n and by the map
law. The suffix is never read. An ordinary site with
transport reads a short row at s−10 for s < min(46,t+10)
and delayed rows at s−14−k only for s ≥ 14+k. Both indices
are below n. The early window s < t+2 has the same property
when transport is used. This permits the kernel to leave the
suffix unevaluated. Correctness uses equality of the whole
padded table, independent of lazy evaluation.

Now perFT_eq followed by perT_eq recovers per on S.sel.take t.
The length invariant makes this S.sel. Append the same zmax
and charge row as step. This preserves the state invariant
by induction over the 44 slots, starting with empty lists.
At the end n = 36 so both saved tables are complete. The
finishFT_eq and finishT_eq substitutions recover the original
rates. The only external inputs to the equality are the two
table identifications and the descriptor equality. The exact
grouping theorem still applies when the tariffs were merged
by equality of price functions.

For the merged descriptor interface, replace only the tariffOf
field by a function g whose price agrees pointwise on every
coverage and input. In per only the ordinary branch observes
tariffOf and does so solely through price. Thus the whole step
function is unchanged by function extensionality. The finish
function never observes tariffOf. Rewriting the fold by this
function equality transfers the final equality from the
modified inputs to the original rates, with no change to the
descriptor computation or any data for individual slots.

## Checks

The prefix test on band zero compared both tables, all selected
vectors and all charge rows, using 5.71 s and 1808560 KiB peak.
The full proof scratch with the forward computation, charges,
arrivals, fronts and guards took 4.89 s for the closed equality.
The 57 axiom probes including earlier transport and finish
results had only standard axioms. This combined file peaked
at 7134992 KiB. The result ratesF_tariff only needs the price
identity for the merged function g and the two table and
descriptor identifications. It takes no per-band certificates.

The smaller timing tests compare all 44 charge rows, 176
arrivals, 16 front components and two guard values. They use
the same definitions without the heavy proof imports. Each
closed equality used only propext. All have u = 16 and e = 4.
The cases exercise all four layouts and both triple settings,
without assuming the cases belong to the frozen menu.

| q | j | triple | kernel seconds | peak KiB |
|---|---|---|---|---|
| 21 | 1 | false | 5.03 | 1831024 |
| 22 | 15 | true | 4.14 | 1631712 |
| 26 | 27 | false | 2.73 | 1375344 |
| 28 | 9 | true | 4.82 | 1777616 |

To generate a probe, run
`python3 -I -B docs/reduction/scripts/InteriorSlotState2752.py 21 4 1 0 GROUPS.lean`
and check the output with Lean 4.33.1. The last numeric argument
is the triple bit. Use the load's literal groups, one per line
of the form `def G222 : Grouped := .inl (93, (...))`. For load
21 the source is branch bramcohen/opus-h1-band4, file
Uniform2752InteriorBandTariffGroup21.lean. For the other loads
order the fees by first occurrence as in the same branch's
Uniform2752InteriorBandTariffLit.py and Uniform2752InteriorBandTariffGroup.py.
The probe uses empty fallback tariffs. It tests arithmetic
agreement with Python. The supplied literals still require
the separate group equality proofs for ratesF_tariff.

The source savings do not settle the time gate. For example
a flat 4.14 s per band would already take about 11.2 hours for
9704 bands before the value computation. This projection uses
one middle case and is not a bound.
