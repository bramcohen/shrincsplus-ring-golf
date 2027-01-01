# Capped signer stopping cuts for the fresh stage prices

CERT.3.2.6.0. Paper construction for the installed image, using the
report and paid-row paths on main `5e1514e33347f592f2874df327d065edc04472d3`
and the moment trace at `b8c7e4d29be28411c27c6d51d0a430760724c97e`.
This supplies the stopping reduction once the four recorded stage
reports are identified with the first stops of the same evaluated run.

## Boundary and flags

Fix a live fresh cut of the evaluated sign run. Write n for the
cut time, j for the level, L for the fuel limit, U(t) for the
unfinished predicate and B(t) for `runBlocks` on this sample.
Use the time just after the scan HASH as the initial stage boundary.
`LogCap.ScanAt.call` has twelve ordinary steps and one single-block
HASH, so the boundary is n + 13 with charge B(n) + 1. The
ordinary scan-call prefix follows its sequential code window from
0x1238 to the HASH at 0x1268. No later state in that prefix is ready
at the next scan. This boundary has already seen the selector reply.

Starting at that boundary, define four successive first stops, for
HT2, HT1, HT0 and owner in order. At each phase use the corresponding
physical next-phase entry as its pass test. At the owner pass, use
the valid output-call state at PC 0x74a4, with the typed pack data.
The common stop test for every phase is:

- ready for cut i + 1 at level j or j + 1;
- PC 0x136c, an already stopped execution, or the fuel limit.

Use the least t in the inclusive interval from the preceding
boundary through L satisfying the pass test or the common stop
test. The L alternative ensures existence. Define success at a
reached phase by its pass test and absence of the common stop.
The natural times `tHT2`, `tHT1`, `tHT0` and `tOwn` then give
`StageTimes`. Equivalently one can retain the reached phase's
boundary and copy it into every later field after a failure.
The first-stop version keeps the measurability argument explicit.

On a reached failure at t the common stop test holds, so every
later first stop equals t. Indeed its lower endpoint is t and t
already satisfies its test. This gives the three collapses on HT2
failure, the two on HT1 failure, the one on HT0 failure, and no
further equality to prove on owner failure. On all branches,
strictly between the physical scan and the reached first stop,
no next-cut ready state can occur. Such a state in a phase would
satisfy that phase's stop test before its chosen first hit. At a
passed intermediate boundary the common stop test is false by
definition. Together with the scan-call prefix this gives
`Cuts.Quiet` up to, but excluding, a reached boundary. When the
boundary itself is not ready it also gives the closed-interval
version. This proof uses the whole prefix at the observation
time. Equality of a single final machine state need not replay
the earlier hits.

## Failed phase and the next fee

The report and return path determine which common stop occurs.
For each lower row, `LogCap.counted_exit` splits on the actual
report. A successful report runs an ordinary handoff to
`Following`. A failed report gives the capped `Back` state and
then uses `LogCap.Back.exit`. For the owner miss use
`OwnerStart.Retry.back` and the same `Back.exit` at its owner row.
The latter handles both status-zero record-and-resume and direct
status-four rejection. All this post-report work has zero HASH
charge. The retry proof's memory at 0x18d0 is i + 1 and its paid
count at 0x18d8 is j + 1. `LogCap.failure` records one failure and
`AfterWrite.finish` uses those counters to reach a
`Cut (Ready ...) (i+1) (j+1)`, with zero compressions. The
ordinary bounds are 37 after the record, 50 from a failure site,
and 54 from the caller. A status-four return may reject directly
even when the counters alone would allow another scan. Its
post-report path is also covered by the zero-block
`Back.exit` bound.

For a normal ready endpoint at time t < L, the endpoint's paid
word excludes `Ready (i+1) j` because `ScanAt.paid` reads that
same word. The quiet property and `Cuts.next_at` make this the
next cut, so `liveAt (i+1) = some ⟨j.val+1, hj⟩` and
`feeAt (i+1) = B(t)`. Here hj follows from the active field of
the actual ready witness. This uses the least cut on the same
run, not the mere existence of a later ready endpoint.

For a rejection endpoint at 0x136c, `LogCap.reject installed.exit`
gives zero suffix compressions for every remaining fuel.
The endpoint is not ready by its PC. The next two pre-halt
locations are 0x1370 and 0x1374, neither a ready PC. After halt
the execution is no longer open. Thus there is no next ready
cut and its fee is B(L) = B(t). This argument works whether the
counter was inactive or status four caused the rejection.

For an endpoint already terminal, there is no later open time
and the closed-interval quiet fact excludes any earlier next
cut. The evaluated terminal split freezes the blocks at B(t).
At a fuel-limit endpoint the next ready predicate requires a
strictly earlier time. Quiet therefore gives the same conclusion
and B(L) = B(t) by t = L. The failure proof accommodates cutoffs
without inferring that a cutoff is a modeled retry.

Since each failed phase's boundary is copied to tOwn, these
cases give exactly `feeAt (i+1) ≤ B(tOwn)` and the
`none` or successor-level fact in all four premises of
`hstop_of_collapsed_times`. In the normal or terminating
cases just described the fee inequality is an equality.
Placing the failed boundary at the common stop consumes no
extra compression budget compared with the physical failure
report, by the zero-HASH suffix proof above.

## Owner pass and terminal fee

At an actual `Pack.ValidCall` use its output-call time as
tOwn. `Pack.enter` reaches 0x621c in two ordinary steps.
`Pack.valid_body` transports the pack body through ordinary
`Steps` to 0x74ac, taking at most 80,435 steps in the pack
body. `Pack.packed` adds three ordinary steps and the ECALL
at 0x74bc halts. Thus from the output-call time the full
successful terminal path takes at most 80,441 steps and
exactly zero compressions, including if fuel truncates it.
The transported body stays in the safe pack region
[0x621c, 0x69cc) until the return at 0x74ac.
Neither the prefix through the pack call, this region, nor
the terminal PCs are the ready PC 0x1238. Combined with the
earlier first stops this excludes a live next cut. For the
fee computed at L, splitting at tOwn gives B(L) = B(tOwn).
Hence the terminal inequality holds with 0 in place of
154. The existing allowance of 154 can be kept unchanged.
If using the later successful halt-ready PC as the pass
boundary, the same argument shows its owner block charge
agrees with the charge at the output-call time on these
paths.

## Exact handoff still needed

For each reached row, furnish its concrete pass-or-fail
report, its path on `runAt` from the preceding boundary,
and that the *first* stop of the corresponding test is
either its pass endpoint or one of the common failure
endpoints above. For lower rows the named producers are
`CountedSupply`, `counted_exit` and the paid launch;
for the owner outcome the outgoing path must retain the
actual `OwnerStart.Retry` or `Pack.ValidCall`, with the
proper paid counters. A closed segment bound whose
postcondition is only `Cut ...` erases successful pack
data, so use its local path producer before that erasure.
The witness on the current cut must also use the same
tree, mark, keygen trace and oracle domain as the price
laws.

The theorem to transcribe takes those phase report
identifications and the existing live and paid-cut inputs,
constructs the monotone stage times above, and concludes
the five premises to `hstop_of_collapsed_times` in the same
order. The first-stop construction supplies all collapses
and quiet properties, and the installed return paths
supply the zero-block fee differences. No assertion is
made that the current generic `StageTimes` in the price
file already uses this construction.

More precisely, fix `sk`, `tree`, `mark`, `m`, `i` and `j` as
in `hfresh_w_concrete` on `SignerLog.sub`. Let `E g` denote its
transcript, live, fresh-kind and width conjunction. Use
`tScan g := min L (cutTime i (m,g) + 13)`, with the scan-call
witness on `E`, so the definition is total. For `g ∈ E`, require
the actual pass-or-stop path for each reached phase and let
the four `succ` predicates read the first-stop results. The
conclusion is `∀ g, E g → H₃ g ∧ H₂ g ∧ H₁ g ∧ H₀ g ∧ Hₛ g`,
where the failures `H₃` through `H₀` are the literal `hf3`
through `hf0` binders at `829402f992` and `Hₛ` strengthens
the `hs0` binder by replacing `B(tOwn) + 154` with `B(tOwn)`.
Use `feeAt_succ_cut` at the supplied live cut to identify the
fee with `Cuts.cut` in every case. If a price law uses a
preexisting success test, the physical first-stop result must
agree with that test. The orientation above does not imply a
failure-mass law for any different success predicate.

Census 7.8.5.5.1–4 and 7.8.7. The step and block bounds
are exact from the source paths. No Lean build, time
estimate or certificate value change.
