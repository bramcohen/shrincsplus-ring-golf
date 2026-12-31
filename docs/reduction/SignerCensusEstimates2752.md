# Installed signer estimates for section 7

This note separates the physical comparisons from the numeric prices.
The snapshots are the image and A5 files at `7861ba0a8`, the fixed
entry price at `86debc546`, the reserve loop at `ccebffd66` and the
finite averages at `d4afffb0a`. All comparisons require the same log
image, instruction windows and initial layout. The deductions below
are on paper. The estimates involving conditional stage laws still
require a proof for that machine.

## Image and assembly (7, 7.1.7.2, 7.9)

In SignLogImage2752, sub_eq is reflexivity after the switch. Apply
congruence of `machinePrograms` to this equality, then evaluate the
resulting function equality at mode sign and an arbitrary input.
Apply it once at (sk₁,m₁) and once at (sk₂,m₂), with separate answer
functions if needed. Each equality preserves its own program, output
and list of calls. This works even if both messages and both secrets
differ. There is no assertion of equality between the two outcomes.
Uniform2752ReaderLogAssembly fixes the program argument of both
`slot` and `paid` to `machinePrograms SignerLog.sub`. Its
`retained_transfer` uses that same sub. Any additional lemma restricted
to a legacy signing run still needs its own replacement.

Use the scope in SignLogInstalledGridScope2752 at `06ca3c7e4`.
The left union includes logDomain and any extra finite queries.
In the right union take the actual secret as witness. Its left summand
contains the every-message footprint, and its right summand contains
the request at each address for that secret's installation seed. This
proves domain, covers and sites together. Instantiate retained_transfer
with 7.2 and this table. Independently apply 7.6 to each successful
signing call counted in the floor argument. The remaining reader,
band and keygen-floor hypotheses are supplied outside section 7.

Given the parent security proof, the eight fields of Certificate at
502029 are obtained as follows. Take sub_admission and 7.2. For
compressionBudgets use compressionBudgets_iff, with moment_2752 for
keygen and signMoment_le_direct followed by the direct estimate of
the model in 7.8 for signing. Project verificationCycles, the ceiling
and verificationCompressionLimit from Verifier.LayerBudget.limits_proved
at the installed keygen and signing images, as in Assembly2752Limits.
Insert security here and take termination from Reserve.termination_of_witness
using keyEvidence and the paths in 7.7. This construction uses the
moving guard directly. It avoids requiring a rectangular SignLoop.Checked
bound for the capped loop. No use of the certificate precedes the
security proof in this argument.

## Count at the first scan (7.8.3)

Fix the secret, message and hash h. Let T be compBlocks of
KeygenTie.plan.tree. By KeygenTie.model, compBlocks_map and
Top.root_blocks in Top2752Blocks,

    T = 380723 + compBlocks h (fullPass (triples (evalWithAnswerFn h (leaves sk)))).

The cost of an ordered list of queries is the sum of q.blocks over its
entries. By induction on the oracle computation this equals compBlocks
of the computation producing that call list. The pure case has cost
zero. A query contributes q.blocks and recurses on the continuation
at h q. Repeated calls contribute on every occurrence.

Follow beforeTip in SignLogA5Actual2752 before it forgets the cost.
Entry and liveCall.call are ordinary steps. For the builder use
HT3Builder.tree in SignLogHT3Builder2752 at the same PC, zero index
and seed. It gives the installed execute equation for every remaining
fuel, with 31165283 steps and 380723 blocks. Its returned state agrees
with the one in beforeTip by deterministic execution for this length.
The records argument of beforeTip supplies sign_initial_seek. Its
restricted Steps cost zero hashes and commonSteps transports those
ordinary instructions to the installed image.

From this seek state use sign_full on a hit and outerMissSim on a miss.
Both simulate the same fullPass, including the recover branch when
firstPass requests it. In SignLogA5SimClose2752 retain the list in
restrictedTrace before commonSim hides it. silentSim stops at the
returned PC. Ordered.simCalls identifies the restricted list with
the ideal list. In the induction for restrictedTrace every ordinary
step transfers by cutSite and adds zero blocks. Every valid hash
transfers at the identical state, adds (hashInput s).blocks and
continues at writeHash with the same reply. Thus the transferred
prefix costs exactly the displayed second summand. No extra tip is
added before fullPass. The alternative 380724-block prefix that
already includes the first tip must end one hash later.

The trace stops at the first PC 0x1010 since each step before the
cut has a non-return proof. This identifies its endpoint with the
first return used by packed_of_price in SignLogCapPackedPrice2752.
Indeed two such deterministic paths coincide up to the shorter
length, and a strict prefix would put a returned PC before the other
path's cut. Thus the packed state and exact count refer to one run.

* On a missing root, outerMissSim gives x10 = 0. The two ordinary
  instructions and reject in top_exit take zero additional blocks.
  The stopped fee is T, even when recovery was entered.
* On a hit, sign_full gives x10 nonzero. The packed-state premise
  of top_exit gives the selected path through PC 0x1018, charging at
  most one more block before readiness or closure. Hence fee 0 ≤ T+1.

For the actual finite-fuel program use the charge of each executed
prefix. If execution runs out of fuel, freeze at that prefix. All
omitted suffix charges are nonnegative. This argument does not need
to assume that every hash yields a signature.

## Trace and remaining scans

At cut zero record the actual blocks through startup and the first
ready state, or all blocks if already stopped. At cut i retain the
cumulative count and the payment number j on a live path. Take one
scan and its paid continuation if selected, stopping just before
the next ready scan. Include rejection or final output in this
transition when the cut closes. Stopped paths keep their last count
and status forever. A live initial state has j = 0. Each live
transition increases i by one and j by zero or one. A new live state
requires j < 15 and i + 2^21 j < 2^25. Consequently cut 2^25
is stopped. The intervals partition executed instructions, including
a possible partial last segment. The terminal count equals actual
compressions, and a stopped quote remains constant. This uses the
scan and paid-cut specification in 7.7, including its outstanding
owner premise. The reserve allowances are upper bounds for
termination only. The moment uses the actual charges.

## Conditioning on finite traces (7.8.5.6)

Fix a message and a finite table D covering all relevant queries.
Record each query and reply in order through a deterministic cut.
Include the tree queries first if the later weighting uses T.
For a feasible record exposing r distinct coordinates, its fibre
has exactly (2^256)^(card D − r) tables. Every extension of the
record repeats the same steps by induction on instructions. Ordinary
steps are deterministic, and a hash uses the reply fixed by the
record. Conversely every table producing the record has those
entries. The same argument applies at a stopping cut determined by
the observed prefix. Thus any u specified new distinct coordinates
have joint atom probability 2^(-256u). Repeated coordinates have
point mass at their stored answers. The spent factor is constant
on each such fibre. Average the weighted inequalities over these
fibres and then over messages. If an extra condition depends on unseen
coordinates, refine the transcript first and recompute which addresses
are fresh. This counting lemma alone does not establish freshness of
a particular stage.

## Fresh and repeated work (7.8.5–7.8.7)

For the two-attempt comparison fix an earlier record f and a later
selected place p. The filter in Uniform2752PhysJob.selectPhys_some
excludes the entire failed address. In Uniform2752PhysPick.addrEq the
test is equality of the last coordinate for third, the last two for
second, the last three for first and all coordinates for owner. Thus
equality at the previously failing address contradicts selection.
This argument applies to each record in the retained history.

For a shared upper prefix, SignRows2752.shared_upper supplies a record
that passed all stages strictly above the shared stratum i. Lock its
actual answers. Shares 3 gives the outer flag by ok3. If the next address
also agrees, Shares 2 gives carry3 and then ok2 at equal incoming
carries. If the innermost upper address agrees, Shares 1 gives
carry2 and then ok1. A shared flag alone does not fix the outgoing
carry. The location bounds in StageLocations.toReplay allow the
table to differ off the locked region. SignRowsReplay2752.shared_fails_low
concludes that any later failure is at index ≤ i. This is the comparison
of flags needed to price the common prefix as already successful.

It does not identify the two machine traces. For the price, bound
each repeated stage independently by its **hard** charge, even when it
succeeds. An identical search order on two runs is unnecessary if the
flag and carry lemmas hold for the actual capped implementation and
the hard charge is uniform. A directory reset still matters when
specializing those lemmas and bounding fresh work. A direct check must
show that every lookup before a new insertion sees the empty value or
a value inserted since initialization, including a bucket at capacity.
For the owner, Ready.rootBanks in SignLogCapChildEmptyBanks2752
starts both banks at empty lists using clearBanks and headZero.
At the abstract directory level initialDirectory, Directory.move and
Directory.insert in SignLogA5Directory2752 and SignLogA5DirectoryInsert2752
give the corresponding start, preservation and insertion conditions.
To compare two lookups at the same address, induct on the insertion
sequence after clearing. The initial chain is empty. A write to a
different bucket leaves the chain unchanged. A write to this bucket
appends the same record on both sides. The lengths therefore agree
before each capacity test. This deduction requires the same sequence
of records and comparison keys. Its application to the physical upper
visits, including refusal, remains open.
The reset itself has a uniform bound. The clear at 0x3be8 has 64
iterations, each zeroing one doubleword at each of the two child
bases. The 512 bytes at either base cover 128 word-sized heads
exactly, enough for the four moduli 124, 78, 90 and 128. The
bases and their disjoint allocations are tabulated in §2 of
Uniform2754WorkerThreeLogCap2752. SignLogHeadClear2752.clear proves
390 ordinary steps and resets x26. SignLogHeadInstall2752.install
invokes this clear on each upper entry, and Inventory.clear_heads
in SignLogOwnerHeads2752 does so at owner entry. For a fixed sequence
of admissible fresh records with the same labels on both visits,
SignLogCapDirectory2752.Directory.accept and Directory.insert cover
the update through length 256. At length 256 the next new record
in this bucket would make 257 on both visits. The acceptance lemma
cannot be applied there. The branch on reaching this limit must be
proved separately. These counts give an explicit test for the
remaining overflow correspondence.
A saved oracle reply remains fixed across this reset. These two facts
concern different state. The deterministic selection lemma alone says
nothing about the clearing stores.

### Numeric targets

I reran docs/reduction/scripts/LogCapMoment2752.py at `d4afffb0a` with
the StrictSheet and ScreenCensus files from that commit. The displayed
bounds below round each coefficient upwards to units of 10⁻⁹.
For the recurrence use the script's unrounded fractions.

| Stage | Hard factor | Successful coefficient | Failed coefficient | Bucket modulus | Capacity |
|---|---:|---:|---:|---:|---:|
| Owner | 454.914567694 | 13.385537064 | 0.000000667 | 128 | 12250 |
| HT0 | 254.422697694 | 7.437941457 | 0.000000703 | 124 | 11800 |
| HT1 | 697.089948080 | 21.205773052 | 0.000002597 | 78 | 9270 |
| HT2 | 503.249329124 | 7.453184542 | 0.000000030 | 90 | 10988 |

For each stage k the two fresh targets are conditional expectations of
the exponential cost multiplied by the success and failure indicators,
respectively. The failure allowance includes the bucket term
2m(1+1/m+2⁻¹²⁰)^c / 2²⁵⁷ with modulus m and capacity c. The script
checks the numerical slack against 2⁻¹⁹, 2⁻²³, 2⁻²⁸ and 2⁻³⁴ at the
four stages. A bound for the unconditional failure probability would
not by itself imply the two weighted inequalities.

At payment count j let v be V at the next payment, with V₁₅ = 1.
Start with the sheet's final output factor z₇. At each row compute
Yₖ = Aₖ Yₖ₋₁ + fₖ v with the two coefficients above. The success term
multiplies the continuation price and the failure term pays the next
retry. To justify this step, condition first on the complete transcript
of the current stage and apply the continuation estimate on every
successful fibre. Then sum the two disjoint outcomes. This explains
why the earlier charges remain in the weight.

With W the unnormalized live weight, the three inner accounts may
be chosen as W zr α Y₀ through W zr α Y₂. OwnerCost and the HT0 and
HT1 inequalities are then scalar equalities by definition of the
sheet. The physical comparison is concentrated in HT2, where the
fresh part must be at most W zr α Y₃. The intermediate accounts in
SignLogCapMomentFlow2752.Trace are arbitrary reals. They have no
additional pointwise meaning imposed by that structure. In particular
the choice is valid when W = 0. To establish the physical comparison
one still needs the four conditional indicator estimates above.

For stratum i charge the product of the hard factors strictly above i
times Yᵢ. The relative masses per earlier payment are bounded in the
sheet by 36/(2160·4992·512), 6/(2160·512) and 6/2160. Multiply their
sum of priced contributions by 6j/5 for the width correction and
union bound. Multiply by W zr α. This counts every repeated call.
For example the shared coefficient before multiplying by W is zero
at j = 0 and at most 0.698811060 at j = 14. The corresponding fresh
coefficients are at most 0.208184239 and 0.207879052. Across all
fifteen levels the smallest denominator 1 − zr(1 − α + αj/360)
exceeds 0.00000972978. The upward recurrence gives V₀ = 20323.946064
and the final estimate 65517.526923 < 65536, conditional on the
physical inequalities.

For owner widths 16, 32 and 64 the weights used before averaging are
745/1044, 943/3393 and 115/13572. They sum to one. The width prices
use 811372, 828683 and 852862 blocks. Their weighted factor is at
most 11.227712928 and their maximum is bounded by 6/5 of that mean.
For the width-specific hard prices the additional reserve is 1250000
blocks. Even at width 64 this gives only 2102862 blocks, leaving a
gap of 643367 to the termination allowance 2746229. FSOwnerCount2752
§3 gives margins of 18403, 12923 and 2343 under its cache accounting
for the earlier signer. Its §7 states the coupling problem. FSOwnerCoupling2752 gives a paper
solution under the earlier entry and storage invariants. It compares
physical work to the prefix visit off the flawed event and charges
Shortage.bill for that event. The
new machine needs a bound on the two lists and cache fills on the
same conditional history as the width law. A fresh digest selected
after exclusions cannot simply be assigned the unconditional widths.
Uniform2752DigestStep.width_law gives
acceptance times the width weight for the original unfiltered pick
at each mark. One valid upper-bound step is to extend a nonnegative fresh majorant
to all accepted digests before taking the width mean, and separately
charge all shared exceptions as above.

## Release estimates (7.10)

On `7861ba0a8`, starting at SignLogOwnerComplete2752, follow explicit
Lean imports in src, resolve each local module by its path, and sum
Git blob lengths once per reached module. This static inventory gives
59833334 bytes across 11540 present sources. The subclosure of
SecurityClose2752 accounts for 44870440 bytes. The combined excess
over 33554432 is 26278902 bytes even before adding unavailable sources.
Moving the completeness lemma to a narrow import could help an isolated
probe. A release still needs the security proof, so such a move by
itself saves no bytes on the union of both closures. Recompute from
the integrated entry point with generated dependencies accounted for
and all imports resolved before certifying the size.

For a partial time and memory observation I used the shared-service
record P-20261230T150400-primary-a5lower2 at `2d983209f`. It reports
FAIL after 480 minutes with no final build line. That consumed
28800 of the allowed 36000 seconds, leaving 7200 seconds at the
cutoff. The largest maximum resident set size across the 631 module
logs was 7747715072 bytes for SignLogPathPrefix2752. That sample is
18022088704 bytes below 24 GiB. The slowest recorded real time was
836.13 seconds for SignLogStoppedRefusal2752. Individual elapsed
times overlap and cannot be added to infer wall time. Logs from
skipped, failed or cached work cannot certify the integrated release.
Use one complete run from a clean starting point for wall time and
a peak for every module on that run. Both final measurements remain
outstanding.

### Size of the signer contribution

Run `python3 -I -B docs/reduction/scripts/SignerClosure2752.py`
in a checkout containing the two source snapshots. The script uses
the repository header parser, reads Git blobs, and changes import
edges only in memory. The roots are SignLogOwnerComplete2752,
SignCallFloor2752, SignLogBootComplete2752 and SignLogCapLocalWitness2752.
The last root measures the local witness interface on the same snapshot.
It does not include all reserve, owner walk or moment extensions.

| Graph | Present files | Source bytes | Excluded tables | Historical table bytes | Other missing |
|---|---:|---:|---:|---:|---:|
| SecurityClose2752 alone | 8790 | 44870440 | 485 | 151473211 | 0 |
| Four roots at 7861ba0a8 | 11545 | 59847921 | 485 | 151473211 | 4 |
| Separate completeness | 8860 | 38531453 | 298 | 118203029 | 4 |
| Also separate OwnerFacts | 4621 | 24260805 | 15 | 1193529 | 4 |
| Include seven missing dependencies from df3dfa691 | 4628 | 24301774 | 15 | 1193529 | 0 |
| Rejoin SecurityClose2752 | 11552 | 59888890 | 485 | 151473211 | 0 |

The first proposed change moves images2752_complete into a module
importing Assembly2752Limits and imports that module in SignLogComplete2752.
The second moves just the OwnerFacts structure from Uniform2752MaskFirstFacts
into a module importing Uniform2752MaskOwnerWitness, which already reaches
Uniform2752MaskRows via Uniform2752MaskUpperWitness. ReaderOwnerIssue2752
can then use the structure without importing the product-law application.
Both original users would also import the new declarations. The projection
omits the new wrapper bytes, assumes the narrower dependencies suffice
and does not establish elaboration.

The missing direct modules share the SignLogCap prefix and 2752 suffix.
They are LowerSweep, MenuExit, MenuQuarter and PairPartner. Resolving
them against the walk branch also requires MenuScan, WalkLeg and
WalkWindow. The 15 excluded tables are a separate dependency class.
Historical byte counts come from tables/EXCLUDED.csv. Regeneration or
replacement may change those counts and expose further imports.

At historical table sizes the isolated projection leaves 8059129 bytes
before adding any wrappers or new proofs. Adding the security root back
gives 211362101 bytes on the same convention. Thus an isolated split
cannot establish the combined gate. In the combined graph the signer
adds 15018450 present bytes beyond SecurityClose2752 and no further
listed tables. Holding this increment fixed would leave strictly less
than 18535982 bytes for security and everything else. This budget
for the rest of the proof requires further compression.
The file count also requires repackaging under the inventory limits in
tools/build.py. No source dependency was actually removed.

### Time and memory exposure

For a historical sample, supply a directory of shared build logs as the
script's optional argument. It uses capsplit2, capsplit3 and a5lower2.
Match each module's source blob to the projected signer graph before
using its measurements. Use the minimum recorded real time per module
with an olean and no logged Lean error. For memory take the maximum RSS
over matched logs, including failed attempts. Equal source blobs do not
ensure equal compiler state, dependencies or machine load.

Of 4628 present modules, 596 have such times totaling 24644.02 serial
seconds. A single-worker projection at these times would leave 11355.98
seconds for 4032 untimed modules, less than 2.817 seconds each. Under
ideal two-way parallelism the corresponding allowance is less than
11.746 seconds each. Neither figure includes new modules, tables,
security-only work or the dependency critical path. The measured
mean of 41.35 seconds for the timed subset should not be extrapolated
to the rest. For RSS, 606 modules have observations, leaving 4022
unmeasured. The maximum stays at 7747715072 bytes. The measurements
supply planning estimates only. The final wall time and the full list
of per-module peaks still require the integrated run in sections 11
and 12 of the overall census.

## Additional source cost of the Section 7 evidence

Run `python3 -IB docs/reduction/scripts/SignerClosure2752.py --census`
with the pinned commits available. Optionally append the builds directory for
the same three log samples as above. Append `--paths` for tab-separated
records with marker path, module, blob, revision and bytes. Join by module
and compare blobs before deducting shared costs.

This projection keeps both original import edges. It uses the four roots
above and the 146 distinct Lean modules cited in the 472 rows at
`ca560c8be`. Count each module once. Fill uncited imports from W17
`7861ba0a8`, then `5f12e83796`, W12 `df3dfa691`, moment, reserve,
meter, installed grid and main in script order. Prefer cited revisions for
direct evidence. SignIssueWire2752 has two cited versions. Select W17
with LegacyImages2752 for the image switch. Override the SignLogA5 family
with the follow-up at `5f12e83796` where present, including the changed
direct citation SignLogA5Returns2752. In total 31 directly cited modules
differ from W17 or are absent there. This is a static scenario across
revisions. In particular the active cache argument still needs integration.

| Roots | Present bytes | Files beyond SecurityClose2752 | Bytes beyond SecurityClose2752 |
|---|---:|---:|---:|
| SecurityClose2752 | 44,870,440 | 0 | 0 |
| SignCallFloor2752 | 15,312,147 | 1,339 | 7,901,423 |
| SignLogBootComplete2752 | 16,060,281 | 1,459 | 8,649,557 |
| SignLogOwnerComplete2752 | 59,802,824 | 2,745 | 14,932,384 |
| SignLogCapLocalWitness2752 | 8,461,962 | 425 | 2,819,284 |
| Four signer roots together | 59,817,411 | 2,750 | 14,946,971 |
| With all cited Lean modules | 63,510,229 | 3,093 | 18,639,789 |

All 8,790 security sources match W17. No additional excluded tables
or unknown imports appear beyond its historical holes. Restoring those
holes could change the overlap. The rows share imports and cannot be
summed. The 343 additional files cost 3,692,818 bytes. Removing the six
direct Uniform2752LowTables citations drops 15 files costing 2,276,448
bytes. This sensitivity check still leaves 16,363,341 incremental bytes.
Removing that evidence from the proof would require a replacement.

Of the full increment, 29 SignMenu files cost 236,695 bytes, 27 ReaderOwner
files cost 118,933 and eight ReaderMenu files cost 25,911. ReaderPhysical
adds zero. Assigning all 64 paths to W19 would leave 18,258,250 bytes
before other shared allocations. This is a prefix estimate pending the
group 3.1 manifest. Across the increment, 1,977 names starting with Sign
cost 9,825,420 bytes. Even this subset after removing SignMenu costs
9,588,725 bytes against the tentative 2,048 KiB signer allowance.

The available matching logs cover 607 successful durations totalling
24,862.93 serial seconds and 616 peaks up to 7,747,715,072 bytes at
SignLogPathPrefix2752. That leaves 2,486 durations and 2,477 peaks unknown.
The integrated package, wall time and per-process limits remain open.
