# Section 7 resource estimates and a lossless table option

## Allocation

The register at `d8f692a55` assigns G7 to this family. Signer
completeness, termination and compression each retain their own
threshold. They incur no separate μG charge against the security bill.
In particular the key and tail terms use the completeness allowance
of 2⁻¹²⁸. The moment limit is 65536. Changing the representation below
changes neither quantity. Count the cost of the successful-call floor
in the consuming security argument only once.

For a separate scenario run
`python3 -IB docs/reduction/scripts/SignerClosure2752.py --census BUILDS --ledger`
where BUILDS holds the three dated shared job directories named in the
script. Append `--assignments` to see each module, blob, nearest citation,
size and available measurements. The projection is the static increment
in SignerCensusEstimates2752 at 14c47cd85. Assign each source to the
closest citing root in Section 7 at 7525471ec by import distance, breaking
ties by table order. Assign the four extra roots last at distance zero.
Separate the 64 potential group 3.1 paths and the three HT child-table
families. The rows below partition one scenario. Do not add them to G7.

| Row | Files | Source B | Successful samples | Sample seconds | Planning seconds | RSS samples | Largest observed GiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3.1 overlap | 64 | 381539 | 20 | 771.87 | 2534.95 | 20 | 5.9964 |
| 7.1 | 2 | 6494 | 1 | 20.26 | 60.33 | 1 | 3.3507 |
| 7.2 | 171 | 1489784 | 24 | 1072.37 | 6962.66 | 25 | 5.9753 |
| 7.3 | 342 | 1408988 | 2 | 91.22 | 13715.02 | 2 | 6.6172 |
| 7.4 | 78 | 580153 | 17 | 789.51 | 3233.78 | 17 | 6.2451 |
| 7.5 | 308 | 1290409 | 18 | 633.07 | 12253.37 | 18 | 6.3375 |
| 7.6 | 232 | 1414620 | 56 | 2252.27 | 9304.59 | 56 | 6.8680 |
| 7.7 | 269 | 1372706 | 49 | 1360.15 | 10175.55 | 51 | 6.4932 |
| 7.8 excluding tables below | 1521 | 7826033 | 415 | 17701.78 | 62019.20 | 421 | 7.2156 |
| 7.8.5.5.1 | 4 | 609849 | 0 | — | 160.28 | 0 | ? |
| 7.8.5.5.2 | 7 | 1078688 | 0 | — | 280.49 | 0 | ? |
| 7.8.5.5.3 | 4 | 587911 | 0 | — | 160.28 | 0 | ? |
| 7.9 | 91 | 592615 | 5 | 170.43 | 3616.45 | 5 | 6.4951 |

Planning seconds use the 40.07 s median of 607 successful observations
for each missing module. This is a sensitivity scenario for the current
split. It treats small wrappers and large generated files alike. The
observations are elapsed process times under shared load and omit
separate replay. For W2 after the proposed overlap deduction the samples
alone total 24091.06 s. The scenario totals 121942 s for 18258250 B.
RSS samples include failed runs. The remaining modules have unknown
peaks. Use the 10 GiB process target in G7 for planning. The allocation
of 1400 s and 2097152 B needs redesign even before missing proof glue.

## Trade at 7.8.5.5

Run `python3 -IB docs/reduction/scripts/SignerRowRuns2752.py`. At
7861ba0a8 the script parses all 23 literal row lists in the twelve
Uniform2752LowTables part files. Replace consecutive triples by runs
(length, first index, first amount, increment, line index). Greedily
extend each run while the line index is unchanged, the indices are
consecutive and the amount has constant first difference. Singleton
runs have increment zero. Check exact expansion against every original
tuple and exact reserialization against each original list.

| Stage | Rows | Runs | Literal B | Run expression B | Gross saving B |
|---|---:|---:|---:|---:|---:|
| HT2 | 15593 | 173 | 588692 | 9532 | 579160 |
| HT1 | 27698 | 328 | 1042304 | 18324 | 1023980 |
| HT0 | 14996 | 149 | 565943 | 8303 | 557640 |
| Total | 58287 | 650 | 2196939 | 36159 | 2160780 |

Allow 16384 B for the shared decoder, checks, proof and generator
changes. Net estimate 2144396 B. First option uses unroll in exactly
the existing Cert.linear rows argument and keeps the original checker.
This may increase evaluation time. A second option checks each run's
endpoints to derive the same rowsOKd. Maintain the previous index and
amount. Compare them to the first row of each nonempty run. The other
indices increase by one and the amounts by a nonnegative increment.
Check the lower bound extra at the first row and the cap at the last.
Check line index once and finish at n. By Uniform2752ReuseLines.Line.bill
the two sides at offset t are

    intercept S + slope m ((first + t) S + overhead)
    (initial + increment t − extra) scale S.

The first-amount bound removes truncated subtraction. Both are affine.
For length greater than one multiply the first endpoint inequality by
length − 1 − t and the last by t. Add and cancel the positive length
minus one. For a singleton use its only check. Induct on runs and then
their lengths to obtain rowsOKd from any valid preceding boundary.
The script checks these endpoint conditions with S = 2⁶⁴, as in the
tip arrays, and cap 2⁹⁶. The missing Alias29SearchCost source remains
an integration dependency. The generic argument works at any S.

The new checker would test at most 1300 bills instead of 58287.
The full table still has to expand for parent lookups and checkLines.
As a rough sensitivity estimate, if the row checks take one tenth
of the 601.05 planning seconds across these files and the new proof
and decoder take 20 s, the saving is about 39 s. At zero row-check
cost the same assumptions lose 20 s. No matched timing sample exists
for these files. Prioritize bytes, measure a large part and its parent
before any rollout, and keep the original bounds and table shape.
The two options are alternatives and cannot both claim the savings.

## Direction and compatibility

The register labels 7.8.5.5 as spend at zero μG. A positive change spends μG
and a negative change buys μG. Reconstructing the very same table
has change zero in both directions. In a combined plan add this
saving once if the 23 literal lists are still present. A competing
encoding of the same lists must be compared against a common
baseline. If a tighter bound changes any row, rerun the endpoint
and size checks against that table before adding its saving.

Two apparent sources of margin have no transferable value here.

* SignCallFloor2752 at 7861ba0a8 gives 3219371 calls before
  weakening to 3217187. Against 3115009 positions per issue the
  surplus rises from 102178 to 104362. ReaderCrossChecks2752 and
  AuditNonceWinning2752 at b53e92337 use only the remaining room
  for Q − 6. Both bounds discharge the same inequality, even at
  zero issues where the increased coefficient contributes nothing.
  This does not lower the security bill.
* The conditional estimate 65517.501596 in SignerPriceCheck2752
  leaves over 18 units below the signing moment ceiling. Those
  units belong to the moment check. Neither security cap changes.

For pairing, require a common bill and baseline, compatible proof
choices and disjoint cost changes or a fresh combined estimate.
Sum signed μG changes within each constrained bill before testing
its cap. Sum source and time deltas with the same sign convention.
A missing time estimate leaves the time comparison open. Peak memory
still needs per-module checks. This section has no priced buy to fund
a spend elsewhere.

## Three import changes

Run `python3 -IB docs/reduction/scripts/SignerClosure2752.py --cuts`.
Add `--paths` to list the affected blobs. This uses the 164 primary
Lean citations at 8b8208eba, the four signer roots and both security
roots, taking the cited version of SignLogA5Returns2752. The static
union has 11885 modules. The 485 unresolved import names stay the
same through all three changes. This is an estimate on a mixed source
graph, conditional on those missing sources and other suppliers
requiring no removed imports. It is not a checked release manifest.

| Row | Direction | Δ μG | Gross B removed | Added allowance B | Δ B | Δ s credited | Risk |
|---|---|---:|---:|---:|---:|---:|---|
| 7.8.5.5.12.15 | spend | 0 | 1269041 | 4096 | −1264945 | 0 | medium |
| 7.6.4 | spend | 0 | 24510 | 4096 | −20414 | 0 | medium |
| 7.8.5.5.12.11 | spend | 0 | 716793 | 4096 | −712697 | 0 | medium |

### Direct refusal

At 7861ba0a8 SignDirectList2752 uses two paths. The physical
SignLogRowLimits2752 and SignLogCapGate2752 need the generic one.
Keep listSeries, matchOffer, strictHit, hit_offer and refusal. The
old owner_refusal specialization to gate, screenedRanks and offer
has no other source reference in that tree. Keep it with the old
owner development outside the submission.

Replace the import of Uniform2752OwnerStops by Uniform2752CarryPath
and Alias29Refusal and keep Uniform2752MaskRows. Move only
exhausted_eq_lost from Uniform2752OwnerStops lines 148–190 into the
light import path. This induction uses the Visit, Decision and
exhausted definitions plus lost. The tape index after a cons is
Fin.succ. In the issue branch the gate is true, in the retry branch
only the offer is true and k decreases, and in the skip branch both
are false and the budget is unchanged. The unitPolicy.step_accept
argument already in refusal supplies all three cases. There is no
use of the owner-specific signer_hdec in this proof. Preserve the
old theorem name and have the old owner module import its extraction
if both are built. Check downstream unqualified names for reliance
on transitive opens or instances when rebuilding.

The single removed edge disconnects 236 modules, including the Sr
proofs. This avoids a supplier addition. Do not subtract it from
the current two-root S estimate without checking the merged graph.

### Ordered call prefix

Move calls_split and CallTrace.of_run at HT3LaunchImageCalls lines
17–65 into a small module importing HT3LaunchCallTrace. Its proof
splits the interpreter at an unfinished prefix and substitutes the
state equality from Runs at fuel zero. It needs no AfterAppend
witness. Change the imports in Uniform2752KeygenPrefix,
SignLogA5TraceBound2752 and SignLogHT3LeafPart2752 together. Retain
HT3FirstEntry2752 and HT3Descent2752 explicitly for the keygen
call. Keep the original readout results off this path and import
the new module from their file if they remain in use elsewhere.

The two security roots alone at 9b5586cc3 would lose 99 modules
and 530266 gross bytes. With the signer present count just five
modules, namely HT3LaunchImageCalls, HT3LaunchAfterAppendCalls,
HT3LaunchAfterAppendLoaded2752, HT3LaunchAfterAppend2752 and
HT3LaunchRefill1282752. Count this saving once across 1.4 and 7.6.
Neither cut changes SignImage2752 or the literal HT row lists.
The script checks these changes sequentially. Recompute on the
union with other owners before combining. No timing is promised.

### Leaf comparisons

Uniform2752JoinLeafFlags imports Uniform2752JoinLeafDet. The latter
imports Uniform2752JoinInitialTip to derive the old join preparation.
The A5 clients need the LowerLeaf comparisons. Use the following
split at 7861ba0a8, keeping the original namespace at every step.

* Import Uniform2752JoinLeafBuild in the first part of
  Uniform2752JoinLeafFlags through the end of LowerLeaf. This keeps
  the leaf bit proofs through All.CutJ.bits. LeafBuild supplies CutJ.
  Put the second namespace, with the physical triple address and
  leafFlags for the old join, in a separate old-join client.
* Keep Uniform2752JoinLeafDetChain above this first part. Its
  chain and mark comparisons operate on lower endpoints. In
  Uniform2752JoinLeafDetLeaf keep the first namespace through
  cut_agree. Leave the second namespace with leafDet and
  leafFunction' in the old-join client. The old client can still
  import Uniform2752JoinLeafDet. Keep it outside the A5 graph.
* SignLogA5Marks2752 and SignLogA5Leaf2752 import the retained
  chain and leaf parts. The script checks 387 downstream modules
  including the retained sections for a list of names from the old
  join proof after removing comments. No matches were found. This
  lexical check cannot rule out transitive instances or other hidden
  dependencies. Check both clients on the integrated graph.

The estimate charges both split files in full and allows 4096 more
bytes. The 204 disconnected files are additional to the first two
cuts. Running with `--cuts --timings BUILDS` finds 68 historical
source matches with a sum of 2860.62 real seconds. The other 136 have
no sample. Queue contention, import caching and bundling preclude a
release timing estimate from this sample. As with direct refusal
this is supplier growth avoided. Check the union with every other
section and count each removed file once.

## Sharing installed instruction blocks

7.1.1.2 spend · 0 μG / −0 s / −37041 B · share unchanged instruction
blocks between SignImage2752 and SignLogCode2752, medium risk.

Run `python3 -IB docs/reduction/scripts/SignerSharedBlocks2752.py`.
At 5f12e83796 both code lists expand little-endian blocks of 64
words and one shorter tail. The script expands both, checks their
instruction digests against the respective headers, and verifies
the exact 134 changed indices and the 42-word extension. It finds
86 identical full blocks at the same positions. The data payload
is already shared. No changed block or tail is included.

In the existing Signer namespace define sharedWord followed by
the block index as a Nat constant equal to the original literal.
Use the name there and its Signer-qualified name in SignerLog.
Keep both lists in order and both existing blocks functions.
Unfolding a named argument recovers the exact same Nat, hence all
the same shifts and BitVec.ofNat results. The digests check the
inputs. They do not replace any proof of code placement or layout.

Starting with shortened hex on both sides, charge the definitions
and both references. This saves 39089 B before 2048 B of allowance
for integration. Thus the leading zero saving of ImageSharing2752
at d8fe4be9f is not charged twice. Use only on a manifest containing
both signer variants and retain both image checks. Apply the change
after generation to the submission copy, keeping the canonical
input and checksum for generators that parse literal lists. Recheck
any tools that parse the submission copy directly. Kernel reduction
may cost more with named constants. No time saving is claimed.

## Reusing the boot walk

7.6.1 spend · 0 μG / −0 s / −27879 B · project 18 old HT3Walk
proofs from their event-bearing versions, high integration risk.

Run `python3 -IB docs/reduction/scripts/SignerWalkBodies2752.py`
at the stated inventory pin 7861ba0a8. The script compares printed
theorem headers after erasing only the additional hash binder,
ExtendsWrites output and the distinction between LiveSegment and
FixedSegment, plus the name suffix and whitespace. The selected
original proof bodies occupy 41191 bytes excluding line comments
and blank lines. Keep the original headers and axiom checks. Allow
512 bytes per projection and 4096 bytes of shared restructuring.

For example, apply Snap.finish_writes at any fixed hash. Its output
is a state, a step count, extension of the write history, the same
Steps, the same bound and the same Snap. Drop the extension witness.
No hash occurs in the requested statement. For JAt.combine use the
given hash, take the same state and two counts, forget ExtendsWrites
and apply LiveSegment.fixed to the returned segment. For JAt.range
do this inside each alternative, preserving the index, step bound and
all invariant fields. An additional AgreeAt premise blocks the same
projection for match_insert, match_one and Exit.root_offer. They
receive no credit.

Avoid reversing an entire import edge. Place BootEvents and
ExtendsWrites with the early definitions they require, separating
the projection BootEvents.writes to WalkWrites from the constructors.
Move the stronger proofs to where their prerequisites are available
and put the old wrappers after them. Check dependency order first.
In particular JAt.range_writes needs match_one_writes and its actual
agreement proof. A cheaper fallback is Snap.finish alone with
finish_full_tip_writes available first. Header equality does not
prove the new order works. Count only successful replacements in a
new build, once, on a manifest carrying both proof families.

## Incremental spacing

Run `python3 -IB docs/reduction/scripts/SignerClosure2752.py --cuts --spacing PROJECTION`
with the S projection used by GateVerdict2752 at bd854d335. The script
checks the two manifest digests and uses the source length screen of
NonceSpacing2752 at 9a50903ef. Length does not imply blob identity.

| Scope | Files screened | Source B | Candidate B | After reverting largest 250 | Conditional B credited |
|---|---:|---:|---:|---:|---:|
| 7.10.1.4 S | 2528 | 10640924 | 122939 | 72908 | 61469 |
| 7.10.1.7 extra signer | 1829 | 9345737 | 331299 | 194188 | 165649 |

Each row has direction spend, zero μG and zero time credited. Risk
is medium. The digest of the module, blob and count report is
`9824ee3d6073882b8d912f38da2d22c844849d3ef847f30c1d59ff75e26ae277`.

For S retain the verdict exclusions except the Sign prefix. Also
exclude HT3Launch and SignLogCode2752. On 2496 non-Sign files take
only spaces around =, →, ∧, ≤, ≥, ≠, ↔ and ∈ with the word or closing
delimiter on the left and a word on the right as specified in
SignerSpacing2752.py. These sites yield 115000 B. The 32 Sign files
add 7939 B including 5755 B for colon, assignment and comma. This
last class was already priced outside Sign. The script skips strings,
comment lines, scopes, imports and diagnostic commands conservatively.
Check syntax extensions and layout before accepting any edits.

The extra group uses the same operators and punctuation on the
post-cut signer prefixes in the script. Exclude every S module by
name, the boot and HT3 walk families, HT3Launch and image and code
files. This is a separate supplier scenario. Recount after other
edits and never apply both estimates to one file. Half the gross
rounded down allows the largest 250 reversions in each group. The
floor before validation is zero. Preserve the working tree sources.
In a submission copy require identical parsed commands modulo
locations, then identical elaborated declarations and attributes.
Restore ambiguous cases. Recheck the full verifier and kernel.

The S manifest contains the five removable HT3Launch files from
7.6.4 with total 24482 B, hence 20386 B after the allowance in S.
Use 20414 B only in the supplier estimate. Neither the 236 direct
refusal files nor the 204 old join files appear in this S manifest.

## Short names within a bundle

Append `--aliases WINDOW780.tsv` to the spacing command above.
Use the frozen window order at digest
`6a73152d19401fac81cf8dbbd7ab89f7e227bf616146ee553b949c0f8d312359`.
After the same file and line exclusions, count exact identifier tokens
and charge one new open command per profitable name per S bundle.
Charge once per file outside S. In each case the full UTF-8 command
cost and newline come out of the savings. The original open commands
still count. The candidate aliases have three ASCII characters.
For instance, after importing the dependency one can use

    open BitVec renaming ofNat → bN7

A project precedent is IssuedOfferExample at 9b5586cc3. Replace
BitVec.ofNat by bN7 only where both resolve to the same declaration.
Do not replace the prefix of a longer name, string, declaration name,
quotation or diagnostic. The script counts text candidates and leaves
the actual name resolution check to the verifier. Revert any scope
with an unavailable import, name conflict, change to a declaration or
expensive extra lookup. The intended change leaves every proof term
unchanged. In particular there is no new definition to reduce.

| Group | Profitable commands including fields | B after commands | Field B withheld | Half of remainder |
|---|---:|---:|---:|---:|
| 7.10.1.2 S | 355 | 75960 | 18068 | 28946 |
| 7.10.1.3 extra signer | 602 | 19093 | 5317 | 6888 |

Use spend at zero μG, zero seconds credited and medium risk for
each. The largest two S contributions before the reserve are 22485 B
for BitVec.ofNat and 20329 B for MachineState. Keep all field
applications unchanged in the priced plan. Rewriting dot notation as
an ordinary application may need parentheses or different arguments.
The table withholds those proposals in full. Candidate bytes are
within names and exclude the spaces priced above. Recount on the
retained declarations after any pruning. The reserve also covers
possible splits into smaller scopes. No timing benefit is assumed.

## Buying checking time with packed windows

7.10.2.3 spend · 0 μG / −4.45 s / +6144 B · skip packed blocks
before decoding signer windows, high timing risk.

Run `python3 -IB docs/reduction/scripts/SignerWindowCosts2752.py BUILDS`.
In SignOfferZeroCode and SignOfferUpperCode there are 22 concrete
symbolic runs using OfferZero.region. SignLogRun2752 takes the
42-word extension by dropping 7964 words. These sources are identical
at 2d983209f, 7861ba0a8 and 5f12e83796 and in the shared a5lower2
job at 20261230T150400. Their logs give the following CPU sample.

| Source | User s | System s |
|---|---:|---:|
| SignOfferZeroCode | 45.35 | 3.67 |
| SignOfferUpperCode | 52.80 | 3.88 |
| SignLogRun2752 | 41.30 | 3.47 |

Factor the list of full 64-word Nat blocks X out of each code
definition, retaining the short tail T. Let D decode a list of
blocks by the existing flatMap. For the original drop index i put
q = min (i / 64) X.length. Replace the dropped list by

    (D (X.drop q) ++ T).drop (i − 64*q)

before taking the same length. Indeed X is its take q followed by
its drop q. FlatMap preserves that append and the existing length
lemma gives exactly 64q decoded words on the left. Since 64q ≤ i,
dropping i removes this prefix and drops the difference from the
remainder. This includes the short tail and windows crossing blocks.
Expose this identity as a lemma and rewrite at the placement proofs
at_region and code_at. Keep symbolic evaluation on the reduced
expression. Neither the instruction list nor any query changes.
The shared full-block names of 7.1.1.2 still work in X.

The script checks all 23 windows on the digest-checked inputs.
Instead of dropping 41672 decoded words, the expression skips
642 blocks and 584 decoded words in total. This is a count in
the expression. It is not an interpreter profile. In particular
kernel sharing or eager evaluation could remove the advantage.

Allow 6144 B of additional source and 6 CPU seconds for the generic
lemma and changes to consumers. Hold system time fixed. At 10 percent
of user time in old prefix reduction and 75 percent of that cost
removed, the saving is 139.45 × 0.10 × 0.75 − 6 = 4.45875 CPU seconds.
The same assumptions at 20 percent give 14.9175 s, at 5 percent lose
0.770625 s and at zero lose 6 s. Use no measured time credit until
a matched build including downstream callers and kernel replay.
Do not also count the 150.47 CPU seconds as a separate saving.
