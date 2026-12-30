# Completeness for the retained log trial at 2,752 bytes

**HOLD complete.** Reviewed [TopInputs](TopInputs2752.md) and
[WrittenCoverage](WrittenCoverage2752.md) at 227d7e136b. The exact
consumer is [retained_transfer](../../src/Uniform2752ReaderLogAssembly.lean),
which applies [retained_win](../../src/Uniform2752ReaderRetained.lean)
to S = [SignerLog.sub](../../src/SignLogImage2752.lean). This note
covers the installed 26-payment log. For the proposed 15-payment
version it complements LogBaseline2752.md §§2–3 on branch
bramcohen/w10-logbase at 71b8752398. The conclusions differ.

| Input | Verdict | Outstanding work |
|---|---|---|
| Keygen totality | PASS | Specialize to S with unchanged keygen |
| Verification limit, wire, query, accepts, verify | PASS | Use the log submission throughout |
| S11 signing paths | HOLD | Actual entry, paid continuations and issued-byte verification |
| A4 shared key event | PASS on paper | Instantiate the finite draw and delivery proof in Lean |
| A5 joint tail on installed log | HOLD | Active rows and control of absent output including cutoff |
| A5 on proposed capped log | HOLD | Physical rows and boot with paid progress |
| Direct budget | PASS | Use the same lost event in both estimates |
| Honest footprint | PASS by construction | Include it before forming the reader preparation |

## Which submission

The [main image](../../src/Images2752.lean) uses Signer.image.
SignerLog.sub at the reviewed main tip uses log code 955d7e95a00b.
On branch bramcohen/w8-cap-active the ancestor 118e0fcedb has the
same log instruction bytes in src/SignLogCode2752.lean, with
src/Images2752.lean also selecting them. Commit 3573ac44aa changes
80 words to eb9d8170d58f. The latter code is present at 6ec9f6fc9e
and on bramcohen/carbon-a1-caporders at 1554cf5e30. All log versions
have 8,006 words. The [checker](scripts/LogCompletenessReview2752.py)
reads the packed Lean literals. It also accepts the pre-cap and capped
code files in that order for comparison.

In particular the 26-slot signing and row wrappers cited together
with the capped tail by WrittenCoverage cannot be combined by name.
[LogReader.ofRecord](../../src/Uniform2752ReaderLogRecord.lean) separately
asks for images2752 = S. The three projections key_same, verify_same
and sizes_same suffice for the corresponding projections only.
The retained log inequality itself does not require this equality.

## The actual interface

Apply [completeness_of_lost_key_run](../../src/Uniform2754CompletenessLostKeyRun.lean)
to S with lost = KeygenTie.plan.lost. This gives precisely the
complete argument before any security estimate. It avoids a dependency
on the full assembly of TopInputs, including the signing moment,
signing resource ledger and security conclusion.

1. At every hash and secret obtain some keygen output by
   [total_2752](../../src/Top2752KeygenTieFull.lean). Unfold the keygen
   projection of the two submissions. The layout, sizes and keygen
   image agree. The earlier branch-only assessment of the key ties
   is stale at the reviewed tip.
2. At every hash, secret, message, generated key and returned signature
   prove a successful verification. Use [verify_sign](../../src/IssuedSignatures.lean)
   with [limits_proved](../../src/VerifierLimits2752.lean) applied to
   Keygen.Image2752.image and the actual signing image. The cycle
   constant 502029 is below 2^36. Use [IssueWire](../../src/SignIssueWire2752.lean)
   with the split-salt raw wire, SplitSalt.ask and the path predicate
   accepts, specializing the verifier projection to S. Its verify
   theorem consumes the path predicate. The proof that an issued
   buffer satisfies that predicate belongs to S11.
3. Bound the probability of lost for every fixed secret. For every
   fixed secret and message bound the joint probability that lost
   is false and the signing run has absent output. Use a single oracle
   for this joint computation. Only the second term receives the
   factor 2^256. [frames_only_budget](../../src/HonestPointwise.lean)
   gives equality with FAILURE for 2047/2^139 and 1/2^395.
4. For the other argument of retained_transfer take the union of
   [logDomain](../../src/Uniform2752ReaderLog.lean), the coefficient
   requests, the preparation's extra coordinates and the footprints
   of the lifted S.everyMessageSucceeds sk over all secrets. All
   index sets here are finite. Subset inclusion is immediate. The
   key-event domains below can be chosen separately.

## A4 review

[TopKey](../../src/Uniform2752TopKey.lean) asks for D sk, covers, a
Draw at every one of 411 sites, and an implication to EmptyRoot for
**every table** giving none. [SignLogTopLoss](SignLogTopLoss2752.md)
supplies a paper construction beyond the pair estimates cited in
WrittenCoverage. The [plan](../../src/Top2752KeygenTie.lean) maps the
successful pair by narrow, so testing none is exactly the full scan
miss. The fallback public key is irrelevant to this event.

* Enlarge the lifted lost footprint by all one-block queries. At each
  site reserve the two child header classes. [Scan](../../src/Top2752Scan.lean)
  separates tip and join kinds. Leaf indices are 312…411 and 0…311
  on the two heap ranges. A join's depth and offset identify its
  index. The 822 headers are distinct. Terminal triple preparation
  reads outside these classes.
* Keep the high 136 bits in each reserved word and the whole exterior
  in the prefix. Use the remaining low 120 bits as the free array.
  The two child query lists and selected index lists depend on their
  descendants and source indices, before their own twin filters.
  Thus they are fixed by the prefix. Deduplicate queries before
  assigning coordinates and pad to four times the child cap.
  [schedule](../../src/Uniform2752TopScan.lean) bounds that number by
  2^15. Free payload fields give ample padding addresses.
* The lazy prefix plus pending pairs equals the discovery stream
  through its saved half-step. A failed request can update descendant
  state without extending the immediate list. The invariant allows
  this. In [recovery](../../src/Top2752Recovery.lean) each moreB step
  consumes a queued pair or advances a half-step. The cap deficit
  plus remaining half-steps suffices, even for unequal child lengths.
  useB reuses by index pair. On the selected list each pair comes
  from children unique in their full lists by loneB. Therefore no
  other occurrence can have the same query as a selected occurrence.
  This is the reason query deduplication preserves the required count.
* A unique low word at such a coordinate guarantees full-value
  uniqueness. Each counted match then gives a distinct usable pair.
  Supply delivery five at tips, the pre-filter selected length at
  internal children, and zero at the root on a miss since rootPick
  found no pair. This gives the two full-child implications in
  EmptyRoot. The charge is (102·4 + 309)/2^142, below the direct
  key allowance. What remains is formal construction of the split,
  prefix invariance and delivery witness for this plan.

## Installed log with 26 payments

**S11.** At 118e0fcedb on bramcohen/w8-cap-active,
src/SignLogIssuance2752.lean provides signing' at 2^25 and 26 from
entry, loaded and Visits'. Specialize or port to the installed S.
On bramcohen/w8-log-actual at 6459173d65,
src/SignLogTargetPaid2752.lean supplies loaded from initial_inputs.
For entry prove an actual path from startup to rejection or the
initial ready state, with a common generated-key and HT3 witness.
Choose Extra so the invariant persists and suffices for the paid
proof. Visits' quantifies over every indicated live state and Paying
successor. Establish its return path to the decremented ready state,
rejection or Issue at this callback digest and salt. If using only
reachable states, supply the strengthened loop and derive reachability
at the call site. Carry the selected records and last writes through
pack, then prove the accepting verifier path for the generated key.
A vacuous paid invariant cannot supply the successful startup case.

**A5.** On bramcohen/w8-log-actual at 6459173d65,
src/SignLogMarkTail2752.lean gives TargetStages.tail conditional on
both of the following.

* HasRows sk m μ for every secret, message and mark. In
  src/SignLogKeyTail2752.lean every finite D must admit a covering
  enlargement E with ActiveRows. For each ReadyPhys environment,
  selected digest and place, eligible stage and arbitrary refresh,
  supply FirstPass for the actual failed predicate after painting
  the locked regions and installing the row. The reader's first
  facts alone do not identify this execution.
* ActualCover sk m for every secret and message. For every oracle
  and successful scan root, absent output must imply gaveUp on the
  same marked physical job at 2^25 and 26. The sufficient route in
  src/SignLogActualCover2752.lean requires Front, LowerPaths and
  Room for the same invariant and started state. The example room
  inequality in [ActualCover](SignLogActualCover2752.md) only tests
  hypothetical step allowances.

The [log fuel analysis](Uniform2754WorkerThreeLogTail2752.md) §5
reports an obstruction to that universal implication under the
stated segment correspondence. Thus this is more than a missing
transcription. There is no conclusion here that the probability
requirement itself fails. For a direct probabilistic route split
good-key absent output into cases with and without model exhaustion.
If the exhaustion part costs at most 2^−395, the remaining part may
cost at most 15659/2^398 using the sharper A4 bound. Indeed

    717/2^142 + 2^256 · (1/2^395 + 15659/2^398) = 1/2^128.

This requires a new joint bound on the residual event including
unfinished runs. It would use the generic budget directly. It
would not establish the separate universal termination requirement.

## Proposed cap with 15 payments

Apply [cap_tail_le](../../src/SignLogCapTail2752.lean) to this S.
Its capPlan has the same tree, fallback and key map as KeygenTie.plan.
At 6ec9f6fc9e on bramcohen/w8-cap-active,
src/SignLogCapActiveTail2752.lean supplies physical_stages. For
physical_capped_rows supply PhysicalRows sk m μ ok for each covered
enlargement and every mark. For physical_cover supply LogCap.BootPaths
sk m, including the paid progress needed to prove the stopping
implication. LogBaseline §§2–3 detail these inputs.

For S11 use [CapIssuance](SignLogCapIssuance2752.md) at absolute
remaining fuel 2^25−i and slots 15−j. Preserve the moving limit
i + 2^21 j < 2^25. Supply startup, the paid continuation with actual
route evidence, rejection on inactive successors and verification of
the emitted bytes. A5 can stop its argument on an inactive successor.
S11 still needs the physical exit. Neither the 26-slot signing'
statement nor the old ActualCover supplies this capped proof.
