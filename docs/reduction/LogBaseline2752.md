# The five signer-dependent inputs on the 2,752-byte log route

## Scope and theorem boundary

Take S = `SignerLog.sub` with the capped 8,006-word signing image
(digest prefix `eb9d8170d58f`), the original keygen and verifier, and
pg = `machinePrograms S`. Use F = 2²⁵ absolute indices, 15 payments and
L(j) = F − j·2²¹. At a live scan j < 15 and i < L(j). The refusal limit
inside a paid tree is 14. These three counters have distinct meanings.

Landed below means present at `37f6b7af87`. At that revision
[Images2752](../../src/Images2752.lean) still selects the old signer and
[SignLogImage2752](../../src/SignLogImage2752.lean) still has the pre-cap
log. Installing the cap and switching the submission are separate changes.
For switch (b) define both submissions from the same three images, as in
`bramcohen/w10-preview`, `src/Images2752.lean` and
`src/SignLogImage2752.lean`. Then `SignerLog.sub_eq.symm` supplies
`images2752 = S` to [LogReader.ofRecord](../../src/Uniform2752ReaderLogRecord.lean).
A sign-only edit to the log module leaves this premise open. Rebuild
image-dependent consumers after the switch, including the explicit
sign image argument to `limits_proved` in
[SecurityClose2752](../../src/SecurityClose2752.lean). Equality of sizes
alone only transports input types.

| Obligation | Final consumer | Status for capped S |
|---|---|---|
| Reader rows | `Log.physicalReader`, then `LogReader.ofRecord` | Abstract row laws landed. Physical calls, list bounds and readout still needed. |
| Issuance S11 | `images2752_complete.issue` and `SignEvidence.issue` | Open. Successful exit alone gives no verifier path. |
| Joint tail A5 | `images2752_complete.tail` or `FailureEvidence.direct` | Conditional theorem landed. Stage model supplied on a branch. Physical rows and boot plus paid progress remain. |
| Service | `Log.physicalReader` panels, bounds and transfer | Generic clock, fee and comparison reductions landed. One physical population and its replay still needed. |
| Last writer | `installedPath2752_place.lastWriter` | Open. Requires successful trace extraction and agreement with the selected service. |

The order matters. Derive completeness using keygen totality, verifier
limits, S11, the key bound and A5. This needs no security estimate.
Use completeness in `retained_transfer`, then finish the reader and
apply `images2752_security` with the separate bill and key-call bounds.
[Assembly2752Limits](../../src/Assembly2752Limits.lean) also requires
sign resource evidence and the compression moments. The five items do
not exhaust those obligations. Branch references describe available
source interfaces, without claiming successful builds or landing.

## 1. Reader rows

For each adversary a and Q with 380724 ≤ Q and Q−2 ≤ 2¹²⁷,
[LogReader](../../src/Uniform2752ReaderLog.lean) needs a finite D
containing `logDomain a`, four rows indexed by raw table ρ and secret sk,
and for **every** ρ, sk, address and exterior x the following data.

| Field | Required type at the selected indices |
|---|---|
| ft | `UpperFacts (Ut ρ sk) t x 3` |
| fs | `UpperFacts (Us ρ sk) s x 2` |
| fb | `UpperFacts (Ub ρ sk) b x 1` |
| fo | `OwnerFacts (Uo ρ sk) p x` |
| rows | `RowsPremise D Ut Us Ub Uo` |

There are three separate interfaces here. The first-pass facts in
[MaskFirstFacts](../../src/Uniform2752MaskFirstFacts.lean) require a
draw split, nondraw short test, injection of the reference offers on
nonshort inputs, carry, loss at the indicated rate, and issue for
`exhausted ... 14 = false`. The upper conclusion excludes the installed
zero witness. The owner conclusion gives a first one exit on the installed
block with the original carry. [RowsPremise](../../src/Uniform2752SecurityImages2752.lean)
asks for four W decisions through a record, a joint law with first marginal
`avgKeys nu (Experiment.original D)`, and record recovery on its support.
For this type alone take the four decision functions as record, project
each component, pair each sampled key with its record, and use identity
as keep. Mapping first projection recovers the original law and every
support point is on the graph. For the physical construction prove the
same recovery on the actual preparation. The additional
[RowFactors](../../src/Uniform2752ReaderRecord.lean) input to conversion
uses Unit and `fixedFactors` for rows constant in ρ and sk.

**Available source.** On `bramcohen/w11-issue-repair` at `bf4bab3639`,
`src/Uniform2752ReaderCylinders.lean`, `src/Uniform2752ReaderRowsLog.lean`,
`src/Uniform2752ReaderShortListsLog.lean` and
`src/Uniform2752ReaderIssueFacts.lean` define Calls, the four rows,
Lists and the four fact constructors. Check the types before using
them. The image parameter of Projections does not prove trace
correspondence. Lists still has a bound field. UpperSupply and
OwnerSupply still need start and readout.

**Missing construction.** Enlarge D by the lifted every-message footprints
and the bounded service trees. At fixed upper data take successful
post-leaves call records and the examined partial maps of the same
capped image. Pair runs until each next request before comparing
answers. Compare only initialized fields, treat the position load and
shift together, and match caller arrivals at their respective links.
This proves cylinder uniqueness and separation. Use the fixed zero-input
chain queries for the three endpoints and recurse on the previous
success and newly included block. At the owner initialize the packed
position, its low digit at 4328, zero capture bytes 5120 and 5121, clean
flags, count banks, zero row-two endpoints, carry and zero PAD. Rebase
the two genuine quarter operands, matching menu calls at return.

Use [ShortListsLog](ReaderShortListsLog2752.md) and
[IssueBuckets](ReaderIssueBuckets2752.md). Reveal prospective fresh
nondraw answers up to the first stop and complete independently.
Include the 257th occurrence of a root-child tag in short once.
For nonshort lists induct on requested reference prefixes with actual
frame starts. Keep pending publication and pending offer distinct,
debit before callback and resume from the saved link. This gives the
same injected tape through acceptance, before refusal fourteen. Read
out the successful upper cylinder against the alleged zero or the first
owner exit on the installed block. A disabled upper tag has no zero.
For the paired proof see `bramcohen/w10-capped-rows`,
`docs/reduction/ReaderCappedRowsProof2752.md` §§1–3. The A5 rows below
have different quantifiers and a different physical entry.

## 2. Issuance S11

For every h, sk, m and pk with
`(evalWithAnswerFn h (S.run .keygen sk)).output = some pk`, prove

    Issued.Signing S wire h sk m (Issued.SplitSalt.ask m)
      (accepts h m pk) (2^25) 15

with the **same** wire, query, validity predicate and slot count as
the verifier and sign evidence. [IssuedSignatures](../../src/IssuedSignatures.lean)
supplies `Signing.parsed` and `verify_sign`.
[SignIssuePaths](../../src/SignIssuePaths2752.lean) uses 26, as does
`signing'` in `bramcohen/w8-cap-active`, `src/SignLogIssuance2752.lean`.
Neither supplies this loop. The landed
[scan state](../../src/SignLogCapState2752.lean),
[guard](../../src/SignLogCapGuard2752.lean),
[caller](../../src/SignLogCapCaller2752.lean) and
[failure](../../src/SignLogCapFailure2752.lean) give local invariants
and transitions. [Emitted.typed](../../src/SignEmittedVerifier2752.lean)
requires emitted and entry witnesses, salt preservation and selection.
Transport those hypotheses to the capped route before reuse.

**Missing proof.** Follow [CapIssuance](SignLogCapIssuance2752.md).
Give `Issued.Signing` an entry path and loop with existential ready
state at remaining counts F−i, 15−j. Retain the actual prefix, generated
key relation, common HT3 pair, tokens, saved tree, tables, history and
padding. A failed top takes reject. For a successful top relate keygen
and sign by identical requests and ordered records through both HT3
passes, then copy and seed the scan. Each scan uses the framed message
request at base salt plus i. Skip and blocked restore advance i only.
A failed paid visit records its first failing stage and advances both
counters, testing the new moving limit and closed slot. Preserve actual
path witnesses through reject, resume or issue. An inactive successor
must take the reject path for S11 even when A5 requires no successor.

For success retain the selected records and callback answer, prove the
last writes and pack at the winning salt, and reconstruct the verifier
path. Run the ring from the indicated cuts, recover the owner root and
invert each sibling quotient using the matching parent tag. Use the
accepted rank to recover the screened digits, then the chain endpoints,
path and next carry at all four layers. At the top recover the saved
ordered pair and the generated pk. Combine with the verification path
and 502029-cycle limit. A proof of `Succeeds` alone loses the output
buffer, selected digest and key relation.

## 3. Joint tail A5

Use `capPlan.lost` from [CapTail](../../src/SignLogCapTail2752.lean)
also for the key bound. For **every** sk and m the target is

    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (capPlan.lost sk)
        (S.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395.

One oracle serves both components. `cap_tail_le` proves this for a
common visit V and stages A given the following three inputs. The direct
budget uses eK ≤ 2047/2¹³⁹ and eT = 1/2³⁹⁵. The stronger 717/2¹⁴²
key estimate requires its own covered draws and miss implication.
`cap_average_evidence` still asks for those and a signing moment model.

The following branch interfaces are from `bramcohen/w8-cap-active`
at `110707d327`, especially `src/SignLogCapActiveTail2752.lean`.
Use its `TargetStages.visit` and `TargetStages.S` throughout.

| Input of cap_tail_le | Supplier | Remaining hypothesis |
|---|---|---|
| ∀ sk m, CapStageModel S V A sk m | physical_stages | None at that revision. It uses loaded, compose, four guards and logReplay. |
| ∀ sk m μ, HasCappedRows S V A sk m μ | physical_capped_rows | PhysicalRows sk m μ ok for every finite E and ok proving Covers E. |
| ∀ sk m, CapActualCover S V sk m | physical_cover | LogCap.BootPaths sk m. |

This supersedes the stage-model gap in [CapCoverAudit](CapCoverAudit2752.md)
for this branch. The remaining two inputs are independent of that
construction.

### Physical rows

`HasCappedRows` allows enlarging every finite D to E with
`∀ s, hashInput s ∈ E` and a nonempty active-row witness.
`src/SignLogCapPhysical2752.lean` gives a sufficient stronger input.
At every live i,j and ReadyCap history and environment with the marked
key test, take every selected digest and place, eligible k and refresh w.
Paint the locked common and prior physical regions, replace the current
tape word, and use the zero installation in the selected region as ref.
Whenever ref reaches stage k prove RowMachine for these actual parameters.
The mark μ is arbitrary. Restricting the statement to marks of one
particular successful startup would lose a quantifier.

**Missing proof.** Use replay to freeze earlier stages and the incoming
target. In `src/SignLogCapMachine2752.lean` and
`src/SignLogCapOwnerMachine2752.lean` construct carry, root order and
overflow as functions of the nondraw part. For every installation with
good root and no overflow, establish Prepared at the actual model start
for HT2, HT1, HT0 or owner. Carry the oriented pending pair and cursor
from §1 through the first stopping answer, now using the actual lengths,
hash projection and control credit. Use a full fresh-address coupling
through the stopping call. Allocate three separate bounds from
`src/SignLogCapOrders2752.lean`, CapEvents, over nondraw assignments.

* Charge failure of Root.Good to Lcap by the reference shortage and
  repetition estimates.
* Charge good-root bucket overflow to deltaCap by prospective tag
  counts on the required installed prefixes, using the parent modulus.
* Charge good, nonoverflowing order length below Ncap to
  enlargedShortCap. For unchanged limits Root.minimum suffices. For
  owner and HT0 use the enlarged supplier lengths and the corresponding
  join lower tails, including earlier shortages in the allocated event.

A proof that the old number of offers is available cannot by itself
bound the third event. The disjoint allocation must respect the exact
CapEvents predicates. Establish fresh ordered indices before applying
the draw law. The conditional reductions then give the active first
pass and table enlargement.

The landed [row_bucket_overflow_le](../../src/CapRowBounds2752.lean)
already gives deltaCap once prospective slots on each side are injected
into an independent table. In stage order 0 through 3 use (capacity,
modulus) = (12250,128), (11800,124), (9270,78), (10988,90). It prices
the exact tag bias by the moment bound
2d·(1+1/d+2⁻¹²⁰)^n / 2²⁵⁷. The respective ceilings are 2⁻¹¹¹, 2⁻¹¹²,
2⁻⁷⁹ and 2⁻⁷⁴. Adding the reader's coarse 2⁻⁹⁸ discrepancy would
already exceed the first two. Use the prospective slots as fixed
indices, with the stopped transcript matching the adaptive physical
addresses. The enlarged shortage allowances are 1/8192, 1/8192, 0, 0.

### Boot and paid progress

`CapActualCover.cover` says that for every h and pair p with
`Top.root Top.scanFull sk` returning some p, no signing output implies
`gaveUpCap` for the job at mark p on that same h.
`src/SignLogIndexedBootPaths2752.lean`, `BootProof.paths`, splits this
into two concrete proofs.

1. Produce a tree with `Returned sk m h p tree` from root success.
   Match the first pass or the descending HT3 completion, using frozen
   COMPLETE lengths for the batch, committed links and stable filtering.
   Keep the selected pair, nonzero result at 0x1010, cleared log,
   secret words 16 and 24, BootSpan and common-query trace of at most
   4,416,094,483 steps. See `bramcohen/w2-boot-return`,
   `docs/reduction/SignLogHT3HeapReturn2752.md`. The conditional
   `Returned.boot` in `src/SignLogIndexedBootProof2752.lean` covers the
   copy and initialization with 33 steps included in 4,416,150,000.
2. Given the root result, Returned, OwnerStartup and Started, prove
   `PaidProgress (tailEntry sk m) tree h (mark p) (visit sk m)`.
   In `src/SignLogIndexedFuel2752.lean` this quantifies over **every**
   ScanAt and selected Paying state. On model success prove Succeeds
   for every fuel ≥ 2,839,000,000 at that state. On model failure f,
   when the successor is active, exhibit ExitLink within that bound
   and ScanAt at i+1,j+1 with (place,f) prepended. Pair physical and
   model traversals on the same answers through the first failure,
   preserving target, pads, saved tree, counts and packed position.
   On failure apply the log or bitmap update, increment and restore.
   On success include the pack and success halt. Sum local step bounds
   within the paid allowance. Justify irrelevance of every omitted
   scratch field by write-before-read. A lemma assuming only reachable
   Paying states would require threading that stronger invariant through
   the consumer as well.

`issue_fuel` uses Loaded, PaidProgress, ScanAt and model Issues with
reserve 471(F−i)+2,839,000,000(15−j). Adding the boot allowance at
zero gives 62,805,287,472 steps. Take the contrapositive for the stopped
driver and use `physical_cover`. This is a fuel argument for A5, with
separate cycle and verifier obligations.

## 4. Physical service and transfer

Put q=Q−2, N=Q−6, H=2¹²⁸, f=2⁻¹²⁸. There is no free-standing
service assumption in the security theorem. On the physical route
[Log.physicalReader](../../src/Uniform2752ReaderLogAssembly.lean)
requires all of the following for the **same** rows, a, Q and D.

1. Tags T representing `avgKeys nu (Experiment.original D)`, live
   implying usable product mask, and usable positive mass implying live.
   Give `panels : T.B → PhysicalTag S.sizes I` and for every fallback
   b₀ use `slots T a Q panels b₀`.
2. One finite nonempty exterior population Ω with Usable, X, fee and η.
   For every b₀ prove [GridBounds](../../src/Uniform2752ReaderGrid.lean).
   With B=|Ω|H², ε=lostMass and sums over Ω and the two H coordinates,
   its count is |¬Usable| = ε|Ω|. Its source inequality is
   `castQ (gridMean (fee + ind η)) ≤ ∑ b, castQ (T.w b) * restAt ... b`.
   Its path inequality is

       ∑ X ≤ |¬Usable| H² + ∑ (fee + ind η)
             + B (2⁻¹⁵⁰⁰ + 3115008 · 2⁴⁰ f ε) + B · 6 N f².

3. Separately supply
   `logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean X)`.
   This lower requirement on the witness X cannot follow from an upper
   bound on its sum.

**Landed reductions.** [ReaderClock](../../src/Uniform2752ReaderClock.lean)
and [ReaderCalm](../../src/Uniform2752ReaderCalm.lean) give safety,
the four prefix reads, suffix timing and calmness for supplied tags.
[Panel.specializes](../../src/Uniform2752ReaderPanel.lean) and
[SitePlan.layer_eq](../../src/Uniform2752ReaderSites.lean) reduce the
channel identification to the supplied plan and cleanliness on frames
and padding. [ReaderActual](../../src/Uniform2752ReaderActual.lean)
gives fee equality and marks given the classifier, prefix budget and
target counts. [source_counts](../../src/Uniform2752ReaderSource.lean)
and [installedPath2752_place](../../src/ReaderGridP2752.lean) consume
the two sides of the grid. `retained_transfer` reaches the installed
experiment, leaving its comparison with gridMean X.

**Missing proof.** Construct the preparation before sampling the service
tape, starts or options. Use the original selector and the same indexed
chain replies on source and placed tables. Reindex free complements.
Keep the normalized owner records under rebasing, the public key,
coins and releases. Prove record recovery, the conditional completion
law, and the installed joint marginal including both secret halves.
Use [GridTransfer](ReaderGridTransfer2752.md) to exchange free cells and
tape at first use before making equiprobable copies. Take X to be the
retained counted win indicator at the destination with the actual
coins. Prove the destination marginal with the lifted footprints and
high-half coefficient seed. This gives transfer and the unusable count.

For source use [ServiceRule](ReaderServiceRule2752.md) on all histories.
Pad each sign by 3,115,008 asks at byte 255. Strip the four initial reads
from the priced history and decode the internal ticket before passing
the reply to the player. Induct on suffix time with the same cache,
processed closure and tape at offset four. A padding repeat retains
its fee. Gate skips precede hidden equality tests. Establish the linked
reserve on prefixes and bound each marked target on the same snapshot.
With η implying terminal signal or a suffix mark and fee bounded by the
suffix rate sum, [charge_bill](../../src/Uniform2752ReaderBill.lean)
gives the local comparison after cancelling the finite four-read term
for nonnegative fees. Use zero payment off tag. Count tagged observations
against T.w times the full atom law including the tape. Apply source_counts.

For path instantiate the common Deep structure and placed gates,
supply §5, Fits, inactive launch, verifier descent and signal. Sum the
three live observer laws and the actual fees. Check the quantifiers on
the residual inputs hIb, hKb and hLb in ReaderGridP. They are **per ω**.
A bound after summing over ω requires a correspondingly summed consumer
or a separate localization argument. This remains independent of a
successful signer switch. Neither the calm clock nor issuance proves
the population, release laws or those residual estimates.

## 5. Last writer on an active sign

Use the placed interface [ReaderGridP](../../src/ReaderGridP2752.lean).
Fix a usable ω and key coordinates a,s. Write k=`key a s`,
h=`gridDestP ... ω a s`, p=`gridServiceP ... ω`, t=tω ω, x=xω ω,
E=`gridIEP ... ω a s`. The exact lastWriter input at pg is

    Keep ω.val a s → ¬ IGen k p t x N → (¬ ∃ j < N, E j) →
      ∀ i < N, real pg k h p t i = Run p t x i →
        IsSign p t x i → Active ω a s i →
        ¬ Diff pg k h p t x (Run p t x i).

Here Active identifies a physical winning place in the retained set of
the usable mask. It is unrelated to the scan inequality i < L(j).
[ReaderSupply](../../src/ReaderSupply2752.lean) provides prefix_agree,
earliestI_launch and signSplitKG_launch. It consumes lastWriter and
Fits. [Diff](../../src/Uniform2752PlayerPathReal.lean) compares complete
next states. Verifier acceptance permits multiple valid replies and
therefore cannot identify this particular service reply.

**Missing proof.** Strengthen the successful S11 trace by retaining the
history before the first winning index and the writer of every field.
Keep supplies all-message success on this destination. Recover the
synchronized prefix, then prove equality of sign results after merging
the **current** grant. Use the following three inductions from
[ReaderR9Proof §2](ReaderR9Proof2752.md) with the
[physical corrections](ReaderR9Recheck2752.md).

1. Scan the actual framed answers in absolute index order from the same
   base salt. Every earlier bare rejection decodes absent. At a paid
   failure use the earlier successful cylinders to identify the first
   failed row and carry. Track status 4 at
   the correct boundary. The local callback refusal maps to a tree miss.
   A 4 reaching caller_four instead halts in reject and cannot precede
   a later success. A bitmap
   or log skip refers back to a previously recorded failure at the shared
   address. Show the corresponding place excluded by the mask in each
   case. Retain the actual advanced index and j, including the new L(j)
   after retry. At the winning active place token, layout and digest
   agree. Thus the first present service lookup is exactly that opening,
   also on a repeated sign.
2. Follow the final writers on this winning visit. Recover field 0 from
   the salt, 1 and 4–47 from the deep closure, 2–3 from the normalized
   menu and physical capture cuts, 48–133 from released chain cuts,
   and 134–143 from recorded nonces, top and carry quotients. Compare
   selected path operands in order for 144–179. For short-branch flags
   a₁,b₃ the five decrements are 7−b₃, 8, 9−a₁, 8, 4+a₁+b₃. Their sum
   is 36. In memory use **0x70000 + 24·cursor**, from 0x710e0 to
   0x70d80. Preserve unused limbs and field padding across failed
   visits. Prove that earlier captures cannot survive in a live slot
   read by the final pack.
3. Deduce equality of all 180 fields, hence equal signatures and packed
   bytes. Decode the internal ticket and use the common grant and reply
   for equality of continuation, history and release state. This gives
   the required negation of Diff at i without assuming synchronization
   after i.

Separately use [FirstFill](SignLogFirstFill2752.md) on actual successful
runs to obtain at least 3,217,187 calls each, even on repeats. Together
with 380724 key calls this gives room for the padding and the suffix
bound. Include Clear in Fits and use the earliest inactive sign for hIL.
These are distinct premises of the same consumer.

## Suggested proof order

Keep one trace with actual startup pair, absolute indices, ordered local
calls, saved state, first failure or accepted records, and field writers.
Project it to the boot and continuation proof for A5, to the accepting
paths for S11, and to synchronized byte equality for lastWriter.
Keep the stronger all-ScanAt quantifier for PaidProgress. Derive the
reader cylinders and refreshed first passes separately with their own
table quantifiers. Finally specialize the physical service to this
same trace and population. This avoids using eventual success to justify
a prefix estimate or using the security conclusion to prove completeness.
