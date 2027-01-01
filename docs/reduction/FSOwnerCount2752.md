# Owner calls and the strict reserve at 2,752 bytes

**Paper count.** For a visit beginning at the ring entry, the
number of hashes outside the fixed build, the owner search including
completion, and its callbacks is **zero** on both success and failure.
The strict reserve 96 suffices. The important qualification is the
meaning of search. The machine can generate a second list of join
entries. The old one-list trace bound cannot simply be assumed for
the whole run. Below is a way to include those entries without
changing a single strict sheet row.

This answers the count question of [FSReserve2752](FSReserve2752.md).
The physical reasoning uses the entry, memory and execution invariants
of [Signer visit §§3–5](Uniform2754WorkerThreeSignerVisit.md) for
[the signer image](../../src/SignImage2752.lean). It does not prove
the fresh oracle coupling, the gate's accepted mass on that coupling
or the entire signer budget in Lean.

## 1. Boundary and call classes

In [SignMenuRoute2752](../../src/SignMenuRoute2752.lean) the inherited
field Request.extra is equality of retained memory words.
[HeadCalls](../../src/SignHeadStages.lean) and
[SaltCalls](../../src/SignSaltPath.lean) describe lower tree calls
with frame conditions. None is the numerical extra of
[StrictCalls](../../src/Uniform2752StrictCalls.lean). Use the actual
trace from PC 0x69cc until return to the retry scan or termination.
The initial owner state has the height and position, cap bytes,
path and menu tables, retry words and retained data supplied by the
ring entry in [SignLoadedVisits](../../src/SignLoadedVisits.lean).

[RingEntry.run](../../src/SignLogRingEntryUncapped2752.lean) follows the
failure-log signer from 0x69cc to 0x6a8c without a HASH request.
The 46 metadata slots cost 19 ordinary instructions each, plus
one for each conditional subtraction taken for the position or
its sibling. The prologue and exit add 19 and 8. This gives
exactly 901 plus [the subtraction count](../../src/SignStoreRingLoop.lean)
steps and cycles, between 901 and 993. With x2 at 0x18d0, the
selected height and the menu parameters, `RingEntry.ready`
identifies the initial state at row 45 and the block price from
the packed cap bytes. Executing the rows is a separate step.

All calls count compression blocks. The HASH sites below use a
single 64-byte request each.

| PC in hex | Charge |
|---|---|
| 6b54, 6c04, 6c68 | Fixed ring rows 45 through 2 |
| 70a4, 7110 | Quarter and half chains on cache misses |
| 6fbc | One per new owner tip |
| 7934, 8118, 897c | One per newly computed internal pair at heights 4, 5, 6 respectively |
| 2130 | One per issued owner offer |
| 1374, 74bc | Failure and success halts, zero HASH |

For the failure-log image,
[MenuRoot.run](../../src/SignLogMenuRoot2752.lean) verifies the 6fbc
row from 6f60 with both half links installed. Reading the two pointers
and packing the request take 23 instructions. After the single HASH,
26 instructions costing 29 ordinary cycles store the reduced words
and return through the saved link. The trace contains just that one
request and the ordinary total is 52 cycles. This leaves the preceding
lookup and any cache misses to the caller.

Here is why there are no further debits.

* In the failure-log image,
  [OrdinaryRows.run](../../src/SignLogRingRowsUncapped2752.lean) checks
  the 155 instructions at 0x6a8c and follows rows 45 down to 2
  through the entry to the copy loop at 0x6cf8. It charges the
  degrees in the packed records. When those give the fixed price,
  `Done.execute` recovers the same three block totals for every
  continuation fuel. The row buffers and path stores leave the
  failure log and menu parameters intact.
* Seed 11a0 belongs to initial setup. The scan reads the next digest
  at 1268 once per answer, before any lower tree. The next scan
  uses the advanced counter and saved seed. The one-block scan
  debit is visible in SearchTasks as subtraction of one from
  model.charge. [Owner retry](../../src/SignOwnerRetry.lean) gives
  a zero-block return, including exhaustion and stop. A retry through
  the outer scan begins another answer. It never rehashes the seed
  or the old digest inside this owner visit.
* In the failure-log image, [RingCopy.run](../../src/SignLogRingCopyUncapped2752.lean)
  covers 0x6cf8 to 0x6d8c. With x2 at 0x18d0 and x19 pointing to
  the aligned source buffer at or above 0x80000 within the 24-bit
  address space, the two loops copy 44 sibling triples and
  8 × 2^height label triples. Setup also copies the guard.
  The complete transfer takes 1,737, 3,017 or 5,577 ordinary steps
  and cycles at heights 4, 5 or 6 respectively, with zero HASH
  requests. The log words at 0x58200 through 0x582d0 lie between
  the label and sibling destinations. Both the log invariant and
  the menu parameters survive the copy.
* [RingRows.to_menu](../../src/SignRingToMenu.lean) counts
  price d 44 exactly. By prices and [exactCosts](../../src/Uniform2754CallsTrace.lean)
  this is F=780143,793974,807293 respectively. Row-two copies,
  flag clearing, dispatch and frame initialization use no HASH,
  as in [to_seek_funded](../../src/SignOwnerFunded.lean). A truncated
  execution costs at most the full prefix allowance.
* [MenuChain.run](../../src/SignLogMenuChain2752.lean) on the
  failure-log image accounts for one quarter or half chain
  from a ready frame at 0x7028. The two-record request at
  0x70a4 is followed by seven unary requests at 0x7110, in
  serial order 6 down to 0. Saving the chosen degree and
  the endpoint is included in the 243 instructions, eight
  one-block calls and 259 ordinary cycles. This counts one
  chain when called. The cache tests decide which calls occur.

* Labels are computed from the reply already in registers or
  memory. The owner tree's parent moduli are 128,512,512, then
  zero, one or two copies of 16, then 256. The menu tip uses
  the low byte. The shared [pair routine](../../generators/ht3_image_2752.py)
  uses remainders and products on the two words, with no second
  query. Even a non-power-of-two modulus would only change the
  arithmetic. The HT calls before the owner entry have separate
  charges.
* On the failure-log image,
  [OwnerDraw.around](../../src/SignLogOwnerTip2752.lean) gives the
  same ordered queries and block budget as the menu trace. At each
  of the three heights the call takes seven ordinary steps. On
  return, labeling the new tip, checking n older entries for a
  twin and advancing END take at most 7n + 9 more. The stores
  preserve memory below the frame. For frames at 0x101000 or
  above, this includes the failure log. The menu trace and its return
  convention are hypotheses.

* [OfferReady.dispatch](../../src/SignOwnerOfferRoute.lean) and
  [issued_bounded](../../src/SignOwnerOfferRun.lean) debit one
  exactly on issuance, including refused draws, a veto, and the
  last offer. The saved offer counter starts at 722181 and
  decreases before each callback. No credit gives a zero-block
  return. A continuing callback restores the search cursor. All
  continuations share this same counter by [loop](../../src/SignOwnerOfferLoop.lean).
* The selected callback retains the reply and child pointers.
  The [owner codec](../../src/SignOwnerCodec.lean) uses saved
  marks, sibling quotients and the stored nonce. It has zero
  additional HASH cost even at partial fuel. The return with
  status four also stops without hashing. Neither the accepted
  digest nor a selected chain is replayed. Thus the optional
  replay in Visit can be empty. Keeping the sheet's +1 is safe.

## 2. Work on the two lists

At height d put w=2^d and take the nonroot limits from
[owner frames](../../generators/owner_image_2752.py), starting
at heap depth one.

| w | Nonroot limits, last one the tip | Half cap k |
|---:|---|---:|
| 16 | 9667, 2319, 1183, 616 | 25 |
| 32 | 9667, 2319, 1183, 162, 274 | 17 |
| 64 | 9667, 2319, 1183, 162, 77, 211 | 15 |

[OwnerDispatch](../../src/SignLogOwnerSeek2752.lean) checks the
failure-log signer at 0x7798, 0x7f7c and 0x87e0. The initial empty
root reaches its first left child in 13 ordinary steps. Seek can
reach the tip at offset 65 or the full handler at 150. A batch
draw takes nine steps to full or ten to the row loop. The first
equal partner selects both child pointers and reaches offset 90.
These offsets count instructions from seek.

The capped signer replaces instruction 38 with a call to 0x3c18.
`OwnerDispatch.shared` checks this target and the other 64 words
of the owner block at each height. The partner loop starts at 39.
Each unequal label returns there in four steps. The final match
takes nine steps and exhaustion takes five.

The [branch check](../../src/SignLogBranch2752.lean) follows both
successors in the original signer. Every path of the proved length
that reaches the proved exit PC must fetch identical instructions
in the capped signer. In particular, a full seek ends at 150 after
four steps, before fetching the changed handler. Continuing from
150 for two more steps in the original signer cannot reach the
six-step seek exits at 6 and 65.

A first list includes its completion in mode one. For each
nonroot site, END starts at START and advances by 32 per entry.
The check against LIMIT precedes a new entry. A suspended parent
retains its END and completing the site saves that END at COMPLETE.
Thus the number of first entries is bounded by the site limit.
For a tip the second pass copies existing pointers, making no
new tip. A tip costs one HASH and demands the two indexed halves.

By [Lower inputs §3](Uniform2754WorkerThreeLowerInputs.md) the
validity flag at offset 56 is set independently of the computed
value. Link writes, other fills and callbacks preserve it until
the next visit. Hence each of 2k half and 20 quarter entries per
owner costs at most eight blocks, one pair and seven unary steps.
A hit is free at that record. The 24-block miss bound in
[Menu.fill](../../src/SignMenuMiss2752.lean) includes up to two
quarter fills. Adding 24 for every half and then charging its
quarters would duplicate work.

More precisely let r(k,t) be the least s≤2k with ⌊s²/4⌋≥t.
Use r(k,0)=0. Alternating extensions have compared exactly
⌈s/2⌉⌊s/2⌋ pairs after s reads. Each positive extension after the
first exposes its new index at the first pair. Thus the first
t tip entries require u=r(k,t) halves, split ⌈u/2⌉ and ⌊u/2⌋.
The same argument applied to each side gives exactly

    8 (u + r(5,⌈u/2⌉) + r(5,⌊u/2⌋))

chain calls for complete fills. This is [Owner.menu](../../src/OwnerMenuPrice.lean).
An interrupted entry is bounded by charging that entry in full.
All initial segments use the same pair table, checked below.

Write c_i for the first-list cap at depth i=1,…,d. Let

    J = Σ_(1≤i<d) 2^i c_i,
    C = J + w (c_d + 8 (2k + 20)).

The first lists and menu cost at most C=cost(search w). This
also follows by assigning each record its depth, site, entry
and step slots. The root stores no entries.

In mode two a join iterates through filtered child pointers.
The [completion loop](Uniform2754WorkerThreeSelection.md#42-completing-and-filtering)
looks up both links in the first list. Reuse performs no HASH.
Otherwise the matched block hashes the pair, appends a record
and writes its pointer. Both routes advance USED by four and
check STOP before continuing. There are at most c_i pointer
writes before filtering, which occurs after this loop. Charge
a final incomplete append against the next pointer slot. Thus
at most J further hashes occur, uniformly in collisions, list
lengths and stopping time.

The two limits are genuinely different. At one join with 2319
children on each side give all entries the same join label and
distinct whole values. The first 9667 alternating matches involve
only a small square of the two lists. In left-major order the
first 9667 matches contain just 490 of those pairs. This permits
9177 new pointer pairs at that join in the local list calculation.
This example tests the proposed per-site accounting. It makes no
claim about the probability of reaching the site or the existence
of a full execution realizing all maxima.

### Installed rows in the capped failure-log image

[OwnerSetup.run](../../src/SignLogOwnerSetup2752.lean) checks the
instructions at 0x74c0, 0x7c28 and 0x840c. Setup stores 1,150,000 in
the low word at 0x100010 and leaves the upper word unchanged. The
first three nonroot capacities are 12,250, 2,640 and 1,250.

`Built.arena` reads x9 just after the last row. The 396-step finish
includes a 390-step call that reuses x9 to clear the head banks.
The call zeroes 64 doublewords starting at each of 0x163b40 and
0x23b090. All other memory agrees with the state after allocation.
At seek entry [Built.funds](../../src/SignLogOwnerSetupInventory2752.lean)
counts one unit per inner slot and 49 per leaf slot.

| Height | Setup steps and cycles including clear | First unused byte | First-pass allowance |
| --- | ---: | ---: | ---: |
| 4 | 1,192 | 0x4c9520 | 528,004 |
| 5 | 1,966 | 0x4e3c20 | 477,284 |
| 6 | 3,509 | 0x562520 | 711,812 |

The allocation ends below 0x800000 in each case. Setup uses zero
HASH blocks. With x2 at 0x18d0, `Built.active` gives the empty
inventory and the initial waiting state at every internal frame.
This establishes the first-pass starting state. It leaves completion
and the charge for an actual prefix to the search proof.

## 3. Exact strict margins

Assign each callback the ordinal of its issuance, even if its
input equals another one. Let v be the Visit using this list,
the first-list trace, the fixed trace and no replay. Let b be
the count of new internal HASH calls in the second list. Set
W = v.work + b. Then physical calls are at most F + W, with
W ≤ C + J + 722181. This statement includes success, veto,
early refusal, exhaustion, and repeat visits, with the cache
cleared on each new visit.

The following slacks charge the **entire** reserve plus the
optional replay. Put H=F+96+1. Read rows from
[strict2752](../../src/Uniform2752StrictSheet.lean). For failure
use row(w.row)+row(8)−H−max W. Row 12 pays sibC 0 separately.
For repeat use row(15)+row(8)−H−max W.

| w | C | J | max W used | Failure slack | Repeat slack |
|---:|---:|---:|---:|---:|---:|
| 16 | 56,890 | 38,074 | 817,145 | 18,403 | 96,655 |
| 32 | 63,258 | 40,666 | 826,105 | 12,923 | 73,864 |
| 64 | 82,234 | 43,130 | 847,545 | 2,343 | 39,105 |

Consequently one can replace the use of Visit.work_le in the
failure part of [stage_le](../../src/Uniform2752StrictCalls.lean)
by this combined comparison. The same applies to repeat_le.
The proof only needs the sum of the row exponents. It does not
need W ≤ row 8. The +1 in row 8 is included in the table.

## 4. Fresh success moment

Here use the same uniform tape, good-case identification of the
physical run and loss hypotheses as [transfer_s](../../src/Uniform2752StrictGate.lean).
The deterministic count above needs none of these assumptions.
For the moment one must show the extended W is covered.

On a good tape [Goodn](../../src/Alias29PortAll.lean) supplies
full lengths at every node and no duplicate child values.
For each requested nonroot prefix, alternating discovery delivers
it before requesting any child beyond its cap. Indeed the list
of matching pairs through the last possible half-step has at
least the required length. Each half-step consumes the new child
against the opposite prefix, resuming at CUR if suspended. Induct
on the height of the node and then the number of requested pairs.
At the tips use the increasing menu prefix of §2. This is the
[scan identity](../../src/Uniform2754CallsScan.lean) with the
physical cursors of [Selection §4](Uniform2754WorkerThreeSelection.md).
At the root there are at least 722181 matching pairs. On the
last callback the counter reaches zero and cannot continue to
another read. Acceptance, veto or a stop can only end the scan
earlier. Thus no good run needs mode two and b=0. The old good
work inequality is enough on this part.

On bad tapes take the full W bound 847545. The old theorem
OwnerPrice with its smaller exponent does not by monotonicity
imply this version. Instead repeat the last estimate in
[OwnerTables.finish_s](../../src/Uniform2752OwnerTables.lean).
For the signing rate R use [fee_power](../../src/Alias29SearchRates.lean)
with exponent four, because

    16 · 847545 = 13560720 ≤ 14979984 = 4 · 3744996.

For i=4,5,6, margins in the same module gives exponent i = 4
and rare i · 2^4 ≤ M/S. Here S denotes the arithmetic scale in
SearchCost. Hence

    Shortage.bill (2^i) · R^847545 ≤ rare i · 2^4 ≤ M/S.

The first comparison uses the same old_allowance as finish_s.
This replaces only its hcharge and rare_bound steps. Apply
Weighted.offered_rt, the **same** root_pay and fee4, fee5, fee6.
The result is

    Weighted.offered + Shortage.bill w.owners · R^847545
        ≤ StrictCalls.S.Sr 0 · R^(fee w).

Finally the upper random variable in transfer_s is the old good
term plus the bad indicator times R^847545. Its expectation
dominates the extended work moment by the preceding cases.
The failure probability still charges every bad tape and the
good-tape rejection probability as in SRequest.failure. There
is no independence assumption between completion work and
failure. This argument preserves the moment budget conditional
on the same fresh tape comparison. It does not turn the image
into a uniform tape by counting calls.

## 5. Proposed Lean interface

Use the namespace and opens of StrictCalls. Write the following definitions in
a new namespace. The physical supplier constructs v from §2 with
no replay. In a finite trace it records b by counting the internal
mode-two misses. At any cut the optional incomplete final work
can be charged as in §2.

```lean
def secondCap : Width → ℕ
  | .w16 => 38074
  | .w32 => 40666
  | .w64 => 43130

structure OwnerRun (w : Width) where
  v : Visit w
  second : ℕ
  bounded : second ≤ secondCap w
  physical : ℕ
  accounted : physical ≤ v.calls + second

def OwnerRun.work {w} (t : OwnerRun w) := t.v.work + t.second
def OwnerRun.extra {w} (t : OwnerRun w) :=
  t.physical - (t.v.calls + t.second)
```

The target statements after construction are

```lean
variable {w : Width} {Ω : Type} (trace : Ω → OwnerRun w)

theorem within : ∀ a, (trace a).extra ≤ reserve
theorem padded (t : OwnerRun w) :
    t.physical ≤ overhead w + t.work
theorem fail_cap (t : OwnerRun w) :
    overhead w + t.work ≤ row w.row + row 8
theorem repeat_cap (t : OwnerRun w) :
    overhead w + t.work ≤ row 15 + row 8
```

For within use Nat.sub_eq_zero_of_le on accounted. For padded use
Visit.calls_le, then add second. For the two caps use Visit.work_le
and bounded followed by the three comparisons in §3. The fresh
transfer statement uses W in place of (visit a).work, retains the
good and loss premises and takes 847545 for m. The old trace alone
is insufficient as an interface to this proof. Equating physical
with v.calls while leaving out b would silently omit search calls.

### What needs a new statement

Keep Visit.work_le verbatim for v. Keep the sheet, links,
fresh_eq, reused_eq and [DigestStep.Plan.Budget](../../src/Uniform2752DigestStep.lean).
That budget mentions the attempt cost and two final row products,
so its interface does not depend on which work trace establishes
those products. At this checkpoint there is no separate
Uniform2752StrictBudget module in the source tree.

Use new variants of StrictCalls.success_le, stage_le, fresh_charge
and Visit.repeat_le for the extended trace. Their original statements
remain true for the original domain. Equivalently use an intermediate
stage parameterized just by the actual block count B, failure flag f
and success continuation s, with the following statement in the
notation of StrictCalls.

```lean
variable [Fintype Ω] (B W : Ω → ℕ) (f : Ω → Bool)
    (w₀ : Width) (s u : ℝ)

theorem owner_stage
    (hp : ∀ a, B a ≤ overhead w₀ + W a)
    (hc : ∀ a, overhead w₀ + W a ≤ row w₀.row + row 8)
    (hm : (𝔼 a, R ^ W a) ≤ (S.Sr 0 : ℝ) * R ^ fee w₀)
    (hf : (𝔼 a, if f a then (1 : ℝ) else 0) ≤ (S.rate 0 : ℝ))
    (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (𝔼 a, if f a then R ^ (B a + Alt131.sibC 0) * u else R ^ B a * s) ≤
      (S.z w₀.row : ℝ) * ((S.Sr 0 : ℝ) * s + (S.f 0 : ℝ) * u)
```

For each a dominate the success summand by R^overhead times
R^(W a) times s without the success indicator. Keep the failure
indicator and use hp and hc to dominate its exponent by
row(w₀.row)+row(8)+row(12). Average, apply hm and hf, use links
on overhead+fee and the row power bounds. This proves owner_stage.
For the repeat use B≤row(15)+row(8) directly. These inequalities
plug into fresh_eq and reused_eq just as before.

At the gate, supply variants of OwnerPrice, transfer_s,
SRequest.moment and SRequest.charge with the work and exponent
of §4, using a variant of OwnerTables.finish_s. In particular
[billed](../../src/Uniform2754CallsOffers.lean) uses capVisit on
flawed tapes and fails declares all such tapes failed. An actual
batch success on a flawed tape must still be paid as a success.
Use the full bad-tape moment in §4 for that case, and bound the
actual failure indicator by the modeled indicator on the coupling.
Equality of outcomes on flawed tapes is unnecessary. The conditional
moment and failure arguments require good-tape agreement, uniform
marginals and the stated loss estimate for the physical sample.
These remain separate from the deterministic reserve calculation.

## 6. Reproduction

```sh
python3 -I -B docs/reduction/scripts/fs_owner_reserve.py
```

The [checker](scripts/fs_owner_reserve.py) reads both signer image
literals, checks their digests, enumerates the system instruction
sites in the owner suffix and checks the callback site. It reads
the 616 index pairs from the data image and tests all 1,104 menu
prefixes across the widths. It checks the three strict row margins,
the local pair-order example and the exponent comparison. These
are arithmetic and layout checks. The control and cache invariants
and the good-tape argument are on paper.

## 7. Open input

For every fresh history and selected width, couple the physical
owner run to a uniform expanded tape so that outside the flawed
event of probability at most Shortage.bill w.owners, its work W
is at most needed on the projected tape and its failure indicator
is bounded by the strict request's modeled failure indicator.
