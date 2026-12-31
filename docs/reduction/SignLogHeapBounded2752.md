# A bounded deterministic lower search

Design against opus-c1-traversal `6f0681be41`, addressing
[VacuityAudit18](VacuityAudit18_2752.md) findings 1–6. These are
proposed declarations and proof instructions. All costs below are
instruction counts. FixedSegment cycle accounting is a separate
projection.

## 1. Keep the machine theorem and change the budget interface

Use the existing `detPhases (books_true l) (fun _ _ x => x)` with
Offer = RootHit l I. This only supplies the machine transition,
shape and decreasing rank. Never instantiate the old Books with
a bounded invariant. It admits useful heap facts, but from any
inhabited fibre its seekInv forces unbounded steps.

Work in LogHeap.Logical.Traverse, with the opens of SearchDet.
Use the following definitions. In the code below `RealS` still has
its old type. `I` and `h` are fixed throughout a search.

```lean
def Live (l : Layer) (I : Inputs) (c : Config) (s : MachineState) :=
  RealS l I (RootHit l I) (fun _ _ => True) c s

structure Booked (l : Layer) (I : Inputs) (h : Hash)
    (c₀ : Config) (J : Config → Prop) : Prop where
  initial : J c₀
  advance : ∀ c s, Live l I c s → J c → c.phase ≠ .stopped →
    J (succ l I h c)

inductive Seen (l : Layer) (I : Inputs) (h : Hash) (c₀ : Config) :
    Config → Prop where
  | start : Seen l I h c₀ c₀
  | next {c : Config} {s : MachineState} (pre : Seen l I h c₀ c)
      (live : Live l I c s) (go : c.phase ≠ .stopped) :
      Seen l I h c₀ (succ l I h c)
```

The instance `Booked l I h c₀ (Seen l I h c₀)` is
`⟨.start, fun _ _ live pre go => .next pre live go⟩`.
Use induction on this derivation for the counting facts below.
There are no free choices of li, ri, cut, twin, cursor, label or
booking. The guard is on the source. In particular the fixed point
at stopped cannot add another 2616. No bound is a field of Booked.
The final theorem takes **no Booked or payment hypothesis**.

Start each individual search at `c₀ = ⟨H,.seek,L₀⟩` with a zero
ledger, active = 1, AtSeek, Shape l H none and Links (§4). Restart
with the actual retained heap. A zero ledger never resets the
potentials. First use search_det with books_true to get the first
stopping index n. Reconstruct the witnesses at that n by induction
through its live iterates. In that induction retain the physical
frame from §5 and the refined price from §2 at the same witnesses.
Do not infer either from the existential returned by search_det.
One induction hypothesis per prefix i ≤ n suffices. Use minimality
at i < n, the actual det_* branch and Prefix.trans, TracePrefix.trans.
Unfold trail with the snoc identity by induction generalizing c₀.
At n use stopped_out and discard the True projection.

## 2. Count events, then price them

Here is the full auxiliary state for that induction. For a prefix
of length i count sources with indices j < i using Finset.range
and indicator sums. The source is `(succ l I h)^[j] c₀`. Count
only the specified phases.

| name | source and branch |
|---|---|
| d | seek, descend |
| v | seek, tip |
| z | seek, row, active ≠ 1 |
| e | seek, row, active = 1 |
| f | seek, full |
| b | tip or matched with successor phase resume |
| x | matched with successor phase stopped |
| r | resume |
| w | row |

Every tip succeeds as a body. Every matched source either commits
or takes the terminal helper miss. Thus i = d+v+z+e+f+b+x+r+w,
heads = d+v+z+e+f, scans = r+w, bodies = b, suffix = 0.
These are equalities for the unchanged ledger with rowBook 0
still counting one scan. Use sum_range_succ and the equations of
succ. A stopped source never occurs.

Prove the following strengthened facts along the prefix.

* Let δ(A) = Nat.log2 A. Then d = r + δ(active), by starting at
  1, descending to 2A or 2A+1, and popping to A/2 on exactly the
  resume sources. The two log identities follow by doubling the
  enclosing powers of two. All active indices are positive and
  below count l ≤ 1984, including at stops by the final case
  split. Thus δ ≤ 10, and we may use 12. Also
  b = r + [phase is resume], v ≤ b + [phase is tip],
  z+e = w + [phase is row].
* z ≤ d and e ≤ 1. To implement this without stack bookkeeping,
  use a Boolean opportunity at the **current** frame. At start
  give the root one opportunity. On descent give the child one.
  The parent had CUR zero because it descended. After a pop the
  parent's scan goes directly to matched, stopped or advanced
  seek with CUR zero. Advance always clears CUR. No other edge
  enters seek. Formally count nonroot seeks with nonzero CUR
  already dispatched to row plus [current phase is seek, active
  ≠ 1 and CUR ≠ 0] ≤ d. Use the root version with RHS 1.
  The only increment of the indicator can be a descent in the
  nonroot case. A full slot with saved CUR spends no row.
* At stop, r=b, v≤b, w=z+e, f+x≤1. Only full or a failed Fresh
  can give a nonroot stop. A root stop has d=b and f=x=0.
  Each commit drops freeSlots by exactly one by the insertion
  equalities in Rank, also for tip via tipFrame length. All
  other steps leave lengths unchanged. A failed Fresh still
  has a free slot by MatchAt.room. Consequently b+x ≤ F at
  stop, where F = freeSlots l H at entry. The trace has length
  at most 2b+x ≤ 2F by queries and extraH, even on failure.

Substitution gives a closed logical cap

    n ≤ 3d + 3b + 3 ≤ 6F + 3·12 + 4.

For the physical bound keep a separate upper price per edge.
Take the ordinary ledger increment except in two places. On a
root seek dispatching to row use 10 by seek_rule and seekSteps.
On a root .row source use 27 by RootAt.run (or its deterministic
version). A root .resume still pays 40 including the six return
steps. Reopen det_seek_step and det_root_row_step to retain those
inequalities. For the other branches reuse the ledger inequality
via Ledger.steps_add. In particular the tip uses drawSteps ≤ 60
and 7n_old+30 in addition, within 160+7n_old. Root resume fits
6+27. These are upper bounds. The first root restart cannot be
charged as 18+40 against 40.

At stop the fixed price excluding loops is at most

    18(d+v+z+f) + 40(r+z) + 160b + 37e
      ≤ 76d + 218b + 18f + 37e
      ≤ 294b + 76δ + 18f + 37.

The optional RootHit.jump adds at most one. On a hit the result
is ≤ 320b+40. On a miss add at most 12·320 for the unfinished
path and full attempt, then **2616 x** for the failed helper.
This last charge is in L.loops already. Never add it twice.
If retaining only the unrefined ledger, bound its fixedCost by
76d+218b+18f+58e. This works for a loose single-search bound,
but using 58 per restart would spoil the stage accounting.

## 3. Potentials and the exact export

Write m_j = capacity l (2j) = capacity l (2j+1) by
Schedule.twin_cap. Put s_j = (H.frame j).step. For j in
[2,count l / 2), let c_j be zero when CUR is zero and otherwise
the index recovered by subtracting (lists l (H.pa j)).toNat
from CUR.toNat and dividing by 32. Use the partner of **j**,
even when another frame is active. Define

    width(s) = s/2 + s%2
    past(s) = (s/2) * ((s+1)/2)
    Q(H) = 4 Σⱼ (m_j² − (past(s_j)+c_j))
    T(H) = allowT l H (Finset.Ico 4 (count l))
    D(H) = allowD l H
    Φ(H) = 320 * freeSlots l H + Q(H) + T(H) + D(H).

These are already in step units. In particular do not multiply
allowT by seven again. Prove the following equation at every
prefix, including the stopping one, starting at L₀.

    L.loops + Q(H_now) + T(H_now) + D(H_now)
      = Q(H) + T(H) + D(H) + 2616 x.

* For Q, parity gives past(s+1)=past(s)+width(s) and
  past(2m)=m². Shape.drawn and partner with Realizes.room give
  s≤2m. At a made row, drawn length is s/2+1 so s<2m.
  Shape.cursor, rec_toNat, lists_fit and curIdx_eq give the
  recovered c≤width(s), including one-past. For a resume take
  the parent by popping and c=0 by Shape.path. Apply row_facts
  before dropping the resume flag. Thus all subtractions on
  the changing summand are exact. On exhaustion the increase
  of past+c is width(s)−c. On hit it is i+1 by the cursor in
  rowNext. These pay rowBook. A root scan pays zero loop steps.
  Other operations preserve all the relevant STEP/CUR fields.
  In particular an insertion mutates records, not this cursor.
* For T use allowT_matched at active ≥4 and the identical
  single-summand proof for tipped, using tipFrame length and
  tri_succ. A tip is below frame 3 on all three layers. A twin
  flag update preserves the old list length. No T is spent at
  frames 2 and 3.
* For D use allowD_appended, unfolding bucketLen. Fresh supplies
  the length <256, MatchAt.room the free slot, and the root
  modulus gives label <128. The drop 5+10·bucket length is
  exactly the loop booking. Use root_match_paid if working
  directly with the physical k. Its 54 fixed steps fit in 160.
  Only a failed Fresh adds 2616 with unchanged heap. A Full
  dispatch is a different case and books only head.

Here is the proposed public proposition. Use the opens of
StartSeek and RootOffer, qualifying the two different counts. Put the
proposition in Traverse after importing the §4 definitions.
Let `potential` implement Φ above, `Links` be §4 and
`creditWord` be UpperOffer.count. The terminal surcharge is
zero on a root stop. This is a statement template, not a new
assumption.

```lean
def boundedSearchGoal : Prop :=
  ∀ (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (s : MachineState),
    H.active = 1 → AtSeek l I H s → Shape l H none → Links l H →
    let c : Config := ⟨H,.seek,L₀⟩
    ∃ n t k,
      let u := (succ l I h)^[n] c
      let qs := trail l I h c n
      u.phase = .stopped ∧
      (∀ i < n, ((succ l I h)^[i] c).phase ≠ .stopped) ∧
      n ≤ 6 * freeSlots l H + 40 ∧
      Outcome l I u.H t ∧ Links l u.H ∧
      creditWord t = creditWord s ∧ t.getMem 0xb2000 = s.getMem 0xb2000 ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs ∧
      qs.length + 2 * freeSlots l u.H ≤ 2 * freeSlots l H +
        (if u.H.active = 1 then 0 else 2) ∧
      qs.length ≤ 2 * freeSlots l H ∧
      k + 1 + potential l u.H ≤ potential l H + 40 +
        (if u.H.active = 1 then 0 else 12*320 + 2616)
```

The spare one covers the jump at a hit. At the same witnesses
retain u.L.steps + potential l u.H ≤ potential l H + 58 +
(if u.H.active = 1 then 0 else 12·320 + 2616), using the
unrefined ledger bound of §2. The preceding proof
gives the stronger trace inequality with +1 on the failure arm.
If keeping the old start_pair, add a sibling start_pair_bounded
obtained by applying startSeek twice and this theorem twice.
The first indices agree by minimality, hence the end configuration
and trail agree. Preserve both costs, both Ready witnesses and
both count projections. Use Outcome.sync for the alternatives.

For a numerical export let C=Schedule.total l, c=capacity l 2,
P′=Schedule.squares l−c². At H₀ the tags are empty so D=2560c.
By cap_sum and nonroot_squares, F=C and Q=4P′. Group the twin
sum over j=2i,2i+1 for i in [2,count l/2). Since
2 tri(m)=m(m−1)≤m², allowT_le gives T≤7P′. The same bounds
except D hold at an arbitrary restart, where allowD_le instead
gives D≤2560c+256·81920. For restart accounting keep Φ actual.

    N(l) = 320 C + 11 P′ + 2560 c + 40 + 12·320 + 2616
    setup = 10 + 403 + 74·LowerFrames.length l

| layer | n max | k max from H₀ (N) | setup + N |
|---|---:|---:|---:|
| HT0 | 589384 | 316859904 | 316936019 |
| HT1 | 609160 | 306171178 | 306318333 |
| HT2 | 606424 | 317023668 | 317099783 |

Thus even the first end has a closed bound independent of the
existential ledger. For a whole stage use the stronger telescoping
form. A returning callback preserves the heap and consumes one
credit. A positive initial M and Done.debit with the last case
give at most M searches. Charge 40 each, including the final one,
and once only use terminal_miss_fits for 12·320+2616+1000.
Setup plus 320C+11P′+2560c+40M+300000 gives respectively
361229523, 350213477, 370521247. These fit Offers.work in the
same order. This last calculation prices search and setup only.
The callback body has its separate fee. The count-zero interface
in §4 does not authorize an extra search at zero.

## 4. Supply Trail, even at count zero

In Logical define a slot as an allocated occurrence. Qualify
LowerFrames.count throughout. No record extensionality or
uniqueness by value is needed.

```lean
def Slot (l : Layer) (H : Heap) (j : ℕ) (a : Word) : Prop :=
  2 ≤ j ∧ j < LowerFrames.count l ∧
  ∃ k < (H.frame j).recs.length, a = recAddr l j k

def Links (l : Layer) (H : Heap) : Prop :=
  ∀ j, 2 ≤ j → j < LowerFrames.count l / 2 →
    ∀ r ∈ (H.frame j).recs,
      Slot l H (2*j) (r.left.zeroExtend 64) ∧
      Slot l H (2*j+1) (r.right.zeroExtend 64)

def linksStepGoal : Prop :=
  ∀ l I h c s, Traverse.Live l I c s → c.phase ≠ .stopped →
    Links l c.H → Links l (Traverse.succ l I h c).H

def slotChildrenGoal : Prop :=
  ∀ l I H t j a, Realizes l I H t → Links l H → Slot l H j a →
    j < LowerFrames.count l / 2 →
    Slot l H (2*j) (Signer.Scan.Lower.children t a).1 ∧
    Slot l H (2*j+1) (Signer.Scan.Lower.children t a).2

def trailGoal : Prop :=
  ∀ (p : Place) l I H t, RootHit l I H t → Links l H →
    ∃ pairs, Signer.Scan.Attached.Route.LowerCall.Trail p l pairs t
```

* H₀ has empty records. For linksStep prove monotonicity of
  Slot under pointwise length growth. Descend, pop, advance and
  cursor updates preserve lists. In matchedFrame, appendedFrame
  and tipFrame split list membership into the old prefix and
  singleton. List.set at the selected earlier index changes
  only link (Rec.flagged or Rec.linked). Old references still
  point into live prefixes. The new internal pairRec has the
  two addresses by MatchAt.hli and hri. Use Realizes.room,
  entry_rec and Entry's upper bound to undo truncate 32.
  A fresh tip slot has j ≥ count l / 2 so no child obligation.
  The callback restores the same heap by the separate callback
  frame proof. Do not infer that restoration from Exit alone.
* For slotChildren destruct Slot, use Realizes.recs at its k
  and Links on List.get_mem. Reduce the two getWord32 reads
  at a+16 and a+20 by alignment from entry_rec. Both extract
  from getMem (a+16), at offsets 0 and 1 respectively. Use
  RecAt.left and right. Entry gives Lower.Cell and lists_low
  directly by weakening. No property of the current nonce
  or of any unallocated record is used.
* First show Slot 2 x17 and Slot 3 x18 at RootHit. Repeat the
  tagged_mem and Shape.drawn proof of RootHit.pair, retaining
  the strict list indices **before** weakening to capacity.
  Split STEP % 2. For odd parity pa=2, dr=3 and x17 is the
  partner. For even parity dr=2, pa=3 and x17 is the draw.
* Set d=depth p l, R=Lower.route (lower l) (row p l).
  Define B(0)=(x17,x18) in t and
  B(i+1)=Lower.children t (if Lower.bit (lower l) (row p l)
  (d−i)=0 then B(i).1 else B(i).2).
  Set pairs(j)=B(d−j). For 0≤i≤d the parent index of B(i)
  is a(i)=2^i + R / 2^(d+1−i). Induct that the operands are
  Slots at 2a(i),2a(i)+1. For i<d the selected frame is
  a(i+1)=2a(i)+(R / 2^(d−i))%2, exactly the tested bit.
  Use the toNat of the bit mask with R<1024 and d≤9.
  The parent bound a(i)<count l/2 follows by monotonicity
  from a(d). HT0 and HT2 have a(d)≤511. Long HT1 has
  a(d)=512+row/2≤991. Short HT1 has R=row−480 and
  a(d)=256+R/2≤511. The short case does not descend into
  a leaf as if it were a join. The induction uses
  slotChildren only at the selected internal slot. Reverse
  the indices to get Lower.Trail.next. Use both Entry bounds
  for child and other, and the lower bound for lists.
  The two register equalities are reflexive at B(0).

Thus trailGoal needs neither a no-veto assumption nor a positive
count. In Outcome.stop's trail argument eliminate the miss arm
by the two distinct PCs (cases l), and use trailGoal on the hit.
trail_congr transports the proof across the quiet jump. When
count is zero the callback will never need to dereference it.

## 5. Supply cnt and the continuation

Use `creditWord s := Signer.Scan.Stores.UpperOffer.count s`.
Strengthen **the physical witness of each det step**, before
packing Det, by

    ∀ a ∈ ([0xb2000, 0xb2008, 0xb2010] : List Word),
      t.getMem a = s.getMem a.

Carry the middle
word as well for restoration of word one. This is equality along
one execution. Do not require full-word equality between the two
starts.

1. For seek use the Kept memory equation in seek_rule. For row,
   resume and root row retain the equations for the STEP/CUR
   stores, plus the Kept part of the six-step pop. Descriptor
   words stay below 0x92000+64·1984=0xb1000. For tip and pair
   retain the scratch frame through hashInput/writeHash and the
   terminal stores. Packet and reply writes are below 0x2060.
   Flags, records and old tail links are at least 0xc0000 by
   entry_rec and the corresponding free-slot bound. For the
   indexed head cell, strengthen heads_range to 0xc0000 ≤
   (heads l j).toNat for j=2 or 3 by unfolding limit and lists
   in the six constant cases. The weaker 0xb1000 bound alone
   is insufficient. Use alignment also on 32-bit stores, whose
   containing doubleword is the written cell. Include the
   failed append helper in the same frame check. Compose the
   three equalities transitively. Plain by itself does not
   assert memory equality.
2. Retain Ready.count from startSeek. Unfold getWord32 at
   0xb2010 and prove extractWord32 (LowerFrames.low old v) 0
   = v.truncate 32 by the low-word store equation. Thus both
   credits are (PathWindow.portOffers l).truncate 32, even if
   their high halves differ. The frame and Outcome.stop.mem
   give cnt at each offer. RootHit.veto_iff with the unchanged
   registers gives the common Veto bit. Keep the return address
   s.getMem 0xb2000 = resultPC l as a separate caller premise, propagated from setup. Ready.mem at this
   address needs Outside, which follows from the same descriptor
   bound. The credit argument does not establish the link.
3. At zero use Offers.exhausted on both. At positive count
   retain the common status from the separate offer comparison
   (same offer packet fields, same answer and status computation).
   exit_sync takes that common x, the two Done.exit projections,
   cnt and the veto equivalence. It does not prove equality of
   status from pair equality. On resume the next cnt is
   Done.debit on each side followed by congruence of subtraction.
   Positive count and count−1 ≠ 0 give a strictly smaller natural
   count without wraparound. Retain Done.snapshot, the callback
   frame and restored word one to re-establish AtSeek at the
   common root heap. On last, veto, select or status four use
   the corresponding return continuation, without a restart.

## 6. Compare at the right boundary

**At search ends use logical determinism.** Neither LogHeads.missPC
nor matchedPC satisfies Endpoint for TargetStages.stop. Under one
hash the common first index and Outcome.sync already prove
agreement of the alternatives and oriented pair addresses, even
for different physical starts. For two hashes agreeing on the
intersection of the two search traces first prove

    common : ∀ q ∈ queries l I h₁ c, q ∈ queries l I h₂ c → h₁ q = h₂ q
    ⊢ queries l I h₁ c = queries l I h₂ c ∧
      succ l I h₁ c = succ l I h₂ c.

Case split on phase. For matched use the singleton. For tip use
the common first packet of tipCallsH. Rewrite by its answer
equality to expose the same extraH, then apply common to the
second packet if present. Unfold tipAnswerH and Tip.reply.
Induct up to the smaller first-stop index, using trail membership
of each step on its own side. Unequal indices contradict first
stopping. The concatenated traces and terminal configs are equal.
This also proves the assertion by comparison of each run with
its logical run under glue. It never asserts equality of arbitrary
physical end states at a shared PC.

**At true endpoints use Issue.end_unique.** Continue a heap miss
from (parent l).pc 55 via Offers.miss (3 quiet steps) to
resultPC l with x10=0, then Row.stopped_zero (4, retain the empty
trace) to the failure cut. A root hit needs jump, offer and any
further searches, then the actual return dispatch. Continue
success by after_dispatch to successPC, zero as above, and the
refusal path to its actual stop. Compose Prefix and TracePrefix
with matching lengths throughout. Apply replay_glue to these
**complete** paths under agreement on their complete common
queries. At identical starting state and cut use end_unique on
the two replays. With different starts compare each replay to
the canonical complete run under glue from its own start, then
use the paired logical proof between the two canonical runs.
Never append an arbitrary suffix and assume hash agreement on
its calls from agreement on the search prefix alone.
