# Joint service replay for the 2,752-byte log image

## Approach

Fix S = SignerLog.sub and pg = machinePrograms S throughout.
Use the actual destination hash, secret key and current message
in pg. The application needs the capped S and the corresponding
successful trace of that same S. The proof below is parametric
in the scan evidence. Wire size agreement alone gives no equality
between the executions of two sign programs.

Use one exterior, both secret coordinates and one prefix. Keep
the issued history and releases, the decoded service table and
its selector, the winning visit's final input memory and the
actual returned buffer together. Handle the probability estimates
after the pointwise replay. See ReaderR9Proof2752 §§2,4,5 with
ReaderR9Recheck2752 and ReaderPopulation2752. The earlier general
opening and residual lemmas are in branch gemini-w14-r9, files
ReaderLastWriter2752.lean and ReaderResidual2752.lean.

## Estimate

No new event or numerical slack is needed. At a live capped scan
with j prior failed payments use j < 15 and idx < 2^25 − j·2^21
to obtain idx < 2^25. Only idx < d.T is needed for replay.
The five path counts add to 36, or 864 bytes in triple storage.
There are 180 fields. The residual constants are unchanged with
the full population averages. Losing the average over the service
tape or the deleted tuple could invalidate the comparison even
when there is considerable numerical slack.

## Math for the proof

### 1. The service and the real step

For a panel P fixed before the starts, table and tape, let
o = opening d r H, p = (P.schemaAt H o).service (Panel.suffix e).
At placement require the very same p = gridServiceP Δω dω ω.
Let u be the enlarged responding service from P.channels e, H
and o. Keep q = Q−2 and N = q−4. For x the labels, let
w = (p.machine t).run x i. The joint replay statement is

    (u.machine (reads padding (encodedTree t) 4)).run x (4+i)
      = (session o P.back w.1, w.2).

Here t is the padded suffix tree. Panel.specializes and
Specializes.synchronize give the assertion by induction. At a read
the history carries the earlier replies including padding. On a
miss suffix cell i is cell 4+i in e. At a sign, merge the current
grant before taking the visible labels. The augmented answer is
encode (o m, p.sign es m vis). Decoding recovers both components.
The continuation receives only the second. The history maps
earlier issues using their own messages, preserving multiplicity,
and appends the four initial reads. The same panel works when
there are no grant coordinates.

Fix the sign state z = ((Raw.sign m k, es), rel), and put

    vis = PublicRun.visible x (fun j => rel j || p.grant es m j).

At this z, ¬ Diff pg sk h p t x z is equivalent to

    p.sign es m vis = evalWithAnswerFn h (pg .sign (sk,m)).

In the forward direction project the head issue from the equal
next histories. Conversely the continuation, prepended event
and release maps agree by substituting this equation. No
injectivity of k or synchronization at a later step is assumed.

### 2. Absolute scan and repeated signs

Write line i = d.line (r m) i. Use a classifier at each index
which is either a bare miss or a decoded place. Keep a predicate
retained on places, an address function for each failure stage
and a predicate failed on stage-address pairs. The selector law
on this message gives H(line i,m) = none for a bare miss or an
excluded place, and some (answer i) for a retained place, for
i ≤ idx. These answers are from the framed cells of the actual
destination, using their background equality and the decoder.
Do not condition the answer equality on already knowing the
first opening.

At every earlier index require a bare miss, a paid first failure
at its stage address, or a skip referencing an earlier paid
failure at the same stage address. A failed address excludes
every place sharing it. For physical extraction, match all
preceding successful cylinders and incoming carries before
using that implication. Include all five quarter nonces and the
fixed remainder on an inactive owner. A local callback refusal
can be a miss. A status four reaching caller_four rejects, so
a later winning index cannot follow it. Keep the advanced absolute
index and the reduced limit after each retry. Both bitmap and
log skips must cite a failure, not just an earlier bare pass.

At idx require a classified retained place. These clauses imply
H(line i,m) = none for i < idx and H(line idx,m) = some y,
where y = answer idx. Hence line i ≠ line idx for i < idx by
substitution. The precise conclusion is

    opening d r H m = some (line idx,y).

Induct on remaining fuel in ewalk starting at any j ≤ idx with
idx < j+fuel and the winning cell uncached. At j < idx an
existing entry is skipped. Otherwise caching none there preserves
the winning cell by distinctness. At idx the cache is empty there
and the answer is present. Instantiate at zero with empty cache.
For a repeated sign, opening is a function of r,H,m, so the same
equality applies independently of the prior issued history.

### 3. Final field writers and pack

Fix a common profile k and typed service signature sig : Wire.Sig2752 k.
At the pack entry memory M an input is the whole 192-bit triple
with limbs at 0x70000+24i, plus 8 and plus 16. Write val M i for
its natural value. For a log of complete triple observations in
newest-first order use the first matching field index. Each such
observation includes the unchanged limbs after a partial write.
Given a final observation at i, prove that lookup returns it by
splitting the log into a more recent prefix containing no i, the
observation, then arbitrary older entries. Equivalently use a
write at an intermediate memory and equality of the three limbs
from that memory to M. No induction requires a clean initial
buffer. At a live field there must actually be such a writer.

Prove val M i = (Wire.fields sig).getD i 0 on these ranges.

* At 0 use the winning salt, at 1 and 4 through 47 the deep
  closure on the current ticket, and at 2 and 3 the normalized
  owner and the two physical capture cuts.
* At 48 through 133 use the released chain cuts, with 21, 22,
  21 and 22 entries. The final tip has its own range.
* At 134 through 143 use the four leaf nonces, the ring nonce,
  the top quotient and the four leaf quotients. Use the operands
  and carries of this visit.
* At 144 through 179 compare the ordered ordinary path writes.
  With short bits a,b, the stage lengths are 7−b, 8, 9−a, 8,
  4+a+b. Predecrement cursor 180 once per ordinary write, leaving
  it fixed at special writes. The successive boundaries are
  173+b, 165+b, 156+a+b, 148+a+b, 144. The physical pointer
  moves from 0x710e0 to 0x70d80. At write j < 36 the slot is
  179−j. The inverse j = 179−i supplies every slot exactly once.

Use inputs_length, fields_length and inputs_get for equality
of the lists. From PackValue.Encoded entry exit and
entry.getMem 0x1900 = k.val as a word, Encoded.wire gives

    readBuffer exit 80 2752 = Wire.pack sig.

Encoded is a relation on the two actual states. Do not use a
success theorem about a different image to supply it. The machine
trace must give the actual result some (readBuffer exit 80 2752).
The panel payload at the replayed ticket must be some (Wire.pack
sig) using the recorded history and vis above. Substitution into
the real-step equivalence proves the required negation of Diff.

The lastWriter adapter takes Keep, no genuine hit, no indexed
event, i < N, agreement at i, IsSign and Active at i in precisely
the order of ReaderGridP2752. It extracts z from IsSign and uses
the above witnesses there. This does not assume all earlier signs
were active. The trace producer still owes the classifier and
failure-address laws, the actual writer observations, the current
payload construction and the sign result. A separate proof is
needed for issuance, the inactive launch and the call floor.

### 4. Residual handling on copies

Let B = H², W = |Ω|B, H = 2^128, C = 119808, f = floorQ.
The sum notation below ranges over (ω,a,s) in Ω × Fin H × Fin H
unless the exterior is fixed. Use these three hypotheses.

    Σ ind I ≤ W / 2^1500 + C f Σ Kc
    ∀ ω, C Σ_{a,s} Kc ≤ Σ_{a,s} star + C Σ_{a,s} M
                         + 3115008·2^40 B ind (¬ Us ω)
    Σ ind L ≤ W · 6 N f²

Only the middle inequality is per exterior. An inactive projected
marker is counted on the same underlying copy as the releases or
charged to the middle event. An unusable copy can pay the full
padding allowance. Summing and using |¬Us| = ε|Ω| gives the
third term 3115008·2^40 ε W. Apply residual_sum on the product
type and expand the sums. The result is

    Σ ind (residualR I L) ≤ f Σ star + C f Σ M
                            + W launchDelta ε + W · 6 N f².

For I keep the deleted tuple as a varying coordinate of the
population equivalence. For L retain the tape as a varying
coordinate. Neither average yields a bound on each ω. Use the
summed result at the residual line of installedPath2752 and
repeat its placed specialization using coupled_gridP. Keep the
other summands, the budget and the fee comparisons identical.
In particular no change to the distribution of a,s is permitted.

## Lean cost plan

Prove the opening by one induction on the fuel and perform the
writer coverage by intervals with symbolic indices. Use the
existing wire theorem without expanding the codec or the image.
Keep the sign step and the panel induction separate from the
large grid imports. In the population proof rewrite the product
sum once, sum the marker estimate once and keep powers symbolic.
The path and placed consumers require no enumeration of keys,
tapes, histories, places or fields.

### Capped scan extraction

Use the successful evaluation of loopCapAux with jobPhys, destination
hash h and salt base b. For absolute index i write y i for
h (msg (b+i) m). Define paid i l by a bare pick p at y i and a
visit at (b+i,y i,p) returning a failure of stage l. On a skipped
index this potential visit is never needed. Use the four address
classes addrEq from PhysSelect, encoded as the set of places
sharing the address. The four equivalence proofs reduce to
equality of the place or its last three, two or one components.

Carry a prefix invariant at (i,j,fs) with j = length fs. Every
record (p,l) in fs comes from an index u < i at which a selected
visit returned failure l at p. Each v < i has the missed proof
of §2. This holds at (0,0,[]). Induct on remaining fuel with
these parameters generalized. Zero fuel and a failed moving
limit return none. In a skip with a bare pick, the filter supplies
a record at the same address. Its earlier index is supplied by
the prefix. In a retry prepend the newly established record,
advance both counters and let the recursive guard test the new
limit. In a success retain the exact index, record list, guard,
selected place, visit output and prefix. Thus a retained success
plus the installed cell law and the exclusion of paid failures
gives Winner at this index. Selection is deterministic at the
actual message answers. This induction uses no probability law.
Use one symbolic fuel induction and one prefix extension lemma
per branch, with no unfolding of the hash or the image.

### Exclusions from staged visits

For a retained place p require a witness salt and answer for
which the staged path at p succeeds on the destination. For a
failed record q use the actual salt and answer supplied by the
prefix. The three upper flags of p are true. At a shared third
address the third flag of q agrees by ReplayFacts.ok3. At a
shared second address first apply carry3 at the second address,
then ok2 to the common operand. At a shared first address project
to the second, transport carry3 and then carry2, then apply ok1.
Each contradicts failure at its respective stage, by expanding
Stages.outcome at the failed record. No need to compare lower
values at a higher address.

At an owner match the places coincide. Require the owner success
bit to be independent of the salt and answer at fixed place on
this destination, evaluated after computing the actual incoming
carry on each side. This is a distinct input from ReplayFacts.
It must include the fixed remainder and all quarter requests.
Only presence of the final value is compared. A failed owner has
no final value and a retained owner has one, a contradiction.
Use four small stage cases, one common carry calculation and a
single application to each record via Prefix.source.

The owner premise can be localized further. In the owner case
only, the retained place is exactly the failed place. Require a
successful visit for a retained place on an earlier actual pick
of that place. Use this with the index from Prefix.source.
For the three upper cases any retained successful witness still
suffices. Thus no universal owner law on arbitrary invalid
answers is needed. For installation it suffices to decode the
destination background at each framed cell of the scan and
test the retained bare pick there. Compose this local identity
with the raw-answer equality before invoking the opening theorem.

### Placed background

At a message query the zeroth word is 3, by query_word.
Consequently the low byte is 3. Given nonmembership of the
recorded and upper cell sets, gate_none_low and shape_disj
exclude gate and deep cells. Thus the query is outside N0
and a fortiori outside Nfree. A scheduled read there contradicts
Adaptive.inN. By dest_same the destination equals the placed
table there and by low_bg it equals the gate background.
Identify this with the deep background by hb and with the
sheet selector using frame_msg. At a grid point rewrite the
given deep and key equalities once. No induction on the
adaptive schedule or expansion of its free-cell set is needed.

### One placed sign

Specialize to the empty-coordinate site plan. At a usable grid
point let the physical supplier give the successful capped visit,
stage replay facts, the local retained laws and the pack witnesses.
Keep one fixed mark, keep predicate and decoder on those cells.
The decoder maps a raw word to the answer for its retained pick.
For each option z actually used at a line l require that decoding
the selector word for (l,z), with the same bare and retained
filters, gives z. This is only a support condition, since an
arbitrary option need not have a preimage. The common salt line
and siteWord identify the raw word. Thus the installed condition
of Success.winner follows. Use the decoded answer at the winning
word for the site payload, with the annotation of the actual
history. The trace supplies the pack entry fields and return.
The resulting Evidence at the exact grid destination feeds
LogStep.placed through siteService. Keep the adapters as small
separate declarations so the kernel never compares two expanded
machine programs.

### Named physical input

The retained supplier target is
`Alias29.U2752.SignerLog.Reader.CapReplay.Retained` in
`SignLogReaderRetained2752.lean`. Fix the stages S, visit, mark,
message m, base, destination h, winning index i, winning place p
and retained predicate keep of the same successful scan. Write
y(u) = h(msg(base+u,m)). Supply all three statements.

    keep p = true
    ∀ q, keep q = true →
      ∃ sa a out, (S sa a).outcome h q = Sum.inr out
    ∀ u < i, ∀ q, pick mark (y(u)) = some q → keep q = true →
      ∃ out, evalWithAnswerFn h (visit (base+u) (y(u)) q) = Sum.inr out

The first is the active-place fact. The second concerns the same
retained predicate for all places and needs only one witness per
place. The third is on actual earlier bare picks, including those
filtered out at selection. It cannot be inferred by changing the
salt in the second. The full owner comparison or a direct replay
with the requested quarters and fixed remainder is needed.
This input is separate from ReplayFacts, the winning evaluation,
the selector support law and the physical pack data. The consumer
derives the log exclusion using Prefix.offAt. There is no
last-writer equality or first-opening assumption in Retained.
