# CERT.3.2.6.C — one enlarged exchange for both offer horizons

## Approach

For carbon-1 at 4b39d013d use one permutation per stopped entry
cylinder, retaining every output up to the installed limits. Use a
projection for the good-success price and a different test on the same
product for completed failures. Never stop the permutation merely
because the priced horizon has been reached.

## Estimate and indices

Exact figures measured by expanding the Lean recurrences in
[the audit](ConcreteStageCouplingAudit2752.md) and the changed caps in
Uniform2752CapsRedesign. The decimal corrections to the four slack
figures in the audit stand. No kernel measurements.

| Stage | Old slots including offers | Added non-offer | Added offers | Installed total |
|---|---:|---:|---:|---:|
| Owner 16 | 779071 | 6986 | 427819 | 1213876 |
| Owner 32 | 785439 | 6986 | 427819 | 1220244 |
| Owner 64 | 804415 | 6986 | 427819 | 1239220 |
| HT0 | 993926 | 2818 | 201480 | 1198224 |
| HT1 | 1194537 | 0 | 0 | 1194537 |
| HT2 | 1433359 | 0 | 0 | 1433359 |

These count target words excluding independent embedding spares.
Use leaf-only first-hash scratch at double tips. TreeSite already
indexes final child words via the parent, including at leaf edges.
Owner adds 2(12250−9667)+4(2640−2319)+8(1250−1183).
HT0 adds 2(11800−10611)+4(2540−2430).
Index the extensions by site and rank beyond the old local cap.
Project by deleting those coordinates and the offer suffix.
A global time prefix of the array would be the wrong projection.

## Stopped transcript and freshness

Take the first post-setup entry with the scan reply actually read.
Retain the entry state, query history and carry. Partition by the
entire stopped transcript, including the scan and earlier histories.
Every completion agreeing on these replies takes the same transitions
through entry by deterministic replay. This proves disjoint cylinders
provided the entry event is decided there. No success bit, later
stop, or future failure may refine this partition.

Use the fresh address at the corresponding depth. In HT2, HT1, HT0
the tree words are d, c+512d, b+1024(c+512d) respectively.
Division recovers the suffix since c<512 and b<992. The layer and
kinds 1,9,2 separate the two tip calls and joins from WOTS kind zero.
For offers byte 4 with judge digit and upper quotient recovers the
same address. For owner, byte 231 recovers position by shifting eight,
with rows zero and one separate from setup rows at least two. Kind 5
recovers position in the low 48 bits of word one, kind 6 in word one.
Thus earlier different addresses, higher launches, scans and setup
cannot supply a search answer. This uses freshness of the **suffix**
for each lower stage. Freshness of a whole position alone would fail,
for instance with two distinct b and the same c,d at HT1. Keep a
revisited stage in the shared rather than fresh term.

Simulate from the fixed state with the recorded replies. For each new
search call swap its unread answer into the target of that output.
A cached read is local. Stop before an invalid swap. Replay from the
final target words recovers the entire swap list by causality, so
reversing it gives the inverse. In particular the enlarged tree words,
scratch and offer words are mutually independent after exchange.
The schedule cannot inspect a future shortage. Tests below use the
completed arrays only in the proof.

## Ordered traversal through the first defect

Use the layer-specific seek transitions and memory layout in
[AtRequest traversal](SignLogAtRequestTraversal2752.md) at 0e4062905.
The invariant relates the physical live records to the first ranks
of their respective arrays and keeps each pending supplier separate.

* At STEP=2j+e with zero cursor the lengths are (j+e,j). The selected
  child is e. A successful supply changes the lengths to (j+1,j+e).
  The supplier index is j and the peer length j+e. The child commits
  only on the END increment. The descent stack leaves waiting parents
  unchanged until this increment.
* Below root resume at the next untested peer. At root follow the
  increasing equal-tag chain. Its cursor is the address of the last
  link field at offset 28, including a terminal field containing zero.
  Such a cursor still needs the null test. The append loop writes at
  the terminal field, preserving order. Failure on inequality number
  256 implies an incoming 257th member. Equality implies a repeat.
  A deeper twin sets the veto bit and also implies a repeat.
* Save the advanced cursor before hashing or calling the judge.
  A continuing callback restores that cursor and debits one credit.
  No new child is requested before the peer suffix is exhausted.
  Advancing STEP then gives exactly the idle lengths at the next
  parity. Thus the emitted pairs are the matching discovery prefix,
  even if a callback interrupts a strip. Every pair occurs once.
  Full goes directly to Miss in the installed rows with x7 zero.
  The two equal child capacities imply exhaustion of their square
  before an out-of-range request at that join.
* A lower tip uses nonce (END−START)/32 shifted by 33. The kind-9
  second packet retains that nonce when clearing bits from 40 up.
  The independent scratch answer generates its payload. Store only
  the final answer at the parent slot. For HT1 use the actual leaf
  permutation, indices 992 through 1023 mapping to 960 through 991,
  then 1024 through 1983 mapping to zero through 959.
* Owner uses the live flag at offset 56. A cold half visits its two
  quarters first. Index a fill by the menu key even when physical
  visits interleave. Degrees seven through one occupy the bands,
  degree zero the edge slot. Quarter nonces separate starts. Distinct
  child values and the two all-match pair tables separate half and
  owner inputs. At lower unary degrees equal packets require a repeat
  at the preceding degree. For heap joins and offers equality of the
  packed limbs recovers both ordered operands. By uniqueness of
  discovered pairs it therefore requires a previous within-list
  repeat. These implications charge a **prior** defect before a
  duplicate swap. They never assume an independent reply to a repeat.

Induct on the above transitions, using the available slot value as
the induction step at each swap. At any join all strips through the
old square precede the added strips. Induction from the leaves then
shows that if all projected counts pass, the old output quota at each
node is attained using only old child ranks. For demand T the draw
count is bounded by reach(T) with the two rounded half lengths.
For the private all-match joins it is the least u with floor(u²/4) ≥ T.
Each distinct cold menu key costs eight hashes once. Hence through
the first screened success within the old horizon the recursive
charge is WShape with one extra first hash per double tip, or the
owner prefix_work bound by needed with its fixed setup and 97.
This comparison is on joint good outcomes. At quarter site 11 an
unused pair has collision probability at least 1/(131·2^120).
Use expanded_loss on the full uniform projection, never a conditional
2^(-129) price at that fixture.

## Failure cover on that same permutation

Write O for the old offers and N for stageLimit. Let L include old
shortage and enlarged within-list repeats, B root bucket overflow,
V refusal of the first fourteen raw hits before acceptance, M(k)
no screened hit in the first k offer coordinates, and G a changed
join shortage on enlarged tree coordinates. Define V on the full
potential stream, requiring fourteen hits. Condition on the raw hit
positions to bound it by stageVetoQ. The bucket test on both full
root lists follows by applying Markov to 2^occupancy at 257 and
summing over sides and tags, each atom at most 1/m+2^(-120).
Use the projected shortage and enlarged pair counts in
[FSOwnerPrefix](FSOwnerPrefix2752.md) and SignLogOrderLoss2752.
For owner one can use expanded_loss for the old array and union
the enlarged low-bit repeats once more within the secondary allowance.

Outside L,B,V at least O offers are available unless already accepted.
Outside G as well, N are available. Use the local decision_return split before forgetting status. Zero resumes
with credit or ends on the last debit. One selects unless vetoed by a
twin already charged to L. A fourteenth unsuccessful raw hit gives
internal status four and the patched zero exit (LogCapOwnerMeter2752).
The cursor induction excludes
any other internal miss. Therefore the bad-success cover is L,B,V,M(O).
For stages zero and one the failure cover is

    L ∪ B ∪ V ∪ M(N) ∪ (G ∩ M(O)).

The last event supplies D_extra. Test G on tree coordinates alone
using owner_extra or ht0_extra of SignLogOrderExtra2752. The fixed
carry makes M(O) a test of the independent offer factor. Thus its
intersection costs at most (1−stageHitQ)^O / 8192 ≤ stageBadQ / 8192.
No conditioning on actual traversal length occurs. M(N) costs
(1−stageHitQ)^N. For stages two and three N=O and G is empty.
Use the four events with empty extra refusal if all refusals have
been included in V. A fuel cutoff is no completed failure.

Apply the joint split on each cylinder and sum the masses. The
old projection is uniform since every choice has equally many lifts.
Price the owner before summation at its local carry. Drop the good
indicator only after work domination, then integrate HT scratch out.

## Installation boundary

This is a paper reduction using the indicated installed transition
rules. The Lean gaps are the stopped partition with address freshness
for every actual stage entry, the image-to-transition refinement
including callback status and cache preservation, and instantiation
of the projected loss and cost lemmas on that refinement. In particular
an independently possible early status-four return outside the
fourteen-refusal rule would require a separate cover. The argument
does not classify arbitrary external stops as retries or prove the
closed certificate.
