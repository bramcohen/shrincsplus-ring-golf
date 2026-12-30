# Second reading of the bounded lower search

I checked [SignLogHeapBounded2752](SignLogHeapBounded2752.md) against
`6f0681be411519b67ec7318d38b47b3c85b1782b`. Names below are at that
revision. The four local claims hold. The stage and comparison arguments
need extra caller and frame facts as detailed below. This is a paper
review of instruction counts, with no claim about cycles.

## First stop and step count — verified

Take a root seek with arbitrary retained heap, zero ledger, AtSeek
and Shape none. SearchDet.search_det with books_true gives a minimal
n. At every i<n reconstruct RealS at the actual iterate via detPhases,
so the phase cases have their witnesses. At n use the last edge to
obtain the active bound. ShapeOf at stopped is True and cannot supply it.
No reasoning about a row at an unreachable heap is necessary.

Use the counters of §2. Descend replaces A by 2A or 2A+1, and resume
alone changes it back by integer division by two. Shape.resume gives
A≥2 on the latter. Hence depth at stop is δ=d−r in [0,10] since
Here.active bounds pre-stop A by 1983, with the same bound after a
final full, failed match, root row or root pop. Count entries and exits
of resume, tip and row. They start and end empty, giving r=b, v≤b
and w=z+e. Every full and failed match terminates, so f+x≤1.

For z, add to the running count the indicator that the current phase
is a nonroot seek with nonzero cursor. A seek to row exchanges the
indicator for an event. Full or tip may discard it. Only descent
can introduce it because rowNext and rootNext return to seek only
through advanced (CUR zero), including after a pop. Thus z≤d.
For the root the same indicator starts at most one and cannot be
introduced by descent. Hence e≤1 even on restart.

Each tip or successful matched edge increases exactly one nonroot
length by one. TipAt.of_case or MatchAt.room supplies strict room.
Flagging/linking changes no length. Thus F_now+b=F_entry on every
prefix. A failed match still has one free slot and no commit, giving
b+x≤F_entry. With the source partition this yields

    n = d+v+2(z+e)+f+b+x+r
      ≤ 3d+3b+3 = 6b+3δ+3 ≤ 6F_entry+33.

This implies the requested +40. TipCallsH has one packet plus at
most one extra, and matched has exactly one. Thus length ≤ b+v+x
≤ 2b+x ≤ 2F_entry, also giving the stronger residual bound with
+x. This uses a first stop, never a repeated stopped self-loop.

## Terminal and restart costs — verified

* **2616.** SearchDet.matchedNext takes the miss arm only for
  A=2 or 3 and ¬Fresh. MatchAt.deep excludes smaller frames.
  Negating the conjunction in Fresh gives exactly the length or
  duplicate witness of MatchAt.run_miss. The machine proof composes
  pair_call' (14), PairReady.reply_shared (11), Space.head (17),
  call_slice (1), indexed_exact (≤2567). Total ≤2610≤2616.
  In particular the helper bound is the unconditional one. The
  accepting-chain estimate cannot be used here. The failed insertion
  leaves the logical heap unchanged even though it may write the free
  slot. Its ledger is loopsOnly 2616, with no body charge. A full
  seek has only head. The two events are disjoint.
* **Restart.** RuleSeek.seekSteps at root row is 1+9. The row state
  carries RowRegs and seekCase=row, hence a nonzero cursor. Shape.root
  and Realizes.chains supply the selected chain suffix as in
  det_root_row_step. RootAt.run costs ≤27. RootHit.jump costs one
  by x4=x6, so 10+27+1=38≤40. If the chain is exhausted the same
  10+27 is spent once and the next seek has zero cursor. A root
  pop and scan costs 6+27≤40. These are physical bounds on witnesses
  inside the rules. The abstract ledger alone would give 18+40.

In detail the fixed part before the jump is at most
18(d+v+z+f)+40(b+z)+160b+37e ≤ 294b+76δ+18f+37.
At a root stop δ=f=x=0. At other stops even 76·10+18+37+1
is covered by 12·320+40. The remainder 320b is paid by free slots.
Charge 2616x once on the right when cancelling the potential.

For nonroot rows write s=2t or 2t+1. The successive past values
are t², t(t+1), (t+1)², with increments t and t+1. Shape.drawn,
partner, room and twin_cap bound s by 2m and strictly below 2m
when made. For a resumed row use Shape.path at the child to get
the parent's zero cursor and Shape.made with the resume flag before
popping. For a saved cursor use Shape.cursor and rec_toNat including
the one-past index, so 0≤c≤width. Exhaustion advances past+c by
width−c, and a hit by i+1, exactly the two rowBook charges after
multiplying by four. Unchanged STEP/CUR at every other summand is
essential. Root rows have zero variable charge. Twin insertion at
old length t drops T by 7t, also at tips since every tip index is
≥4. At frames 2 and 3, label reduces modulo 124,78,90 respectively
by layer at parent index one. Room, label<128 and Fresh's r<256
give allowD_appended. The drop is 1280+5r(256−r)−5(r+1)(255−r)
=5+10r. This establishes the balance with the single exception above.

## Independent arithmetic and route check — verified

I expanded SignLogHeapRows2752.schedule, using its HT0 cap 11800
rather than the older SignLowerRows cap 10611. Sum capacities at
indices 2 through count−1 for C and square capacities at **even**
indices 4 through count−2 for P′. Put B=320C+11P′+2560c,
S=413+74(count−1), M=portOffers, N=B+40+3840+2616.

| Layer | C | c | P′ | N+S | S+B+40M+300000 | Offers.work minus preceding column |
|---|---:|---:|---:|---:|---:|---:|
| HT0 | 98224 | 11800 | 23201248 | 316936019 | 361229523 | 29443341 |
| HT1 | 101520 | 9270 | 22722462 | 306318333 | 350213477 | 24757285 |
| HT2 | 101064 | 10988 | 23322492 | 317099783 | 370521247 | 19497621 |

For each of 512,992,512 rows respectively, start at frame 1. For
j=d down to 0, check that the current frame is internal, then
replace it by twice itself plus bit j of R. I checked 4608,9888,4608
bit selections respectively, with each layer's final frames exactly
[count/2,count). Here is a closed check of the enumeration.
The binary address after the final selection is 2^(d+1)+R.
The outer layers give [512,1024). HT1 rows 0…959 give [1024,1984)
and 960…991 give [992,1024). Every strict ancestor therefore lies
in [1,count/2). Before bit j the index is the final address shifted
right by j+1. Both children exist. At j=0 there is no call to
slotChildren, just the two Cell obligations. This distinguishes
the last selected leaf from the parent of the last pair.

For the induction start use RootHit.partner and tagged_mem before
weakening indices to capacities. RootHit.pair already derives made
from the saved link. Shape.drawn then gives strict membership on
the draw side. The parity switch puts x17 at 2 and x18 at 3.
MatchAt.hli/hri, join and Realizes.room allow entry_rec to undo
both truncations in pairRec. The only updates of old records change
links or flags. Tip insertion needs no internal child proof. This
proves Links preservation by slot monotonicity. RecAt.left/right
are the aligned two halves of the word at +16. UpperOffer.Entry
implies Lower.Cell and the list lower bound. The two register
equations and the reversed recurrence now give Trail without using
the offer count, a nonce or value uniqueness.

## Hypotheses at the interfaces

* **Verified locally.** startSeek needs resumePC, x2 and Source.
  source_of gives Source for inputsOf. Two starts need agreement of
  tree and triples to identify those inputs. H₀ has empty records,
  shape_zero and trivial Links. The count follows from Ready.count
  by the same extractWord32_replaceWord32_same step as initial_slots.
  Caller link is distinct from count and is supplied by Environment.link
  or the lower packet setup. Ready.mem applies at 0xb2000 since the
  descriptor end is at most 0xb1000.
* **Frame strengthening required.** SearchDet.Det and Plain do not
  export control-word preservation. On the same witnesses retain
  equality at 0xb2000, 0xb2008 and 0xb2010, also at 0x18f8 and
  every LowerCall.Safe word for stage use. The writes are confined
  to packet/reply, descriptors and list storage. In particular
  lists_low and lists_fit put records below 0xfcf000 and at least
  0xc0000. Heads at 2,3 are 0xc0000+32c and 0xc0000+104c
  by the 72c stride. The 128 four-byte heads fit, even after aligning
  to doublewords. For the failed helper use root_miss's outside-slot
  equality. Keep the full count word within one run, only its low
  half across starts. The displayed boundedSearchGoal omits the
  middle word and the wider frame. Retain them in a stronger lemma
  before projection. Transfer also requires base and Preserved.
* **Conditional continuation.** To restore the tree on an Again
  require s[0xb2008]=I.tree at offer entry. AtSeek alone does not
  imply this. Changing just that word preserves AtSeek and all
  logical records but changes Resume.pos. Source and the stronger
  frame supply it on setup runs. Done.frame covers the live heap,
  triples, link and saved tree, while Done.snapshot restores the
  saved registers. Resume supplies the ports and control, Done.base
  the stack. Use batch=0 to choose seek. Require positive count
  before debit, or zero minus one wraps. The last case never
  restarts. Offers.loop additionally needs Environment.tab, positive
  slots, pad<14, and the separate FixedSegment projection.
* **Unverifiable from search hypotheses alone.** exit_sync needs
  a common status. Equal pair addresses alone leave the packet
  header at h.offset and shifted word at 4320 unconstrained.
  SignUpperDecision.status also reads carry at 0x18f0 and, for
  a drawn unscreened answer, pad at 0x18f8 (12 versus 13 gives
  status 0 versus 4). Supply a paired caller invariant on these
  inputs and a common answer. The equal stored operands follow
  from common heap and strict membership. A selection additionally
  needs the route caller facts in SignPathDispatch.Inputs including
  row, cursor, room, table, leaf and digits. Trail supplies only
  part of that record. SignLogPath.after_dispatch returns Steps,
  and Row.stopped_zero returns Prefix without TracePrefix. Retain
  the quiet traces and cut conditions separately. end_unique only
  compares runs from the same state at actual endpoints. No claim
  of a complete paired stage follows from the four verified bounds.
