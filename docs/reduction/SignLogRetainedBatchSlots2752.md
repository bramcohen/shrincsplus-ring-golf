# Surviving records of the top batch

Write SlotEq s t x for equality of memory at x, x+8 and x+16, together
with equality of the low 32 bits at x+24. These four equations compose.
They preserve Matched.Record when x is the slot of the original request.
The high half of the last word is excluded because marking a twin
writes one to that half.

For Actual h im b g p m s t ys c prove the following two conclusions.

* For every i < g.r, SlotEq s t (w (g.a+32*i)).
* For g.r ≤ i < g.r+c.blocks there exists a request state v with
  TopHash.slot v = w (g.a+32*i), v.getReg .x4 = w g.f,
  TopHash.PairReady v, TopHash.modulus v = divisor m,
  Loop.SameLabels v, Loop.Keep g v t and t.getMem 0x2008 = v.getMem 0x2008,
  and Matched.Record v t (h (TopHash.packet (TopHash.pairWords v))) m.

## Twin and output writes

At every address different from the frame base, the low half survives
TopTwins.Exit. Use Exit.scan and split on the result. On a hit split
on equality with each of the two marked addresses. At either address
flag_halves preserves the low half. At all others the full word agrees.

For an old record i < n, appendedWords already gives the first three
words. Its tag address is start + 32i + 24, above the packet and frame
and strictly below the new slot. Thus Parsed and Entry preserve it and
the twin lemma applies. The use step writes at the aligned addresses
of USED and the frame field at 52. The frame ends before start, and
USED is at least slot+32. Neither aligned write can reach the tag.
At i = n, Appended.fields gives the new Record directly.

## Induction

Retain Loop.Keep g v t in Exact.insert. It is the composition of the
frame from updated with the continuation frame. Erasing extra premises
gives History on the same states, hence History.tree supplies the tree
word of each suffix. For a trace starting at count n, transport any
earlier slot i < n with i < g.r+g.cap, and produce the request witness
for every index in [n,n+c.blocks). Filter and turn preserve all four
words by their memory frames because each aligned address with offset
0, 8, 16 or 24 ends by g.d. Use turn_replay with the erased tail.
At insert the old slots use the twin argument then the induction
hypothesis. For index n use the actual reply, comparison, suffix frame
and Appended.fields, transporting the record through the tail as an
old slot. Room and Live.limit imply n < g.r+g.cap. Larger indices use
the tail directly. At setup use determinism to identify the endpoint
of begin_batch. Its only write, COMPLETE at offset 44, is outside
all record slots. The setup contributes zero blocks.

The initial inventory of the whole walk is separate from a batch. It
already contains tip 512 at 0x4bbb50. Its origin must be taken from
Loaded.trace and Loaded.readback.
