# Origin of each occupied HT3 slot

Fix the loaded state r and oracle h. At every state s of BootEvents
require an origin for every InList s j x with 2 ≤ j < 824. Use the
following alternatives.

* The initial slot has j = 512, x = 0x4bbb50 and SlotEq r s x.
* A later tip has a pre-call state v, a post-save state u and a modulus
  m with Fits m, the modulus equation, frame j, slot x, StaticCopy r v,
  the actual tip Saved proof and SlotEq u s x.
* An internal slot has a pre-call state v, frame j, slot x, StaticCopy r v,
  Fits m, the modulus equation and Paired v, and Matched.Record v s
  with the actual pair answer. The two register pointers fit 32 bits.
  For each of the two child pointers extracted at x+16 require SlotEq
  from v to s at that pointer.

The initial heap has just the first alternative by walkHeap.finish,
initialCount and Loaded.trace. In particular the proof does not
invent a second tip execution for the first slot.

## The induction rule

For a transition s to t prove preservation of every old slot and
classify each occupied final address as previously occupied or newly
witnessed. No assumption that a child list is complete is needed.
For an old internal slot the two pointers are unchanged by SlotEq.links.
Use Inventory.records in s to identify each child as an occupied old
slot. Compose its SlotEq with the one from the parent birth. The same
composition preserves the initial and tip witnesses. For a new internal
slot use Inventory.records in t to justify both child addresses.

Only the current row j needs special treatment. Every other row k has
unchanged start and end in the word at frame k. Its occupied addresses
and all four words of each slot are inside the first 64 times capacity k
bytes by Inventory.extent. The reserved interval has 72 times capacity k
bytes, so by monotonicity of start they are disjoint from the first 68
times capacity j bytes. Thus OutsideRow proves the induction rule there.
Memory congruence and cursor changes preserve all slots. A finished tip
filter preserves the row base and all records since OUT starts at the
64-times-capacity boundary.

## Single insertions

Pass from the entry state to the call state by memory equality. The
new slot is start j + 32n. Parsed and Entry give the three registers
for the twin scan and Exit.newEnd gives the new limit. twinData and
lowTwin preserve the record at each ordinal through n. For strictly
earlier ordinals the parsed call and entry store preserve all four
words. For n use Made. The saved pair gives Matched.Record after
rewriting the parsed slot by its slot equation. Children fit by
InList.source and are outside the changed row by their indices.
Use storeOutside with the allocation separation to obtain OutsideRow.

## Batch insertions

Pool and the input and output END fields give initial and final counts
g.r and g.r + cost.blocks. Use priorBatch for indices below g.r and
freshBatch for all other occupied indices. PairReady gives both alignment
and pointer bounds, so SameLabels becomes Paired by word_eq_getWord32.
Use IssuedAt.staticCopy for the fixed fields. At a child address in a
different row the suffix Keep applies to both halves of each word
by allocation separation and alignment, giving SlotEq from the actual
request state. Batch.memory covers the same addresses and all other
frame bases for the whole batch. This closes the induction over the
walk, with inventory and fixed-field facts supplied independently by
the same event prefix.
