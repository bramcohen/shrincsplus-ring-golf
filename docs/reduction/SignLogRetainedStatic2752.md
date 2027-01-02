# The immutable top packet inputs

Define FixedRead z to require a valid aligned four-byte read in
[0x80000,0x9ee00), either below 0x92000 or with residue modulo 64
in {8,12,16,20,32,36,40}. Define StaticCopy r t by equality from r
to t at every FixedRead and equality of the full word at 0x2008.
This covers triples, ancestor pointers, moduli, headers and the low
half at 40. The high half at 40 is COMPLETE and is overwritten.

For BootEvents h r t starting with Inventory r, prove StaticCopy r t.
Use the inventory of each prefix from installedBatchInsertion. Plain
memory equality is immediate. The cursor write is at frame+24 and
cannot be an aligned container of a fixed read. For a single insertion
the container is distinct from the frame base, outside the port band
and below every row allocation, so store_mem_at preserves it. For the
tree word, the parsed call preserves 0x2008, the entry writes only at
the allocated slot and the scan changes at most frame, new+24 and
start+32i+24 with i below count. Explicit bounds from allocation,
count and room put all three above 0x2008. Tip filtering preserves
the fixed reads by FinishedTip.words and preserves 0x2008 by mem.
Batch.unchanged covers the fixed reads and Batch.tree covers 0x2008.
All output arrays and all record starts are at least 0xc0000 by Pool.
Compose these equalities along the events.

At any IssuedAt inside a batch, StaticCopy from the original state to
the final state gives StaticCopy to the request state as well. Indeed
Loop.Keep applies at each fixed read, and IssuedAt.tree is precisely
the missing word. This avoids a second induction over batch prefixes.
