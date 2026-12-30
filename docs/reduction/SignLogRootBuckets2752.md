# HT2 root buckets at 2,752

## Approach

Keep a single root index in the search invariant. It describes the two
root children and the saved root cursor. Leave the existing saved-cursor
condition for nonroot frames unchanged. Use the modulus of frame 1 for
both root children.

## Estimate

The HT2 root has modulus 90. Each child has modulus 512 and capacity
10,988. The instructions at 0x5170 and 0x5174 read PARENT and then the
parent's MOD. The remainder at 0x5194 determines the stored label.

The two head arrays start at 0x115d80 and 0x1d6fe0. The clear loop
writes 64 doublewords per side, hence 128 four-byte heads. Only 90
heads per side are needed. For capacity C the entire cleared interval
lies inside the child allocation since 32 C + 512 ≤ 72 C.

## Proof

For each root child j and each b below the root modulus, take the
increasing list of indices below used j whose record has label b.
Every live label must be below the root modulus. The four-byte word
at LIMIT + 4 b points to the first record, or zero for an empty list.
At record offset 28 store the next record's address, or zero at the
end. This representation rules out disconnected records. Strictly
increasing links alone allow an all-zero head array with live records.

An append writes the new label at offset 24 and clears the next link
before calling the helper. It changes the terminal zero of exactly one
chain on success. The new index equals the previous used count, hence
is larger than every previous index. A duplicate or exhaustion of the
256 comparisons takes the miss exit without publishing this record.
In particular the pending stores beyond the used prefix do not change
the old chains. Use four-byte preservation for adjacent heads and for
the label sharing a doubleword with the link.

With root demand σ the supplier is frame 2 + σ % 2, at record index
σ / 2 rounded down. The opposite frame supplies the partners. For
fresh entry the cursor is zero. Otherwise it is the address of the
link at offset 28 of the last offered partner in the matching chain.
The scan reads through the cursor, or through the matching head on
fresh entry. A nonzero result saves the new partner's link address
and passes the partner address plus 32 to the orientation code. A
zero result advances the demand and clears the cursor. Counts gives
the partner length. To track offer order, retain the prefix already
offered at this demand. The suffix starts at the pointer read through
the saved link.

For descent and writes outside the two child areas, transfer the
index using equality of the used counts, heads, labels and links.
For a root-child append apply the one-chain update above. For a root
scan keep the chains and update only the cursor condition. The
installer supplies empty chains and a zero cursor.

## Check

Run scripts/SignLogRootBuckets2752.py with the capped image. The
test supplies operands at the record stores, executes the label and
append code and compares ordered offers and cursor values against a
list model. It checks every label on each side three times, for 540
records and 810 offers. It also checks a stale word past the cleared
area, the duplicate exit and the comparison limit. This is a finite
execution check. The general argument requires the invariant above.
