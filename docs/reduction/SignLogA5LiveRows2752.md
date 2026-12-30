# Occupied owner rows and the two kinds of child

Use a single immutable natural START vector A. Each lane realizes
A,c by Inventory and beginAt(j)=A(j) for 1≤j<2H. Here H is the
owner count. In each occupied record b=A(j)+32i, i<c(j), require

* equal payload words at b,b+8 and equal 32-bit fields at b+24
  and b+28,
* for each e<2 a common target x with both reads at b+4e+16 equal
  to truncate32 x,
* if j<H, x=w(A(2j+e)+32r) for some r<c(2j+e),
* if H≤j, x=addrOf y for some y in the common live set L with
  slot number at least 20.

Call the conjunction over occupied records Rows. Carry Paired L
and both realizations. Initially choose A from the left inventory.
Equal starts give the right realization, and all row conditions
are empty. The fifth field at +28 may be a flag or a link. This
invariant uses equality only and does not conflate their meanings.

## Reading the invariant

For each occupied record, the physical pointer is w b by
Records.addr and the START equation. From Bounds, b is aligned,
b≥0x104000 and b+32≤LIMIT≤0x800000. Thus the common target in
either case fits 32 bits, by the same argument for an internal
child and Cache.span for a half. A zero-extended read recovers x.
The two 32-bit equalities at +16 and +20 imply equality of the
entire child word by Batch.mem_of_halves. Together with the payload
this yields PairedInventory. The +24 equality gives equality of
TopSeek.label using word_eq_getWord32. Drawn c j n ensures that
n/2 is occupied at source j n and each i<count n is occupied
at peer j n. Applying label equality at these indices gives Deep.Agree
for any allowed saved offset k. At a tip, the occupied cells give
exactly Append.Rows. No read above END has been related.

## Updating one frame

Increasing c pointwise and enlarging L preserves the validity of
every existing target at fixed A. Use an append rule at j with
new counts bump c j 1. The changed row is supplied as a whole,
so both an old matched flag and a terminal-chain store are allowed
within that row. For every other m keep the four aligned words per
occupied slot in both lanes. This suffices for all six reads by
alignment. Use the old target witnesses and monotonicity. The two
new realizations follow from Inventory.append and Update.starts.
A cursor-only change or a register-only move uses the same rule
with unchanged counts and all rows preserved.

For a tip the new row follows directly from Append.Extended, using
the half case at each index, and the updated cache is its cache.
Every other occupied slot misses the interval [A(j),LIMIT(j))
by Spacing. Indeed START≤LIMIT, so the ordered inequality gives
LIMIT of the earlier frame ≤ START of the later. Every changed
record word, including the old match at +24, lies in the tip
interval by search_found and Bounds.room. Hence Result.frame
preserves each of the four words at every other occupied slot.
The frame word itself precedes the record region. Use menu_update
on the two real results. Thus another tip request can apply the
same invariant with the new counts, even if the matched old flag
was already set. The separate bucket ordering and descriptor
cursor invariants remain obligations of the traversal.
