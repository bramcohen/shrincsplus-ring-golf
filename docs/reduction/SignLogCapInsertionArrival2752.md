# From a prepared owner append to a stopped scan

## Approach

End each recursive child calculation at its insertion call. At this
point the selected record has been written, and its own link is zero.
The two directories still describe the old prefixes. This is the last
point at which all earlier record words may be required unchanged.
Use the proven write footprint for the next two stores.

## Estimate

Let n be the number of steps spent reaching the call, R the traversal
reserve for later half-steps and M the remaining traversal allowance.
Require n + 12332 + R ≤ M. The selected bucket contains at most 255
old entries since its extension has size at most 256. At most 2571
steps are needed to return to seek offset 18 and 9761 to scan and
advance. Thus for an actual return length i ≤ 2571 we have
(n+i)+9761+R ≤ M. Callback execution is paid separately.

## Proof

Take side b and index j. The input lists are the selected prefix of
length j and the opposite prefix of length j for a left insertion or
j+1 for a right insertion. Keep the two terminal maps and require
each selected terminal to differ from every opposite terminal. The
new record's link must differ from every terminal in either map.

Apply Planted.append with the physical tag k of the new entry. The
returned banks describe the extended selected prefix and the original
peer prefix. Only terminal k changes. Its new value is the record
address plus 28. It differs from every peer terminal by the fresh
link condition. All other inequalities hold by the previous cross-bank
condition. This is precisely the update lemma for TwoBanks.

Let u be the physical return state and v its logical lifting to the
parent. The return PC is seek offset 18 and x4 still names the
selected child. By the [control calculation](SignLogCapChildControl2752.md)
the parent fields give Pick at v, both counters agree with their
pre-insertion values, and the opening context and owner control hold
at v. The record pointer in x8 before the call equals the selected
item pointer at v by START preservation. This permits rewriting the
three postconditions for the new tree, the record limbs and the tag
at that pointer.

Compose the two stopped prefixes at the call. Lifting is a description
of the memory at the scan, not an extra execution step. Counter
equalities compose transitively through v since lifting changes no
memory. Apply TwoBanks.arrival to the composed prefix with the
opposite bucket. Its continuation transports both banks across any
completed scan. For a left insertion swap the resulting pair to use
RootBanks.odd. For a right insertion swap back to left first and use
RootBanks.even at j+1. Equivalently one may keep the orientation of
the inserted side through the scan and convert only at its boundary.

This leaves the recursive child execution up to the call, including
the successor state of descendants, as a separate premise. In
particular, preserving the root's controls does not imply that the
child's internal demand has advanced correctly.

## Lean cost

Separate the pre-call record facts, the bank update and the arrival
composition. Use projections of the two directory witnesses. Avoid
unfolding the linked-chain predicate or the stopped interpreter.
Specialize the equalities about registers to x2, x3, x4, x6, x7 and
x26 and use linear arithmetic for the single reserve inequality.
The script checks side conversion and the tight reserve endpoints.
