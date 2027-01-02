# Tracked owner projections

For compatibility with the existing public path proofs take the
extra header condition of OwnerHeaders only when row2752 q is
none. This is sufficient since a key query has no row. Define
ownerChecked as the old permission together with this implication.
Physical packet constructors still prove the unconditional header
bound. Every earlier use consuming just permission takes the
first projection.

In GoodAt.forget the tracked call is either public or a ring
dependency. A public call has a leaf row by definition, so the
new implication is vacuous. Every ring packet has low byte 231
by ring_low, unchanged on extracting the least significant 64
bits. Hence it satisfies both exclusions regardless of its row.
The two public join constructors use the same join header on the
physical side and the ordinary projection on the listed side.
The original permission on an abstract listed trace is unchanged.
