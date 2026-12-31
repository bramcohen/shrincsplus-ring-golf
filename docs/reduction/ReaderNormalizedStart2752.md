# Synthetic entry to the isolated owner search

## 1. Total reset for the log image

In the A5 namespace with the opens of SignLogA5Seek2752 and
SignLogA5Offers2752, add the following statement. Use the same
`Packets` namespace as OfferAt, and `LogCap` from Alias29.U2752.
The bound on y allows even a carry outside the normal target range.

```lean
theorem isolatedStart (p : Place) (y : ℕ) (hy : y < 2^64)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    ∃ S b : MachineState,
      SearchStart (Attached.Route.height p) S b ∧ OfferAt p b ∧
      (b.getMem 0x18f0).toNat = y ∧ LogCap.HasCounts b ∧
      FreshCounters b ∧
      Stores.Owner.LogRows.JoinHeaders.Installed (Attached.Route.height p) b ∧
      Stores.Menu.High (initialState legacy2752 .sign input) b ∧
      (∀ a : Word, 0x44000 ≤ a.toNat → a.toNat < 0x48000 → b.getMem a = 0) ∧
      b.getMem 5120 = 0
```

Take d = height p and n = d.value.toNat. The three constructors
give 4 ≤ n ≤ 6 and d.count = 2^n. Construct a single constant
count bank as follows. Apply Signer.Counts.run to initialMachine
with PC set to 4332. The whole required memory interval is zero.
Apply Signer.Narrow.run at the resulting Done.pc and use
allCounts.from_rows with the identity last frame. This yields
a state C with HasCounts. These are proofs of existence of
constant data. No steps in these two auxiliary constructions
are charged to the owner trace.

Form S with zero memory except for the following disjoint ranges
and single words. Copy C on [0x10000,0x40000) and the initial
state on [0xff6000,∞). Write the 64-bit encodings of Packets.pos p,
p.1.val, n and y at 4320, 4328, 4376 and 0x18f0 respectively.
Use Packets.pos_lt, the first coordinate bound and hy to remove
the reductions. Registers can start at zero. In particular
MenuMiss.degree at both indices is zero by the byte definition
on 5120, so Parameters.of_loaded applies. At the high addresses
any one fixed input suffices. To compare to another initial state,
unfold initialState as in SignLookupTable2752 (file SignLookupTable).
The common image data is written first. The two subsequent 32-byte
writes start at 0 and 48. Expand each as the four word writes,
each address strictly below 80. A final register write leaves
memory unchanged. This argument gives equality even outside the
range covered by initial_data. For the log image use its identical
sign data and base as in the existing loaded-parameters comparison.

Make u from S by writing RingMeta.item S i at 5184+8i for i < 46,
setting PC to 0x6d8c, x2 to 0x18d0, x19 to 0x44000 and x26 to
the word 2^n. The metadata sources throughout are S. There is no
recursive definition involving the fresh record. The record
addresses are injective by RingMeta.slot_nat and confined to
[5184,5552). Therefore the fields, saved interval, RetryWord,
Bitmap.Region and RingRows.InputStorage all agree with S by
the defining inequalities and finite list of low retry words.

For AtClear.copies take u itself as the source in Row2.Output.
The field source at 8192 and destination 0x70018 have zero
lanes. For siblings the source 8288+32i and destination
0x70060+24i for i < 44 also have zero lanes at offsets 0,8,16.
For labels the source and destination are literally the same
address 0x44000+32i by the choice of x19. The other-memory
condition is reflexive. This proves AtClear n S u including all
its metadata and frame fields. No ring computation or scan
history is required to inhabit this predicate.

Apply seekHeaders at any one fixed hash, for instance the
constant zero function. Keep its SearchStart, KeptCopy,
FreshCounters and JoinHeaders.Installed. Use SearchStart.ready.fields
for 4320, 4328 and 5120, ready.saved for 0x18f0, ready.retry
for the high data and KeptCopy.labels on the entire zero bank.
Use allCounts.preserve via SearchStart.storage and CountCell.bounds
inside [0x10000,0x40000). This completes the construction.
In particular every MenuChain.load on either side of a valid
quarter is the zero triple by expansion of the three lanes,
since the last possible byte offset of a word start is
32*(8*64-1)+16. The metadata at 0x1440 and 0x1448 must be
taken from the constructed records. Setting the entire words
to zero after producing the records would invalidate AtClear.

Choose this pair once as a function of p and y using a fixed
input. The seek state b carries 1150000 offers and pad zero by
FreshCounters.amount. The older 722181 constant cannot be used
for this image. The paired inventory and cleared heads follow
by SearchStart.installed and the construction of ComparedSearch.initial
on the two Ready witnesses, using OfferAt.pos on each side
for the packet equality. This construction neither samples a block
nor selects any paid witness.
