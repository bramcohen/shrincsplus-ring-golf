# Replace sieve column trees by two direct Nat reads

The historical SievePieces0 through Pieces7 modules cost 1548.81
user s collectively even though the division into many theorem
sites puts them below the named top thirty. This change targets
their findCh and findT calls. It also replaces the upstream K and W
trees in SieveColData0 through ColData16. Keep the short-set,
profile, group, menu and final EXw checks.

## Slot words

For each column choose positive b,m. Store b displacements and
m slots. Use 17 and 58 bits respectively, in pages of 64 with an
additional low 12-bit page number. Read field i by shifting the
selected page by 12+w·(i%64) then masking w bits. The bottom tags
range from 1 to 2108. Their only purpose is to separate large
source literals in the kernel. The untagged pages have as many
as 178 distinct values sharing the low 64 bits.

For a BinKey k in the column form z from the remaining arc list
and deleted age list. Put up to five successive arc indices plus
one in seven-bit digits, zero padded. Shift by nine and add the
three counts of ages 3,4,5 in three-bit fields. Use

    def addr (b m : Nat) (read : Nat → Nat) (z : Nat) :=
      (z / b + read (z % b)) % m

At the selected slot, zero means absent. For nonzero records
require a positive low 14-bit field encoding group g plus one.
Decode the higher 44 bits back to a rest list and a sorted age
list t. Form a **full** key K from the rest, t, mult t, the
column number and feeOfA applied to the rest. Test K=k exactly
and the original profile membership in gP g. Reject any failure.
The per-slot static tests require g<NG and gL g=t.length.

There is no need to prove that addr is injective or that a
malformed BinKey is recovered from z. The complete equality is
essential. For generated rows the fee survives because deletions
are restricted to arcs away from both endpoints and preserve the
order. A formerly absent endpoint cannot be created by deleting
arcs from the strictly increasing short chain. The replay checks
fee equality directly. The age multiset determines mult since
its definition uses only counts, length and a product.

## Proof against the existing consumer

Fix c. Let U be the list of decoded nonempty rows in slot order.
Let T map each such row to (K,gP g). Define row k by the same
deterministic lookup, with default (k,[]) on absence. For every
e in entriesL c, mem_entriesL supplies a piece containing e.
Its successful check gives row e.1 in T since addr<m, its first
component equal to e.1 and membership of e.2 in its second
component. This is exactly the premise of sum_le_cover in
SieveBound. The lookup argument must be the key alone, even
if there are several profiles for that key. Reuse the beginning
of extra_le through that lemma with this T. No reverse inclusion,
uniqueness of leaves, or sorted tree obligation is needed.

Now G_Mg and the static length check rewrite each summand on T
to fee·mult·Mg evaluated at group g. Use Mg_MK with g<NG and
aggregate (kofT g,fee·mult) over U by the weighted lemma of
FrontHistogram2752. Keep the original AW.wl as the right list
and check fits and histogram equality. The result is the old
rhs_eq right side, hence extra_sum_le continues from there with
the same EXw checks. This proves an upper bound even if some
extra table rows never occur. Replace the intermediate tree
interfaces together. Do not claim aggOK for a nonexistent tree.

## Reproduction

Run python3 -I -B docs/reduction/scripts/ColumnSlots2752.py.
Stdout SHA256 2587bbd0a191a4def4cf5721796bc0ca8ce401adc1ead77591cb9521413f2a39.
The generator tries increasing b,m starting near one third and
five quarters of the number of keys. Assign offsets to the
largest buckets first. Discard a trial with colliding residues
in one bucket or no fitting offset. Only the checked output
enters the proof. Original leaves are candidate data. The script
reconstructs deletions from all short sets and compares decoded
keys, fees and profile memberships. All 352211 requests succeed
at 84457 distinct keys in 105605 slots. All 18 nonempty column
histograms match. Empty columns can use an empty table and no
lookup, by their piece checks. The arithmetic pilot does not
establish the general Lean implication.

## Conditional census

The K and W expressions alone use 4172621 bytes. New tagged
literals and separators take 1652049. Allow another 100000 B
for dispatch, decoding, histogram proof and replacing the tree
interfaces. No further AW or K2 credit. Only use where these
upstream trees would ship. SS changes different lists but
requires a joint time measurement.

Assume half the historical 1548.81 user s is kernel time, two
passes, and a 20% reduction from removing both tree descents.
Charge 200 μs per occupied slot twice and reserve another 100 s
for empty slots, glue and proof. Net saving 175.9792 CPU s. If
the kernel share is one quarter the saving falls to 21.0982.
Actual access costs, source closure, RSS and time are open.
Start with column 1 and compare the complete consuming pieces.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 10.7.5 and 11.6.4 W17.CS | 3 | astra-w17 | ColumnSlots2752 replaces K2 and FH route, arithmetic stage 4 | 0 | −2420572 | −175.9792 |
