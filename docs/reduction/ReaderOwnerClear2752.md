# A total isolated start at menu clear

For the isolated row in R3oOwner2752 §2, take the synthetic cut at
0x6d8c, after the deep calls and before the clear loop. This cut belongs
to the first-exit experiment. We do not claim that changing memory is a
machine step, or that the resulting state was reached on a signing run.
The reached comparison needs its own relation between the two cuts.
The benefit is that no hash-dependent data obtained during the deep
execution enters the isolated start.

Fix the input, FixedBoot witness, salt, digest and mark from §2.
For a given place p and carry c, use clearTraced on identical primed
starts and the constant zero hash, retaining the first clear state u.
Its AtClear, all RingFields, emptyChoices and High follow exactly as
in FixedBoot.seek before seekInstalled. Define wipe u by setting memory
words whose addresses are in [0x44000,0x48000) to zero. Use wipe u
as the isolated start, chosen once for p and c before any row sample.

**AtClear survives.** Its pc and register clauses are unchanged. Its
height, retry words, bitmap, saved words, fields, metadata slots and
input storage lie outside this interval. The copy clause is existential.
Given its witness r, take r' to be wipe r with x19 set to 0x44000.
The field and sibling copies have sources below 0x44000 and destinations
above 0x48000. For labels, src(0x44000,i) equals dst(labels,i), so
both sides at lane 0,8,16 are zero since i<8·2^H≤512. At every
unwritten address the original memories agree, hence so do their
wipes. This proves Row2.Output r' (wipe u) H. This argument uses only
the copy specification, which places no alignment or separate source
condition on r'. The three pack words for each RingFields slot, the
choice bank and the high ROM also lie outside the wiped interval.

**Physical seek.** Run seekInstalled from wipe u with the actual row
hash. Its KeptCopy retains the input triples and all wiped labels.
ExtraFrame retains the high ROM and empty choices. For o<64 and b,e<2
the index 4o+2b+e is at most 255. Both loads use offsets in
{0,8,16,32,40,48} of this 64-byte slot, entirely within the wiped
interval. Thus LoadsAt holds for the fixed all-zero input array even
on unused labels. The run yields a prefix from wipe u of cost at most
28099, enough for normReserve.

**Closing the row.** Use normControl for the position and Access.root
for the same seek. Apply normPrepared with origin wipe u, the installation,
the transferred root data, primedContext and DebitReadback.credit as
in normalizedPrepared. Here the only change to the prefix argument
is its initial cut. The carry word is preserved from ownerStart by
SearchStart.ready.saved. This gives Prepared with the actual response
and the abstract order. Use Basis.atom_read and Basis.draw_response
then Isolated.facts with the fixed depth-one ports. The carry and
exterior permutation hypotheses are exactly Basis.high and Basis.exterior.
No deep labels or additional coordinates are assumed fixed in the row.
