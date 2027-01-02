# Regenerating the sparse sieve aggregates

The seven AggData modules at 401068963d measure 258,356 bytes by file
length. They duplicate information in MinimalLookup. I estimate a saving
of 210,000 packed bytes by reconstructing their proposals during
elaboration while retaining the original tab_ok statements and proofs.

## Worked argument

Fix last age z, least age e and endpoint count h. Initialize one
accumulator for each key 0 through 4385. For each first age a from
0 through 6 with eta a z = h, visit every pair (k,v) in minTab z a e.
Add fee a z times v to position k. After processing a prefix of the
input, each position contains the sum of contributions from exactly
that prefix, by induction on the visited pairs. Scanning keys upward
and prepending nonzero totals produces a strictly descending list
with one entry per occupied key. No sort or dense table remains
in the resulting proposal.

The reference encoding is linear in these contributions. In particular
the coefficient of key k before carrying is the sum at k. The existing
tab_ok checks the descending property, entry and source bounds, and
equality with the fee-weighted encoding directly by kernel reduction.
It remains the certificate for the generated list. No equality between
the executable procedure and a reference function is assumed.

## Independent integer check

I parsed the 147 input lists on main. For each of the 63 output lists
I accumulated a dictionary by key, using the two zero-age indicators
for eta and max(13, 2^(a+1) − 1) times max(7, 2^z − 1) for fee. I
sorted nonzero items by descending key and compared all pairs with
the stored lists. Measured totals were 29,073 contributing pairs
and 13,680 output pairs. All keys were in range. The measured largest
total was 163,176,240,343,347 (48 bits). Every list matched exactly.

The 4,386-slot array is temporary. The kernel receives a list and
the same decision problem. This does not guarantee identical process
RSS. A matched Linux build and memory comparison remain open.

The measured source total for the seven table files plus MinimalLookup
fell from 261,836 to 14,914 bytes, a saving of 246,922. The 30
nonempty lists use eval%. The other 33 remain empty literals. All
seven tab_ok proof bodies are unchanged. The local build plan for
the seven roots lists 20 modules and one external import.
