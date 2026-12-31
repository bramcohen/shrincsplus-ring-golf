# Sparse answer storage for all twenty retained fronts

Price this against the 2362983 B front inventory in
HeavyResourceChecks2752, revision 3ebc95883. Keep every
mainChk, exChk, tab and rowB comparison. This is a supplier
inventory outside the two-root S estimate. Do not subtract
savings from S or from a new front design lacking these tables.

## Common index lists

Let C be the descending list of columns from 20 to 0 excluding
8, 15 and 16. For each rate the sparse main arm i has the
following list of first projections in source order.

* For 0 ≤ i ≤ 27 take h descending from 7 through min(i,7)
  inclusive, then c in C, returning 21*h+c. Omit just those
  with i=0, h≥2 and c=2.
* For i=28 use 147+c for c in [20,19,18,17,14,9,7,1,0].
* For i=29 use the singleton [161].

The extra arms are indexed by the columns of C in ascending
order. Within each such arm the first projections are 7 down
to 0. Retain the original default [] for both functions.

These are facts about literal lists. No shape assumption on
an unknown sieve is needed. In the main lists, different h
give disjoint intervals of length 21, and within each h the
columns strictly decrease. Thus the keys are distinct. The
last two lists also have distinct keys below 168. The 30
lengths sum to 1012 at each rate. The extra lists have 144
entries at each rate.

## Producer and inverse

Write each value in its shortest positive number n of bytes,
least significant first, preceded by one byte n. The largest
n is at most 27. Concatenate within each arm and pad at the
end with zero to the next multiple of four bytes. Apply the
printable base85 encoding used in SizeTrades2752, independently
per arm. This encoding needs no escaped quote or backslash.
Read each five-character group in that alphabet as the base-85
digits of a big-endian four-byte word. The inequalities
2^32 < 85^5 and 0 ≤ word < 2^32 allow leading zero digits,
and repeated quotient and remainder recover the original word.

For each index in the specified list read the next length and
that many payload bytes. The reconstructed integer is the sum
of the bytes multiplied by successive powers of 256. Induction
on n by splitting off the low byte returns the encoded natural
and leaves the following bytes intact. Induct on the list of
indices with an arbitrary following suffix. The head uses that
single-value fact and the tail induction consumes the remaining
values, leaving exactly the suffix. At the top level require
the remainder to be at most three zero bytes. Recovering all
pairs in order preserves the original first-match semantics of
look, including missing entries.

## Generate mainTab without its literal list

Start 168 counters at zero. After each arm increment counter t
by v for every pair (t,v) in the arm. The invariant after i
arms at slot t is

    counter(t) = Σ j < i, look t (lit j).

For a new arm, induct over the list of distinct keys. A head
equal to t contributes its value and the tail contributes zero
since it omits t. Otherwise the head leaves counter t unchanged
and the induction hypothesis on the tail gives the lookup.
This proves the step and the empty sum proves the base. Emit
the counters in increasing order at i=30. Keep the existing
tab comparison against the definition by lookup. Use eval%
to reify the input lists and sums once. Avoid reducing a string
decoder during individual kernel lookups. A wrong producer
can fail the kernel checks and cannot justify skipping them.

## Pilot and price

Run scripts/ReaderFrontPayload2752.py from the repository root.
It checks the ordered pairs, default branches and reconstructed
mainTab against every file. The output includes the SHA256 of
the encoded arms, each followed by LF, in increasing rate order.

| Data | Arms | Pairs | Old B | Payload B | Largest arm B |
|---|---:|---:|---:|---:|---:|
| Main lit | 600 | 20240 | 1144177 | 607420 | 4615 |
| Extra litE | 360 | 2880 | 199786 | 96005 | 280 |

The difference is 640538 B before calls and decoder. Reserve
60538 B for 960 wrappers, the shared decoder and imports.
Regenerating the twenty mainTab lists saves another 190660 B
before a 20660 B allowance for the generator and calls.
Old sizes count only the source following the declaration colon
up to the next blank line. W19.19 prices both edits together
at −750000 B, leaving 1612983 B in this front inventory.
Allow 75 CPU seconds, or 1.875 s per modified file on average,
for elaboration and imports with no assumed replay speedup.
This needs a measured pilot. The original literals buy back
that overhead. If only replacing the sparse arms count at most
580000 B of savings. W19.18 concerns a separate table. W19.05
can change the sum check, but do not count either storage
saving if another design already generates the same answers.
