# Section 3 retained-front cut

## Consumer boundary

At main d747509267 the full-scope mapping names
Uniform2752RetainedFrontBound at 3ebc95883 in rows 3.2.3.1.1,
3.2.3.1.1.1, 3.2.3.1.1.2 and 3.2.3.1.2.2. In the scope graph it is a
root, with no incoming import. No other src module at that revision
mentions its module name. Thus deleting the evidence root would give
a fictitious saving. It would leave the nontriple inequality unproved.

At 1b6c24256 Uniform2752RetainedWireBounds.lean lines 16–18,
Recorded.Tables.front supplies Board.frontCheck. Both early_of_tables
and middle_of_tables pass that field to Concrete.physical_of_tables
in Uniform2752RetainedWirePhysical.lean. Board.concrete_funding uses
front_price at zero and at each successor. Uniform2752LargeFirstReadWireConcrete.lean
lines 20–22 require exactly

~~~lean
∀ i : Fin 7, (upperRef 29 (Recorded.firstRate e j b) (5-j) b Q29.K).getD i.val 0 ≤
  (Recorded.price e j b).front i
~~~

Here e belongs to the nine endpoints, j < 36 and FirstCover.supported
1 j b holds. For b true expand upperRef directly. For b false put
r = Recorded.firstRate e j false, f = min (5-j) 2. The only expensive
interface needed, in the open namespaces of FrontBound, is

~~~lean
∀ (K : Nat → Nat), capsOf 29 K = caps29 →
  ∀ r ∈ rates20, ∀ f < 3, ∀ z < 7,
    ((sieveRef 29 r K).getD f []).getD z 0 ≤ (rowL r).getD (7*f+z) 0
~~~

Apply sieve_le with the same six inputs and two index bounds, then
transitivity with the ≤ direction of rowB_eq. The caller needs the
caps equality at Q29.K, rate membership and the final literal price
comparison. See RetainedFrontSieve2752. Equality with rowL alone
does not compare the reference sieve. A smaller public statement
can hide HBr and rowB but their proofs still enter replay. A direct
kernel expansion of partialRef loops over 34×3×129 places per
coordinate even before evaluating nonempty bins, whose reference sum
has 129×129 terms. There is no measured cost for that alternative.

## Replace literal witnesses locally

Keep the existing checker theorems, including the main and extra
walks, unchanged. Change only the right sides of data definitions.
The Python experiment constructs four candidate families before any
Lean transcription. It reads the frozen Git blobs, checks field ranges
and reconstructs all 865 original values from the proposed literals.
The test for the leaf keys includes their exact coefficients and fees.
It does not require a Lean correctness theorem about the compressor.
The old kernel checks on the decoded objects remain obligatory.

Use little-endian lists of 4096-bit naturals, written in decimal.
A field of width w contributes x times 2 to the power of the number
of preceding bits. For a cursor with word a, offset i and remaining
words, return (a / 2^i) mod 2^w when i+w ≤ 4096. Otherwise add
the low i+w−4096 bits of the next word shifted left by 4096−i.
Advance by w, dropping the first word at equality too. Width zero
returns zero without touching a word. At most one boundary is crossed.
Induct on fields. The remaining represented integer after k bits is
the original integer divided by 2^k, rounded down. The formula extracts
its residue mod 2^w by the division algorithm. Since x < 2^w it returns
x and quotienting again gives the induction hypothesis at k+w.

Use structural recursion on count for lists and on fuel for trees,
passing the residual cursor to the next child. One plus total bits
suffices as initial depth fuel because every node consumes a tag.
Give arbitrary total defaults at exhaustion. On encoded inputs the
field invariant implies that list lengths, order, and branch tags
are recovered, so structural induction recovers both trees. Keep
the original top-level joins of named subtrees. Use fixed small
lookups for the 32 key pairs and 17 fees. Use a separate balanced
lookup for the 3101 profiles occurring in SetsData. Do not import
ColGroups back into the sets. Equal cardinality alone fails here.
The profile (3,0,0,[0,0,0,0,0]) is absent from that column dictionary.
Every lookup index is constructed by exact equality. The complete
schemas and round-trip checks are in scripts/WholeFrontPack2752.py.

## Non-overlapping options for 3.2.3.1.1.1

| ID | Stage | Owner | Replacement | ΔμG | Δ layout B | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| W20.FP1 | 2 high | astra-w20 | ShortData 24 lists | 0 | −382709 | +25.3035 |
| W20.FP2 | 2 high | astra-w20 | SetsData 44 tables | 0 | −2000843 | +29.6785 |
| W20.FP3 | 2 high | astra-w20 | BinsData 34 rows | 0 | −788052 | +54.2452 |
| W20.FP4 | 2 high | astra-w20 | ColData 763 trees | 0 | −1754268 | +95.7519 |

Base is the 17026162 exclusive layout B in WholeFrontScope2752.
Include FP1's shared cursor in every nonempty subset, charging its
20000 B once even without FP1. Other allowances are 150000 B for
FP2 (including the 131212 B unminified profile list), 10000 B for
FP3 and 20000 B for FP4. Thus FP2 alone saves 1980843 B. The
replacement sources before allowances cost 486204, 653981, 4199792,
2465886 B respectively, using raw lengths including untouched text.
All four together reduce the exclusive price to 12100290 B, saving
4925872 B at +204.9791 CPU s in the stated scenario.

The CPU column is a sensitivity of 100 μs per decoded field, once,
without credit for eliminated literal elaboration. At 10 or 1000 μs
the sum becomes 20.49791 or 2049.791 s. Multiply by actual evaluation
passes, including replay if appropriate. Neither sharing nor peak
memory is proved. Prioritize FP2 on bytes per field. Pilot the largest
table before applying any credit. No change to prices, constraints or
cryptographic budget. Do not combine with a replacement deleting the
same data. These are conditional options, with no Lean build claim.

Run python3 -I -B docs/reduction/scripts/WholeFrontPack2752.py.
Digest of the dictionaries and source digest lines is
`75010eed8df14f5502059e653f929f4cf42d933191a25d38426e9b8752a05f15`.

## Reconciliation with the other front encodings

FrontPayload2752 at b633c6274 gives stronger byte cuts on the same
58 modules under the same cleaned baseline. W17.SSC replaces FP1
and FP2 jointly, W17.CS replaces FP4 and either W17.BF or W17.BP
replaces FP3. For minimum projected bytes prefer SSC+CS+BP, leaving
7003751 B instead of 12100290 B. BF saves less space and avoids
recomputing the bin values. No runtime ordering follows from the
reported figures. My field prices assume one traversal. For example
30 FP3 traversals cost 1627.356 CPU seconds at 100 μs per field,
before any repeated decoding by the elaborator. Use one kernel
pass under the packaging policy in WholeProfileReport2752. A single
kernel pass still includes all separate checks on the same table.
Do not halve a price containing both elaboration and checking without
measuring which parts repeat.
