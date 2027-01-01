# Sparse comparison masks for rank profiles

Retain the first-occurrence grouping of ReaderRankProfiles at 593f0b286.
Replace bit counting with reduction modulo 65535 so the profile producer
can run on ordinary Lean naturals. Read each of top, second, middle,
last in Alias29Alphabet directly, without deduplicating positions.

```lean
def sparse (xs : List Nat) := xs.foldr (fun b a => b+65536*a) 0

theorem count_mod (xs : List Nat) :
    sparse xs % 65535 = xs.sum % 65535

theorem count (xs : List Nat) (h : xs.sum < 65535) :
    sparse xs % 65535 = xs.sum

theorem threshold (v d : Nat) (hv : v < 16) (hd : d < 16) :
    (15+v-d)/16%2 = if d < v then 1 else 0
```

The count identity follows by induction since 65536 is one modulo
65535. Each flag is zero or one, so at most 2025 positions guarantee
the strict bound. For a packed word with N positions, U is the sparse
packing of N ones. For nibble j form D by shifting right 4j and masking
by 15U. Subtract D from (15+v)U. Every digit is between 0 and 30, so
there is no borrow or carry. Shift right four bits and mask by U. The
threshold lemma holds by the two cases d < v and v ≤ d and yields
exactly the comparison flag for every position. Intersections preserve
this sparse form.

For missing mask M, target x and start r from zero through four, start
with U. At position d from r through three, intersect with the flags for
x[d] if d is missing. Otherwise add the current count times 2^(3+r−d)
to the constant term. The mask before d contains exactly the indices
passing the earlier required tests. The final count times 2^r is the
linear coefficient. Both fit 16 bits since each is at most 16N. Pack
the five pairs into a key. Scanning the alphabet in order, assign a
new key the number of keys already seen and increment its count, or
increment the count at the existing label. After each prefix the labels
are ordered by first occurrence and the counts are the histogram of that
prefix. Both fit twelve bits. Store the label at each original position
and the multiplicity followed by the key at each profile entry.

Run scripts/RankFlag2752.py on src at 1b6c24256. All 64 profile and
64 index words matched over 63,680 positions, covering 4,953 profiles
with at most 323 in a table. Retain every existing checkProfile and
the verified polynomial bridge. This reproduces the existing rank
discount, with no further byte or runtime credit. The producer's
output can also feed the arithmetic leaf proposals via LawRebuild.
