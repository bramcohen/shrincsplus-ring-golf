# Build each cache tab from three independently checked slices

This is an alternative to CacheOverlay2752. Start with its alphabet,
CacheBatch2752 and Alias29Cache. The 61 Eval and 81 MEval modules
have just one importer in the frozen 13954-file inventory, namely
Alias29CachedRows. Keep the references for comparison. Their charges
cannot be removed if other required roots still import them. Use
99045 B from the overlay and 48210 B for MEval as the combined cap.

## Input order

For each Query use its existing index. In order from the least
significant digit the radices are 7,7,7,5,5,11 for c,a,k,m,s,b.
The remaining quotient is the mark. All 978 keys satisfy the bounds
and are strictly increasing. Consecutive differences from initial zero
cost 255 B using the shared streams for widths and values. Prefix sums
recover the indices by induction on the prefix. Repeated division with
remainder recovers all six digits and the flag since each digit is in
range. Outside this list the inverse need not recover any given Query.
In particular the proof must still handle colliding indices.

There are 396 unmarked keys followed by 582 marked keys. Group the
former by the quotient on division by 343. The quotient fixes b,s,m
and each group occupies one interval by sortedness. Invoke the existing
batch on its ordered list of (k,a,c). This joins 61 groups of proposals
into 11 passes. In the inner loop the addition for component i reads
only its own previous sum and the three shared factors. Induction on
the loop counter proves that concatenating two argument lists gives
concatenated proposals. The marked values are nonnegative. Store these
as variable-width little-endian fields in two streams costing 12718 B
with the same zero-width convention as ShortTables2752.

## Independent validity

Use the following interface inside Alias29.FastRows. The helper names
here are under the Slices namespace.

```lean
namespace Slices
abbrev Row := Nat × Nat
def key (i : Nat) : Query
def good (x : Row) : Bool := decide ((key x.1).compute = (x.2 : Int))
def build : Nat → List Row → Cache
theorem build_valid (n : Nat) (xs : List Row) (h : xs.all good = true) :
    (build n xs).valid
theorem three (xs : List Row)
    (a : (xs.take 8).all good = true)
    (b : ((xs.drop 8).take 8).all good = true)
    (c : (xs.drop 16).all good = true) : xs.all good = true
end Slices
def tab0 : Cache
theorem tab0ok : tab0.valid
theorem validRows : known.valid
theorem readRows (q : Query) : known.read q = q.compute
```

At an empty input return an entry at key zero with its own compute.
At fuel zero on a nonempty list or on a singleton return the first
entry. Otherwise let h be the floor of half the length and fork at
the index in position h, recursing on take h and drop h with one less
fuel. For validity induct on fuel. The empty case is reflexivity.
In a leaf the Boolean equality at the head gives exactly the valid
proposition. In a fork both halves pass by all on append and the
take/drop identity. Apply induction twice and pair the proofs.
The three-slice lemma is the same split at eight applied twice.
All three inputs are checked by decide +kernel on the original
signed Query.compute, with no trust in the streams or proposal code.

Use fuel five on each of the 41 consecutive tabs. After d splits a
sublist has length at most ceil(24/2^d), by induction using the larger
half. Thus no nontrivial sublist is truncated. The first 40 tabs have
length 24, the last has 18. The recursive index at each cut agrees
with all 937 internal pivots of 4154bdc79 by an ordered comparison.
Keep the outer 40 forks and known proof unchanged. Cache.correct
gives readRows even for an arbitrary nonmember query, since the leaf
compares the full query and falls back on a miss. An accidentally
omitted key could therefore pass readRows while losing a cache hit.
Require the separate ordered comparison before taking performance
credit.
