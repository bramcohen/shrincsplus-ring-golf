# Front prefix merge by a 231-bit menu

At q = 29 the [stream](FrontStream2752.md) has only 231 distinct
triples (m,g,c) after applying mandatory. In order of path lengths
2,3,4,5 their counts are 2,14,52,163. The same dictionary works
for all twenty retained rates, deletion counts and columns. The
following intermediate representation permits independent processing
of each first arc even when the [prefixes overlap](FrontSlice2752.md).

## Statement

In Uniform2752FrontBuckets with the sieve reference namespaces open,

```lean
abbrev TermKey := Nat × Nat × Int

def menuBits (code : TermKey → Nat) : List TermKey → Nat
  | [] => 0
  | x :: xs => 2^(code x) ||| menuBits code xs

def unpack (decode : Nat → TermKey) (n mask : Nat) : List TermKey :=
  ((List.range n).filter fun j => mask.testBit j).map decode

theorem menuBits_bit (code : TermKey → Nat) (xs : List TermKey) (j : Nat) :
    (menuBits code xs).testBit j = true ↔ ∃ x ∈ xs, code x = j

theorem merged_max (code : TermKey → Nat) (decode : Nat → TermKey)
    (n : Nat) (xs ys : List TermKey)
    (ok : ∀ x ∈ xs ++ ys, code x < n ∧ decode (code x) = x)
    (q r i l : Nat) :
    (mxOf q r i (unpack decode n (menuBits code xs ||| menuBits code ys))).getD l 0 =
      (mxOf q r i (xs ++ ys)).getD l 0
```

For menuBits_bit induct on xs. The new power of two has a single
set bit at code x, and OR gives disjunction. Likewise induction on
the left list and associativity of OR prove that coding append gives
the OR of the two masks. For unpack after coding, any output originates
at a set bit j, so it is decode (code x) for an input x, hence x.
Conversely code x lies in range n by ok and the corresponding bit is
set. Apply mxOf_congr. In particular a code collision is excluded
only on encountered triples. An out-of-range or misdecoded entry must
fail the check. Global injectivity on infinitely many triples is
neither assumed nor possible for a fixed 231-bit dictionary.

## Consumption

Emit one partial mask per full key per prefix. Combine masks by OR
only between identical full keys. Then aggregate fee times multiplicity
once per key by (number deleted, mask, column). This leaves 2,938
distinct pairs (number deleted, mask) and 7,949 nonzero weights over
columns, with at most 31 bits per weight in the replay. Distinct keys
contribute additively even when their masks coincide. Preserve the
division after summation by deletion count. No rounding changes and
0 additional μG. This is a representation of the same stream, so
there is no additional source credit on top of FrontStream.

## Weight replay

Run `python3 -I -B docs/reduction/scripts/FrontMask2752.py`. The
24 first-arc parts yield 109,725 partial keys and 84,457 distinct
keys. Exactly 9,929 keys span multiple prefixes, with up to 15
prefixes for a key. After union the entire weight map equals the
one from RetainedFrontSieve2752.agg, after canonicalizing menu order.
This comparison includes all columns.

For a size check the script serializes each triple as a two-byte word
with 3 bits of m, 6 of g and 7 of c+32. Each (i, mask) occupies
30 bytes. Each sparse weight takes six bytes for its 12-bit menu
address, 5-bit column and 31-bit value. All words are little-endian.
The 136,296 binary bytes have SHA256
`3e6b688d6a2585751d17f50fc8449b4e96ac19082e07938295872ded820d8f46`.
This excludes source encoding, the checker and the proof of provenance.
It is not a verified submission size.

## When to finalize a key

There is no need to carry all 84,457 masks across all 24 steps.
Read first arcs j in increasing order. Let due be the first surviving
arc clipped at 23, with default 23 if the rest is empty. A deletion
record from prefix j has j ≤ due. In the reference chains recursion
the guard ok requires the next index to be at least last1 and passes
that index plus one to the child. Hence every member of the tail
is strictly greater than the head. Filtering cannot introduce any
smaller index. The range j ≤ 23 follows separately from chunk_big.

In Uniform2752FrontBuckets, opening the reference and ShortRef namespaces,

```lean
def due (rest : List Nat) : Nat := min 23 (rest.headD 23)

theorem chain_lower (d last prior : Nat) (zero : Bool) (p : List Nat)
    (hp : p ∈ chains d last prior zero) : ∀ x ∈ p, last ≤ x

theorem prefix_due (j : Nat) (p : List Nat) (hj : j ≤ 23)
    (hp : j :: p ∈ shortSets) (r : List Nat × List Nat × Nat)
    (hr : r ∈ deleteRef (j :: p)) : j ≤ due r.1
```

Prove chain_lower by induction on d, extracting the chosen index from
flatMap, then handling the head by ok and the tail by transitivity.
For prefix_due extract the first chosen index from chains MAXM to
apply chain_lower on the tail. Apply List.mem_filter to the head
of the remainder when nonempty.

After processing prefix j, finalize every key with due j. Inductively,
unfinalized masks are the OR of all contributions read so far. New
records extend these by OR, and every key removed now has its complete
mask by prefix_due. No later step can reopen it. At step 23 nothing
remains. In the replay 81,076 partial keys are due immediately. Across
all columns there are at most 22,489 pending keys before finalization
and 9,798 afterwards. Within one column the corresponding maxima are
13,222 and 3,640. The script checks that every finalized value agrees
with the global union. These are counts of live keys. The independent
oracle and replay bookkeeping are excluded, and no kernel RSS estimate
is inferred.
