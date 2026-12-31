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
