# Group entrants on the first four FullLow shapes

W21.66 reuses ReaderCenter2752 at 1a848a9ca on the disjoint
shapes 0 through 3, retaining the original k-first order.
Group by entrant digits (c,d) and place center digits (a,b)
inside the group. Use the same index and signed field positions.
The following names are proposed in the same namespace.

~~~lean
def entrantOK (d : ℕ) (t : KeyTree) (g : CenterGroup) : Prop :=
  ∀ e ∈ g.2.2, e.1 < 2^d ∧
    KeyTree.get d t e.1 = (e.2.1, e.2.2.1, g.1, g.2.1)

theorem entrant_correct (d k m : ℕ) (t : KeyTree) (u : IntTree)
    (gs : List CenterGroup) (ht : KeyTree.wf d t = true)
    (hg : ∀ g ∈ gs, entrantOK d t g)
    (hu : gs.foldl (centerPut d) IntTree.zero = u) :
    IntTree.eval (polyEntrant768 m) d t (scaleTreeCenter k d t u) =
      centerSum m k gs
~~~

The argument of centerSum is reversed. In the atom induction of
center_correct the addAt contribution is v · (A^k · C^m) where
A is now read from the atom and C from the group. By commutativity
and associativity this is C^m · (v · A^k). Sum the latter over
atoms, apply distributivity and then sum over groups. This gives
centerSum m k with exactly the same scatter invariant. Use
scaleTreeCenter_eval on the reconstructed tree as before.
The Boolean atom check must compare the digits in entrantOK
order. With the original k fixed, compute centerInner k for
each group once. Compare all m < 29−k to the fullLow limbs
using bounded768 and lift768 unchanged. This gives each
checkCenterRow768 directly. The outer zero-base shortcut now
requires m positive. In shape 0 the sole entrant base is zero,
so every positive m vanishes, consistent with fullLow. Retain
the m = 0 check, including k = 0. In shape 2 keep four leaves
of signed weight zero to preserve the scatter tree structure.

## Replay

Run python3 -I -B docs/reduction/scripts/ReaderEntrant2752.py.
Use the same reconstruction and limitations as ReaderCenter2752.
All 1740 rows agreed with the ungrouped signed arithmetic and
passed the total size bound. Positive m in shape 0 gave zero.

| Shape | Leaves | Entrants | Inner terms | Old outer terms | New outer terms | Body CPU s |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 325 | 1 | 9425 | 141375 | 28 | 173.01 |
| 1 | 508 | 8 | 14732 | 220980 | 3248 | 213.51 |
| 2 | 694 | 58 | 20126 | 301890 | 23548 | 258.17 |
| 3 | 1079 | 328 | 31291 | 469365 | 133168 | 310.81 |

SHA-256 in k then m order using 96(k+m+1) little-endian bytes
per result, shapes in order

~~~
b2f8b86827aa6118bf3cad36bbcf8b7d524fd1c478aff01edb95515bef401591
f20c0212a41e1fd012feaef80e20ed0ec39e7e494d3c04c59fd2b0d32c07fc07
e90e1b44702b43db76408e652269bdfd1a1cdcc9916f2c0c59f790f9d20bf096
11ddb8328566dffdd94abe51e36a3f875249750148468cf1071311987fb2769b
~~~

## Incremental price

Use the FullLowShape rows of the C sample in ProductTimes.tsv
with digest cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8.
Allow 16000 B beyond W21.65 for the reversed key check, proof
and four additional instances. Retain all four original launches.
Since these shapes are smaller and have the same 435 rows each,
scale just half of each CPU figure by the corresponding outer
term ratio. Gross saving 422.00 seconds. Reserve 72 seconds for
the new checks and integration, giving −350 CPU seconds at zero
μG. If no displacement occurs this costs 72 seconds. Do not
assume a change in isolation. Pilot both a small and a large
shape before attributing any Lean time savings.
