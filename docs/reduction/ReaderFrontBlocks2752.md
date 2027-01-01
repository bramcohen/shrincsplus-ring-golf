# Retain one packed result per three rounded main walks

W21.105 is incremental to W19.19 at c6a529342. Replace the
607420 B packed sparse main arms only. Keep its extra arms
and generated mainTab. This uses the post-rounding packing
argument of W19.05 at a93aacc5b without claiming its speed
or size delta. Keep the actual twenty rates and full
width-zero guard per i.

## Check interface

Work in Uniform2752RetainedFrontMain at 3ebc95883 with
its existing opens. Let a block supply one natural witness
Z b, built from the corresponding payload. Its logical
meaning is established by one checked sum.

~~~lean
def threeAt (b : Nat) : List Nat :=
  [3*b, 3*b+1, 3*b+2]

noncomputable def mainWord (r i : Nat) : Nat :=
  let P := partialW 320 29 r caps29 i
  packR 325 (fun t => termP i P (t / 21) (t % 21)) 168

noncomputable def threeCheck (r b z : Nat) : Bool :=
  ((threeAt b).all fun i => decide (partialW 0 29 r caps29 i < 2^320)) &&
    (((threeAt b).map (mainWord r)).sum == z)

theorem mainH_three (r : Nat) (Z : Nat → Nat) (tab : List Nat)
    (hb : ∀ b < 10, threeCheck r b (Z b) = true)
    (ht : ∀ t < 168,
      fieldAt 325 ((List.range 10).map Z).sum t = tab.getD t 0)
    (h col : Nat) (hh : h < 8) (hc : col < 21) :
    mainH 29 r caps29 h col = tab.getD (21*h + col) 0
~~~

Supply ten closed threeCheck proofs per rate by kernel
decision. Keep the original mainH_tab statement and the
name mainTab so the extra part is unchanged. Generate
mainTab from the ten payload words and establish ht by
the same bounded tab comparison. Materialize only data
with eval% if needed. Neither a walk nor its correctness
proof is an external input.

## Argument

The concatenation of threeAt b over b in range 10 is range
30. This closed list identity follows by reduction. More
generally appending [3b,3b+1,3b+2] to range (3b) gives
range (3(b+1)) by three uses of the successor equation.
Thus each i < 30 has its original width-zero inequality
from hb at b = i/3. The remainder i%3 picks the correct
conjunct. The second conjunct of hb and the sum of a
concatenation give

    sum Z = sum over i < 30 of mainWord r i.

Let F i t denote the termP expression in mainWord. Use
packR_sum to rewrite the latter sum as packR 325 of the
pointwise sum of F on the same 168 indices. At each index
a nonzero branch rounds x = fieldAt 320 P u, so x < 2^320.
The denominator d = FAR·NEAR·T^i is positive. Since x ≤ xd,
x+d−1 < (x+1)d and the ceiling is at most x. Inactive
branches vanish. Each pointwise sum is therefore less than
30·2^320 < 2^325. Apply field at t = 21h+col, using the
index bound from hh and hc. The comparison ht identifies
this sum with the actual table value. No bound is needed
on a separately supplied table entry because ht compares
it directly to an extracted field.

Finally t/21 = h and t%21 = col. When min i CUT ≤ h, the
numerator index 21(h−min i CUT)+col is below 168. The
width-zero inequality and partial_field give precisely
the numerator of the reference term. The other branch is
zero in both definitions. Summing these equalities gives
mainH by 1 + min 29 33 = 30. All divisions occur before
adding. Moving a ceiling outside would already fail for
two numerators equal to one and denominator two.

## Arithmetic replay

Run python3 -I -B docs/reduction/scripts/ReaderFrontBlocks2752.py.
Take the full 168 entries per group. Write one length byte
and that many little-endian bytes per entry, including
length zero for an absent entry. Pad to a multiple of four
and use W19.19's base85 encoding. The maximum allowed byte
length in the pilot is 28. Read exactly 168 entries, sum
each value shifted by 325 times its index, and discard the
padding. The script checks the payload inverse, packed sum
and all 3360 final table entries against the historical
literals. It does not rerun partialW.

| Walks per block | Total payload B | Longest string B | Saving over W19.19 |
|---:|---:|---:|---:|
| 2 | 382925 | 4910 | 224495 |
| 3 | 273975 | 4945 | 333445 |
| 5 | 186665 | 4960 | 420755 |
| 6 | 161835 | 4960 | 445585 |
| 10 | 123970 | 4960 | 483450 |
| 15 | 110520 | 4960 | 496900 |
| 30 | 96910 | 4960 | 510510 |

Three-walk payload SHA-256 in rate and block order with LF
d1d58e47d0391ccdfd189496d1da5e71d64dc9bfc6bae107bbcfc03f467f76f8.

## Incremental sensitivity

Reserve 33445 B for the common proof, dispatch and updated
table generation. Net −300000 B after W19.19 if this
front remains. Keep the same 600 pairs of walks. The new
200 checks each demand three results before the equality.
Allow 0.25 additional combined CPU seconds per block for
packing and 20 s of proof overhead, totaling +70 s, zero
μG. The planning split at k = 0.30 is +49 s elaboration
and +21 s comparator replay, one checked kernel pass.
Take no launch or speed credit. Retained intermediate
expressions could exhaust memory. Pilot the first block
at the largest rate before adopting this price and retain
single walks if necessary.
