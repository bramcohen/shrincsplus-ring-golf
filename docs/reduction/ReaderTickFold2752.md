# Linear tick checks and removal of the tick field

H G5.2, source 9b5586cc3, namespace InteriorFold with the opens
of Uniform2752InteriorFoldTickDefs. This concerns checkTicks and
the upper bound total. Preserve the separate first-match coverage
obligation of BandPort2752, including all zero rows.

## A list bound for first matches

~~~lean
theorem firstSum (rs : List TickRow) (s : Finset (Bool × ℕ × ℕ)) :
    (∑ c ∈ s, tOf rs c) ≤ (rs.map fun r => r.2.2.2.2).sum
~~~

Induct on rs generalizing s. At nil every summand is zero. At
r :: tail, tOf at r.key is the head tick. At a distinct c it is
tOf tail c, by reduction of List.find? and lawful equality on the
key. If r.key belongs to s, use Finset.add_sum_erase and apply
the induction hypothesis to s.erase r.key. If absent, apply the
induction hypothesis to the full set and add the nonnegative head
tick on the right. This works for duplicates, missing keys and
unused rows. Equality in general is false, for example with two
identical rows of tick one and a singleton key set.

Replace each generated sum_k_q proof by firstSum followed by
a single kernel equality on the mapped list sum. The target for
the aggregate sumTicks becomes ≤. In total use nested sum_le_sum
under the two finite sums. Split the conditional, add the same
spill in the active branch and cast the natural inequality to
rationals. Cast both sums back to the natural expression of
totalNat. The final bound is unchanged. I found no outside Lean
use of sumTicks on this source revision. Rename the new lemma
sumTicks_le so any new equality consumer is visible.

## Generate the last field by a closed formula

For the existing weight proof W k q = a / b with 0 < b, use
D = b * ((16 * 2^k.val)^q * 2^200). Keep the original order
of every list. With D > 0 set

~~~lean
abbrev RawRow := Bool × ℕ × ℕ × ℕ

def priced (a D : ℕ) (r : RawRow) : TickRow :=
  let x := r.2.2.2
  (r.1,r.2.1,r.2.2.1,x,(a*x+D-1)/D)

theorem priced_bound (a D : ℕ) (pos : 0 < D) (rs : List RawRow)
    (c : Bool × ℕ × ℕ) :
    a * xOf (rs.map (priced a D)) c ≤ tOf (rs.map (priced a D)) c * D
~~~

Induct on the raw list, or split on the common find? result.
A miss gives zero on both sides. A hit belongs to the mapped
list, so it has the indicated formula. For n = a*x, write
n+D−1 = QD + R using division by D, with R < D. It follows
that n ≤ QD. Reassociate products and invoke tick_of_nat with
the same weight lemma. There is no case enumeration or expression
search in that proof. For tables where ticks have deliberate
slack, keep the old fields and prove the same result by checking
the row inequality with List.all and applying List.mem_of_find?_eq_some
on a hit. This too is a linear certificate.

Use the new map as the body of each irreducible bands_k_q.
Since the map preserves all keys and numerators, induction over
the two parallel lists shows that the first matching numerator
is identical for every query, and find? succeeds on exactly the
same keys. Preserve the original coverage check on every selected
case. A missing row cannot pay for a positive contribution just
because priced_bound holds. Never remove an explicit zero row.
No change to previous, the mask, or the case evaluator is required.

## Reproduction and flag

I parsed all three lists and the two hexadecimal factors of
check_k_q in each Uniform2752InteriorBandTicks_q file, q=4…28.
For each of the 75 lists the keys were distinct and the sum of
stored ticks equalled its generated sum theorem's right side.
For all 9704 rows the formula above reproduced the stored tick
exactly. Nine rows have zero numerator and tick. The maximum
length was 241. One complete successful find traversal per key
would take 782892 key probes summed over the lists, by summing
n(n+1)/2. The replacement needs 9704 priced entries for the
sum and no searches for the weight theorem. Coverage checks in
other modules retain their own costs.

| Direction | Δ μG | Δ CPU s | Δ source B | Risk |
|---|---:|---:|---:|---|
| spend | 0 | −247 | −59000 | medium |

The 25 files used 547.52 H user seconds. Model half removable,
less 27 s for pricing, the common lemmas and checking. The last
fields with comma and space cost 77064 bytes in hexadecimal.
Reserve 18064 bytes for the map calls, factors and new proofs,
with no credit for deleting the old check statements. First
pilot q22 including its consumers. Measure the new cost of
unfolding the mapped list during external lookups. Use one
historical flag only, with no credit against an unrelated G5
matrix or binary alternative. For a replacement table, repeat
the tick and total comparisons first.
