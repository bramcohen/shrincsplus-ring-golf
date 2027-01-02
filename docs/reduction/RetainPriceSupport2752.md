# Finite price support for the retained-low direct rows

The variable-cap consumer compares grouped direct tariffs with
the same low total. A new supplier can also use a smaller
price validity domain. In `Uniform2752RetainPairPrices`,
`Prices.Valid` requires estimates at every natural load and
at many coordinate tuples that cannot reach the direct
consumer. The following restrictions follow from the actual
finite summations in `pairGroupedP` and `pairBillP`.

## Admitted price coordinates

In the `pairGroupedP` sum fix a sound state with
`k=s.base.lit`, `i=s.base.one`, and
`N=q-k-i`. The summation imposes

```
r ≤ N,    n ≤ r,    a ≤ i,    b ≤ r-n+a.
```

The function call uses `K=k+n`, `p=r-n+a-b`,
and `l=i-a`. With these inequalities the natural
subtractions cancel as ordinary differences, giving

```
K + b + p + l = k + r + i ≤ q.
```

The cancellation is valid also at zero and with empty
summation ranges. In `pairBillP` only the branch
`n<26 ∧ b<26` contributes. Its inner ranges give
`j≤K` and `c≤j+b`. The next call to `pairRearP`
uses a coarse tariff when `5≤K ∨ 6≤j+b`, and a fine
tariff otherwise. On the fine path the original mask
premise `m ∈ first d` still holds. This yields the
following intended Lean interface at fixed load.

```lean
def PriceCell (q K j b c p l : ℕ) : Prop :=
  j ≤ K ∧ c ≤ j+b ∧ b < 26 ∧ K+b+p+l ≤ q

def Prices.ValidAt (P : Prices) (q : ℕ) : Prop :=
  ∀ K j b c p l, PriceCell q K j b c p l →
    ((5 ≤ K ∨ 6 ≤ j+b) →
      plusC q K j b c p l ≤ P.plus q K j b c p l ∧
      emptyC q K j b c p l ≤ P.empty q K j b c p l) ∧
    ((K < 5 ∧ j+b < 6) →
      ∀ (d : Fin 4) (m v : Mask), m ∈ first d →
        response q d m v K j b c p l ≤ P.fine q d m v K j b c p l)
```

The exact intended consumer inequality is
`commonPairRow t ≤ commonPairRowP P t` from
`3 ≤ t.val+1` and `P.ValidAt (t.val+1)`.

## Soundness inside the existing evaluator

At a fixed `PriceCell`, split on the actual selection
in `pairRearP`. The coarse expression uses one empty
price and one nonempty price. Multiply their bounds
by the same nonnegative rear peak for the empty mask
and by the sum of nonnegative peaks for the other masks.
The fine expression preserves each mask separately and
uses its own price inequality. This is the existing
`pairRearC_le_P` argument with the tighter premises.

At `pairBillP`, the outer eligibility condition
`b<26`, plus `j≤K` and `c≤j+b` from the finite
ranges, provides a `PriceCell` for every call. The
front peak is nonnegative. The opposite branch is
the same zero on both sides. At `pairGroupedP`,
the conservation identity above establishes the last
`PriceCell` inequality, and all selection multipliers
and the divisor are nonnegative with a positive divisor.
Thus the pointwise bound holds at every sound
terminal window. Apply `commonPrefix_mono` using the
existing `Accounts`, then sum over the unchanged
roots and widths as in `commonPairRowC_le_P`.
Transitivity with `commonPairRow_le` closes the
desired physical direct inequality. The theorem
does not need to inspect a value of `P` at an
inadmissible coordinate, at the other tariff mode,
or outside the covered loads.

A block supplier can now prove its capped
`commonPairRowP` inequalities with load-local tables.
One still needs the actual physical dominating values
in `ValidAt` and the fee comparisons in the
variable-cap consumer. Existing `Prices.Valid`
implies this localized condition because
`j+b≤K+b+p+l≤q`. Reusing all of that old proof's data
would keep it in the dependency graph.

## Finite coordinate inventory

For fixed `K,b,j`, there are `j+b+1` choices of
`c` and `choose(q-K-b+2,2)` pairs `p,l`. Sum
over `K≤q`, `b≤min(25,q-K)`, and `j≤K).
The exact grid counts below exclude masks, widths,
tariff fields and repetitions. The last column is
a simple independent-coordinate comparison bound
with all six coordinates at most `q` and only
`j+b≤q`. It is not a count of the existing data.

| Load | Total admitted tuples | Coarse mode | Fine mode | Independent-coordinate bound |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 2,640 | 568 | 2,072 | 147,456 |
| 17 | 175,560 | 149,758 | 25,802 | 17,950,896 |
| 28 | 2,451,891 | 2,367,646 | 84,245 | 307,667,235 |

These are upper counts on certificate coordinates.
Different tuples can have the same valid price
representation and many never occur physically.
A replacement still needs support, kernel and packed
pricing on the measured root. No extra bytes are
booked and no Lean was run.
