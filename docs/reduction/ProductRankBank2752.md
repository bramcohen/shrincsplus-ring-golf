# Reusing rank checkpoints as proposed edges

Use the existing twenty-one PSK scans to propose the edge rows.
These are the executable scans in the data suppliers, before
materializing the final checks. At each (shape,m) use the last
entry, take the two basis arrays and filter the shifted one with
the same shfFinishD m 0 0 rule as in RankCertKStore. Feed these
bases at index k into the optRows expression of
[ProductEdges](ProductEdges2752.md) and use makeEdge. Exclude
shape zero with positive m, k+m>8, and positive roles when the
shape is below four or m is zero. The twenty-one cases exhaust
shapes 0,1,2,4,5 and 0≤m≤4 under these restrictions.

A proposed edge need not be trusted. Use the original materialization
of the subbanks, now from the proposed lists. Treat the resulting
bank as arbitrary data. Apply the exit filter **after** materialization,
so the support proof is independent of executable code. Do not
assert that execution itself proves equality to the intended inputs.
For any bank B the following statements suffice. Use the opens in
ProductEdges and open Uniform2752ProductEdges.

```lean
def limit (B : EdgeBank) (i : Nat) :=
  (B.get i).filter fun e => decide (e.a+e.b ≤ i/5%9 + i%5)

def checked (B : EdgeBank) := EdgeBank.build (limit B) 10 0 1

theorem exit_ok (B : EdgeBank) (sh role k m : Nat)
    (hr : role < 3) (hk : k ≤ 8) (hm : m ≤ 4)
    (e : CompactEdge) (he : e ∈ (checked B).get (groupIdx sh role k m)) :
    e.a+e.b ≤ k+m

theorem edge_ok (B : EdgeBank) (q j : Nat) (s : Mix.State) (t l w sh role : Nat)
    (parent : Supported q j s) (step : j < 11)
    (fresh : l ≤ s.h) (cap : s.k+s.x+s.y+s.h+t ≤ min q 9)
    (live : s.k+t+l ≤ 8) (small : t+l ≤ 4)
    (hw : endpoint q j s t l w) (hr : role < 3)
    (e : CompactEdge) (he : e ∈ (checked B).get (groupIdx sh role s.k (t+l))) :
    Supported q (j+1) (nextStateKXY s.k s.x s.y (t+l) w e)
```

Expand checked. Use read_bank, the index bound 675, and recovery
of k,m as in edge_exit. The filter gives the claimed inequality
on the actual stored edge. Apply projected with this inequality
and reassociate k+(t+l) for edge_ok.

For the separate price comparison retain the existing theorem
RankCert.fullSlicesHold and its 21 suppliers. In every supplier
the same sharedEBank is now checked B. The kernel checks each
corner scan, the signed integer bounds, row decoding, slot range,
edge uniqueness and all required cumulative inequalities. In
particular an empty proposed list on a decode failure cannot
establish checkOneGroup when decoding fails, nor can a missing
required exit pass find?. Apply rankStepHoldsNarrow_of_slices
to conclude RankStepHoldsNarrow sharedEBank. An unchanged cell
consumer uses this exact same bank in offersOf.

This route reuses the existing proof of the physical rank comparison.
It replaces the stored bank source and needs revalidation of all
slice roots on that supplier. The generic support result does not
by itself establish the price comparison or successful evaluation.
