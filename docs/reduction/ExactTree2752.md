# Recover the exact retained-front tree from a histogram

The histogram alternative in LowBillKernel2752 only gave the
weighted-sum conclusion of rhs_eq. The original rank 3 statement
is stronger. Keep aggOK, the original group range check, AW1 and
the original downstream interface.

## Two necessary precautions

For a singleton leaf of key 1 and weight 7, the list [(0,0),(1,7)]
has the same histogram. The first add still fails. Require strictly
positive input weights. For a node with pivot 1, left leaf (1,7)
and right leaf (0,5), the list [(0,5),(1,7)] also has the same
histogram, but routes 0 to the wrong leaf. Check routing as well.

## Statement

In Uniform2752InteriorBandSieveTree use these definitions and
the following sufficient condition.

    def routes : AT → Bool
      | .leaf _ _ => true
      | .node p l r =>
          routes l && routes r &&
          l.wl.all (fun x => decide (x.1 < p)) &&
          r.wl.all (fun x => decide (p ≤ x.1))

    def mass (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum

    def hist (xs : List (Nat × Nat)) :=
      (xs.map fun x => x.2 <<< (40*x.1)).sum

    theorem run_hist (A : AT) (xs : List (Nat × Nat))
        (hr : routes A = true)
        (hp : xs.all (fun x => decide (0 < x.2)) = true)
        (hx : mass xs < 2^40) (ha : mass A.wl < 2^40)
        (he : hist xs = hist A.wl) :
        A.zero.run xs = some A

No finite key upper bound is needed. Let D k xs be the sum of
weights with first component k. For R=2^40 compute hist by adding
weight times R^key. For any k split the terms into keys below,
equal to and above k. The upper part is a multiple of R^(k+1).
The lower part vanishes at k=0, otherwise it is at most
mass xs times R^(k−1), strictly less than R^k. As D k xs<R,
division by R^k followed by remainder modulo R gives D k xs.
Thus he implies equality of D at every key.

## Structural induction

Prove the conclusion using only routing, positivity and equality
of all D. At a leaf (g,w) any input of another key k would give
D k xs positive against zero. Therefore all keys equal g and the
weight sum is w. By induction on the input with arbitrary initial
leaf weight a, running it gives the same leaf with weight a+w.
Take a=0.

At node p partition xs stably into L for keys below p and H for
the others. Every D k on L is the old D k below p and zero
otherwise. Exactly the same restriction on the target leaf list
gives the left subtree by routing. The right restriction gives
the right subtree. Positivity is inherited. Apply the induction
hypotheses separately.

To combine them prove for **arbitrary** initial subtrees l,r
that successful runs on L and H giving l',r' imply a successful
run on xs from node p l r to node p l' r'. Induct on xs
generalizing the initial subtrees. At a head below p, success of
the left run forces the first left add to be some l₁. The node
add is then some (node p l₁ r), so the induction hypothesis on
the tail applies with that initial node. The other branch changes
only the right subtree. The empty case follows by injectivity of
some. This establishes the exact tree identity, including pivots,
without running the insertion algorithm in a closed goal.

Use xsOf 1 and AW1 in run_hist and check all its hypotheses plus
the original group range condition by closed Boolean decisions.
Apply decide_eq_true to the resulting run equality for the second
conjunct of aggOK. This gives the unchanged agg1. Other columns
use the same implication.

## Data and pricing

Run python3 -I -B docs/reduction/scripts/ExactTree2752.py on
782f528e2. SHA256 of stdout
940bc7e3ebc99b49cb1429f2228f7ecf234551761446a159ada82215607e93b9.
All 18 nonempty columns passed the histogram, mass, positivity
and pivot comparisons. The parser checks the boundary keys at
each join, sufficient by induction since both sublists are sorted.
All 40945 input weights are positive, the minimum is 91.
Column one has 10902 inputs and 1558 leaves. This checks the
arithmetic preconditions only. The original group bound stays.

For rank 3 take the prior two-pass 20% of 28.07 s per pass,
less 4 s for routing and proof overhead. Reserve 8000 B for
radix extraction and 12000 B for routing, runs and integration.
Keep this separate from K2, K2R, FH and CS. Large shift traffic
and the extra traversal may erase the entire gain.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.3 W17.ET | 2 | astra-w17 | ExactTree2752 unchanged agg1, arithmetic stage 4 | 0 | +20000 | −7.228 |
