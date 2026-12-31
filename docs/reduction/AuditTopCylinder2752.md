# HT3 scan review and a direct comparison lemma

ReaderTopCylinder2752 at 49bb6e08d passes a paper review conditional
on the selected tree and saved word transport in ReaderUpperAcross2752
§§6–8 and the separate placement of the terminal replies. This review
does not assert that those dependencies have compiled.

## Which queries occur

At joinQuery 1 0 0, packHdr0 gives

    2 · 256 + 3 · 4096 + 8 · 2^28 = 2147496448 = 0x80003200.

The header has no high mask and triggers pkMerge. It fails topPacket.
Thus ScanQueries inTop would be false. For j ≥ 2 the natural subtraction
8 − log₂ j is at most seven even when it truncates. At j < 412 the
other index j − 2^(log₂ j) fits in 12 bits. This discharges both the
index and exception requirements of classify_circuit. The two nodes
give mask below four. At tips the three nodes give mask below eight,
and reducing the two header arguments modulo 4096 and 128 preserves
the entire query since wireCircuit does not use those indices in
the payload. There is no kind-2 exception for the tip.

The first pass starts with rootShapes = (shape 9 2, shape 9 3).
word_fill takes only the two child hypotheses, so its use at 1
requires no join permission. On shape f j with j ≥ 2 the recursive
calls preserve that bound and askP only occurs at j < 412. In
recovery batchDown at n+1 passes n+2 to batchNode. The latter asks
only tips at j ≥ 412. Otherwise moreB and useB keep j fixed through
all recursive branches, including retries with an empty pending list.
This proves the proposed restriction for the entire static scan.

## Direct proof on intersecting call lists

With the opens of Uniform2752AskedReads, in Uniform2752.Asked use

```lean
theorem common_calls_eval {α : Type} (h g : Hash) (A : OracleComp HashSpec α)
    (same : ∀ q ∈ calls h A, q ∈ calls g A → h q = g q) :
    calls h A = calls g A ∧ evalWithAnswerFn h A = evalWithAnswerFn g A
```

Induct on A with OracleComp.inductionOn, generalizing the agreement
premise. At pure both results are reflexive. At query_bind q k the
two lists are q cons the lists at k (h q) and k (g q) respectively.
The head is common, hence e : h q = g q. For any query in both
tails at k (h q), use cons membership in the left list and rewrite
the right tail by e before using cons membership in the right list.
Thus the induction hypothesis at h q applies. Rewrite g q back to
h q in the goal after exposing both heads and evaluations. Apply
congrArg (List.cons q) to the list equality and use the evaluation
equality directly. This proves ordered agreement with repetitions
without constructing an auxiliary hash. No assumption about the
replies at unreached branches occurs.

For A = fullPass (scanInput t), pass_in, calls_subset_footprint and
footprint_of_qall give the top cell for each common query. Applying
compatibility there proves same. The first conclusion gives equality
of the topRead tests, and same identifies their positive values.
The second gives equality of the actual pair of trees by answer_root
and the two input equations. In particular the comparison uses the
full pair before projection to public values.

## Outputs

In the saved-word induction at 4 ≤ i < 824, the parent is in
[2,412), so atTree forces an internal node. The parity of i selects
the same child on both sides. At indices 2 and 3 use atPair. For
an arbitrary row below 412, sibling_bounds at depth zero supplies
the required index. Thus both words in HT3.label agree at every
row before selecting x.p.2.2.2. The two words give a number at most
(2^64−1)(1+2^64) = 2^128−1. Launch.top.target narrows the remainder
modulo 55304 exactly.

In Top2752Leaves each chain starts with a node and performs width−1
queries. Chains 19 through 21 have width 43 and final step 41.
chainNodeOf uses 121 low bits and the 64 bits beginning at 128
reduced modulo 131. This is the value of project, below 2^129.
Passing from this computation to a particular t still needs the
reply at the actual dynamic query in each of the 412 rows. The
coverage theorem keeps this premise through its inputLeaves equality.
