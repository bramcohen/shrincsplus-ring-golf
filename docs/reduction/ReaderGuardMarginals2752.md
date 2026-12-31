# W19.73 Project the guard histogram sum onto three marginals

At cae8a714ff keep the eleven histPairBlock statements in
Uniform2752FinalPGuardHistReplay. This changes the computation used
to prove each equality. It also supplies exactly the packed values
needed by W19.72.

Let the second triples (d,e,f) have weights w from multiplicity.
Their total T is 255. Write D,E,F for the three lists of coordinate
values and summed weights, omitting zero weights. Put U(x) = 2^(48x)
and H = 2^24, so atom20 x = U(x) and atom11 x = H·U(x).
For fixed (a,b,c) write gᵢ for the corresponding FastPairs function,
showing only its varying second arguments. Set

    J(e,f) = (if e = 13 then rect 11 13 0 else 0) + rect 11 e f
    G = ∑ w·U(J(e,f)).

The sum of histCombine over all second triples with weights w is

    4 ∑ w·(U(g₀) + U(g₁) + H·U(g₈))
    + 8(1+H)·U(J(b,c))·G
    + H·(48T·U(g₃)
        + 8 ∑ D(d)·U(g₁₀(d))
        + 8 ∑ E(e)·U(g₆(e))
        + ∑ F(f)·(8U(g₅(f)) + 12U(g₇(f)))).

The first sum still runs over the full second triples. In the second
term use g₂ = J(b,c)+J(e,f) by regrouping additions, then U(x+y)
= U(x)·U(y) by power addition. This factors both occurrences of g₂
without an assumption on packed carries. Compute U(J) once per
positive triple, reusing that table on the two sides. The remaining
terms use g₃ = g₄ independent of the second triple, g₉ = g₇ by
commutativity, and the indicated coordinate dependencies by direct
unfolding. Multiply the result by the first multiplicity, returning
zero on a zero first weight. Add in the existing block order.

For the marginal proof define a weighted sum on ordinary lists.

    def score (f : Nat → Nat) (xs : List (Nat × Nat)) : Nat :=
      (xs.map fun p => p.2 * f p.1).sum

    theorem score_insert (f : Nat → Nat) (x w : Nat)
        (xs : List (Nat × Nat)) :
        score f (insertWeight x w xs) = w * f x + score f xs

Here insertWeight ignores zero weights. Otherwise it walks to the
first matching key and adds w there, appending (x,w) if absent.
List induction proves the statement. In the matching case distribute
over addition. In the nonmatching case commute the new contribution
past the head. Folding insertWeight over each coordinate projection
therefore preserves the sum for every f, without requiring any order
or uniqueness hypothesis. Prove the original recursive row equal
to its list sum by induction, distribute, and apply these identities.
Check any generated marginal constants and G once against the
defining folds. Avoid evaluating the folds anew per first triple.

Run python3 -I -B docs/reduction/scripts/ReaderGuardMarginals2752.py.
The pilot reproduces all eleven histogram values and all eleven
scalar projections. D,E,F have 12,14,23 entries. Before caching the
original expression has 12·122² = 178608 weighted atom occurrences.
The proposed formula has 44652 full-pair, 8784 marginal, 122 constant
and 122 shared J evaluations, or 53680 total. These counts exclude
fold construction, arithmetic, extraction and checking the shared
tables. Reserve +12500 B for the identities and checked rewrites.
Model 0 μG and zero CPU credit pending a comparison of kernel time,
elaboration, memory and printed axioms. Compatible with W19.70–72.
