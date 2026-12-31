# Rebuilding the radius bank from scalar continuations

At 6263f64d0, replace SS3 in the 33 surviving Product cells. Spend
0 μG. Cut the literal rawRad sections (2568924 bytes), charge the
full S2 radius allowance of 1406363 bytes against them and reserve
128000 bytes for glue, moved tables and reports. This gives 1034561
bytes beyond S2, or **174561 incremental bytes** beyond the SS3
target of 860000. High risk. Carry forward the SS3 pilot ceiling
of +400 s without crediting any old radius decision time.

## Construction

Work in Uniform2754.ChainDetailed.Product with CellCommon open.
Keep the actual fullLow of FullLowDefs and the exact continuation T
from ProductScalar cuts. For each cell use this raw function.

```lean
def rawFromT (L : Uniform2754.Small.Packed.Low) (q u : ℕ)
    (T : ℕ → ℕ → ℕ) (b k m : ℕ) : ℕ :=
  if b < 11 ∧ k ≤ min 8 q ∧ m ≤ q-k then
    Uniform2754.Small.Packed.rounded
      (L (Uniform2754.Small.Packed.shape u b) k m)
      (T (b+1)) (k+m) (fullDenom u b k m)
  else 0

theorem natBuildGet (f : ℕ → ℕ) (d base stride i : ℕ) (hi : i < 2^d) :
    (NatBank.build f d base stride).get i = f (base + stride*i)

theorem radiiGenerated (L : Uniform2754.Small.Packed.Low) (q u : ℕ)
    (T : ℕ → ℕ → ℕ) (rad : ℕ → ℕ → ℕ → ℕ)
    (same : ∀ b < 11, ∀ k ≤ min 8 q, ∀ m ≤ q-k,
      rad b k m = rawFromT L q u T b k m) :
    checkCellRadii L q u T rad = true
```

For natBuildGet induct on d generalizing base, stride and i. At
zero i must be zero. Otherwise write i = 2j + e with j = i/2 and
e = i%2. Then j < 2^d for predecessor depth d. Both branches use
stride 2·stride and base shifted by e·stride. Apply induction and
distribute to obtain exactly the stated address.

Keep radLeaf and rad unchanged, e.g. Cell26_16Defs. Assemble
radBank_eq from the sixteen depth-eight residue trees as in
Cell26_16StepG. Each subtree must still be checked against build
at its own residue with stride 16. Four outer bit levels process
the low bits first. For any tested triple, q ≤ 28 implies m < 32,
and k ≤ 8, b ≤ 10. Thus the address (9b+k)32+m is below 3168
and hence below 4096. The outer guard succeeds. Rewrite by
radBank_eq, use natBuildGet at depth 12 and divide by 32 and
then 9. The two quotient-remainder identities recover m, k and b,
proving same. For radiiGenerated apply List.all_eq_true three
times. List.mem_range gives exactly the three bounds after
Nat.lt_succ_iff. Rewrite by same and the positive branch of
rawFromT. Apply natLeBool_iff and reflexivity of ≤. This replaces
the separate exhaustive decide proof for the radii. Every seed,
backward step, root, offer and contract obligation remains.

Make T available before the cell definitions. For 26_16 reuse the
table-only file. For 9_16 and similar cases split out only the
valT definition from Cuts2752. Importing all of Cuts here would
create a cycle. The data flow is FullLowDefs and T, then the bank,
then the StepG and scalar checks. The proof above holds for arbitrary
T. Its validity as a continuation comes from the separate checks.

## Independent feasibility check

Run `python3 -I -B docs/reduction/scripts/RadiusRebuild2752.py SRC626`
from the repository. The script parses both branch conventions of
the balanced T tree, checks all in-range coordinates against the
leaf order, regenerates unmarked survivor coefficients a using
CandidateProductRows and compares the entire nonzero dictionary.
For n = k+m and alphabet r the numerator is

    sum over i = 0..n of a[i] T[b+1,i] 12321^(n-i) 10000^i

and the denominator is r (16r)^k (32768r)^m 10000^n. The ceiling
is unchanged by multiplying both by the positive common factor
(32768r)^(q-n) 10000^(q-n), as in the padded scalar calculation.
For shape zero with positive m, fullLow is identically zero, so
these addresses need no dot product in the replay.

All 44216 nonzero entries match over 45477 products of vectors
(574515 summands). Sorted output digest in script iteration order
is e439c63cdf341f46fa2790412724f2c03e00b5c47df7b64b50f5c25a9b6d3dfb.
This checks feasibility only. Kernel equality of each generated
subtree to build and the downstream certificates are essential.
At two passes the pilot allowance corresponds to about 348 μs per
summand including overhead. Measure generation, kernel checking,
export and replay before adopting the cut.

SRC626 is the src directory at 6263f64d0.
