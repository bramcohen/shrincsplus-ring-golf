# Rebuild packed scalar continuations with short choice lists

W21.77 replaces the 279182 B of word literals in ScalarWords2752
at ca401d022. Keep the packing, the five cuts, all checks, the
width splice and RadiusRebuild2752. Each generated word is a
candidate value. Its use still requires all the original scalar
and radius proofs. No generator correctness oracle is needed.

## Specification

In Uniform2754.ChainDetailed.Product use ScalarV2 at 1430b5574.

~~~lean
def restrictedMax (f : ℕ → ℕ) (ws : List ℕ) : ℕ :=
  ws.foldr (fun w z => max (f w) z) 0

theorem choice_exact (N : ℕ) (f : ℕ → ℕ) (ws : List ℕ)
    (legal : ∀ w ∈ ws, w ≤ N)
    (hits : ∀ w ≤ N, f w ≠ 0 → ∃ v ∈ ws, f w ≤ f v) :
    restrictedMax f ws = maxOverW f N

def envelopeValue (L : Uniform2754.Small.Packed.Low)
    (u b q k : ℕ) (T : ℕ → ℕ) (ws : List ℕ) : ℕ :=
  let n := q-k
  let d := Uniform2754.Small.Packed.den u b
  let D := yCommonDen u b q k * (111*d)^n
  let X := Uniform2754.Small.Packed.totalN (fun i =>
    restrictedMax (fun w => rowDotInt L u b q k w i) ws * T i) (q+1)
  (X + D - 1) / D
~~~

By induction on ws, the fold is ≤ C iff each selected value
is ≤ C. By induction on N, maxOverW is ≤ C iff all values at
w ≤ N are ≤ C. Apply each equivalence with C the other side.
Use legal forward and hits backward, treating a zero value
by nonnegativity. This proves choice_exact even for the empty
list when the entire column is zero.

For each q,u,b,k set n=q−k. For each i ≤ q with positive
maximum select the least maximizing w in 0…n. Union over i.
This single list satisfies both hypotheses for every column.
The maximum is taken separately in each column before the
final dot with T. Selecting only the winner of the scalar
bill can change the stored continuation. For example columns
(2,0) and (0,2) over two choices with T=(1,1) give 4 for
the envelope and only 2 for either common choice.

## Evaluation order

For each block pack a mask per k of width n+1 at offset
k(2q+3−k)/2, the sum of previous widths. Bit w indicates
membership. Start width 16 at block 11 with the first four
entries of its original seed and 2^244 thereafter. For each
descending block compute envelopeValue against the last row
and retain the result for the next iteration. Start width 32
at the corresponding width-16 row 5 and generate just 4…0.
Pack each resulting row at its maximum bit length with minimum
one as in ScalarWords. Materialize all rows of a cell once
using eval% in the table module before any radius bank.
Preserve the old zero defaults. The generated values must be
rechecked as before, including seed domination and root bounds.

Compute each triangle of yInt only once per k and retain its
nonpadding portion i ≤ k+m. For shape zero use m=0 alone
because fullLow vanishes at positive m on this domain. For
each selected w obtain all weights by starting at polynomial
1 and multiplying w times by 100d+400dX, then n−w times
by 111d+111pX with p = Packed.num u b. A multiplication by
a+cX maps coefficient j to a times the old coefficient j
plus c times its predecessor, using zero outside either end.
Expanding the two binomials gives selPairInt at powers i,j,
hence selWeightInt at i+j after summation. This includes b=0
with d=u−1. Accumulate the weighted triangle columns to get
rowDotInt, take pointwise maxima and finish the dot and ceiling
once. Use these operations for generating data only. Avoid
evaluating the nested specification inside each output column.

## Replay and incremental price

Run python3 -I -B docs/reduction/scripts/ReaderEnvelope2752.py.
The script reconstructs the choices and checks each restricted
maximum against the complete column. It regenerates all 5336
entries from the preceding generated rows and compares every
one with 6263f64d0. The 298 packed records reproduce the
ScalarWords digest e6447ad48cbec1ad303d3ca41ff55cdc9406e519c614d30a760a502abfaa9d00.
Mask and generated value digest in script order
6c8b4f08d27ab0f8ae8431d2aa3aae99e4f86c05b02948d4811bfc7d1c461250.

For list lengths 0 through 5 the row counts are respectively
66, 978, 1881, 1999, 365 and 47. This uses 12432 trials out
of 57405. The masks occupy 15014 B in hex including prefixes,
the four seed entries per width-16 cell 4693 B. Reserve
39475 B for generation, separators and wiring. Net −220000 B
over ScalarWords, 0 μG. Retain its existing pilot allowance.

At 25 microseconds for each of 754697 triangle entries,
5 for each of 2136701 trial products and 109474 final terms,
and 3 per coefficient in 1230259 polynomial updates, extra
generation costs 33.789077 CPU seconds. Allow +50 CPU seconds
including list operations and packing. No credit for removed
parsing or fewer checks. This assumes one evaluation per cell,
shared triangles and no replay of the candidate generator in
the verification kernel. Measure table size, peak memory and
reevaluation on the largest cell before adopting the change.
