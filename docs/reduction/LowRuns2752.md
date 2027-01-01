# Low table rows from line run lengths

For the 23 linear nodes in twelve LowTables files, keep the existing
line triples. Store just the number of consecutive rows per line, in
line order. The following arithmetic reconstructs every original triple,
including its last endpoint, with no interpolation.

## Arithmetic

In namespace `Uniform2752.Reuse` the proposed specification is

```lean
theorem bill_ceil_iff (S : ℕ) (l : Line) (m T h out : ℕ)
    (hs : 0 < S) (hc : 0 < l.scale) :
    Line.bill S l m T h out = true ↔
      (l.intercept*S + l.slope*m*(T*S+h) + (l.scale*S - 1)) /
        (l.scale*S) ≤ out
```

Write D = scale · S and N for the numerator before adding D−1.
Both factors of D are positive. Euclidean division gives
⌊(N+D−1)/D⌋ ≤ out iff N+D−1 < (out+1)D iff N ≤ out·D.
Reassociate the product to obtain exactly the Boolean test in
[ReuseLines](../../src/Uniform2752ReuseLines.lean). This includes N = 0.

Take S = 2^64. At every selected node extra is zero and the list of
overheads replicates h once per line. Start with endpoint p = 0 and
zero-based line index k = 0. For a run of length u emit rows at
T = p+1 through p+u with amount the quotient above and index k.
Advance p by u and k by one. By induction after j lines the endpoint
is the sum of the first j run lengths, all prior indices are in bounds
and each emitted amount is the least natural satisfying its bill.
The next run extends this interval without gaps and uses the replicated
overhead at index j. The empty suffix emits nothing.

Minimal payment alone does not imply monotone amounts across a line
change. The replay compares the entire ordered triple list for equality,
checks positivity of every scale and run and checks the last endpoint
against n. This transfers the existing data exactly. Keep all
`Cert.checkRows` checks including monotonicity, initial S and amountCap,
as well as `checkLines`, tree and root checks. The theorem above need
not enter the submission when retaining those checks.

## Implementation and price

Try a computable list of natural triples for the lines and one shared
total function traversing zipped lines and lengths. Emit primitive
triples, then convert to Row. A trial can materialize triples via
`eval%` if direct reduction is costly. Avoid reading noncomputable
declarations in the evaluator. Preserve all published certificate names.
Test one small node and the largest node before extrapolating memory.

Run `python3 -I -B docs/reduction/scripts/LowRuns2752.py DIR` using
the [ResidualMix](ResidualMix2752.md) new ledger and pinned src files.
It checks all 58,287 rows and 650 lines across 23 tables. From 2,270,674
raw bytes remove 2,196,939 bytes of row expressions and add 2,509 bytes
for the run lists. Allow 60,000 B for code, conversions and call sites.
The 136,244 B target saves 1,831,921 B against the 1,968,165 B residual
allocation. This replaces W23.LC, improving that scenario by 647,635 B.
The 230 s trial allowance is unmeasured. No time or size credit is taken.
