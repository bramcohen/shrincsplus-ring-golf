# Refined walk numerator replay

This checks 69 numerical inputs to the retained bill. The source is
[Uniform2754WorkerThreeWalkBill2752.py](scripts/Uniform2754WorkerThreeWalkBill2752.py)
and its [C++ evaluator](scripts/Uniform2754WorkerThreeWalkBill2752.cpp)
at main `9b5586cc3`. The result is a direct computation. It does not
establish the physical comparison or a Lean validation of the evaluator.

## Coverage and reproduction

Run the Python script with assertions enabled and `--all` to regenerate
the inputs, compare every output and check the conversions. A restart
can use `--load q` for any individual load. An invocation without flags
only checks the conversions.

```sh
python3 -I -B docs/reduction/scripts/Uniform2754WorkerThreeWalkBill2752.py --all
```

The completed replay covers loads 6 through 24 and separate invocations
for 25 through 28. At each load q the script writes HighWalk.output to
a temporary file, rewinds it, runs the compiled evaluator and checks
the ordered triple against UPPER[q] before printing the replay marker.
The 23 markers occur once each in increasing order. Each comparison
covers widths 16, 32 and 64. The temporary inputs are not retained.

For a compact check on the input generation and comparisons, retain
only lines beginning with `degree `, `numerators `, `positive parts `
or `replayed `, taking those four lines per load in that order. The
SHA256 of the 92 ASCII lines with LF including the last terminator is
`de7fd26ae65e91f8dcde94ec8831ba52ea044b3c49c45fda6e9c5ce78f5fb1fa`.

## Integer conversion

For the pair (m,e) and weight a/b with b positive, put
L = UNIT · a · m · 2^e and R = 2^192 · deck(u,1,q) · b.
The conversion checks (c−1)R < L ≤ cR for each billed integer c.
Thus c is the exact ceiling of L/R. The sum of three ceilings is
at least the ceiling of the sum. Its excess is an integer strictly
below three because each rounding error is less than one.

The width ceilings total 113,464,697,411. Pooling within each load
would give 113,464,697,387. Use the former, with no pooling credit.
Adding 1,382,519,568 paid units gives **114,847,216,979**.
The conversion script's rows SHA256 is
`26205fd74659aa4628e6cdf0f57ab5f51c3f9fe7927094eccf62c2ff272d3878`.
