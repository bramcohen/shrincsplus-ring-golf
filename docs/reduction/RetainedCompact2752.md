# Compact directed comparison at width 32 and load 29

## Approach

Use the 200-bit directed outputs of [RetainedContact §9](RetainedContact2752.md)
with the extra endpoint from [RetainedRows §3](RetainedRows2752.md).
Cancel the common part of each pair **before** comparing against the row
target. All amounts in one band share a denominator and one positive
weight. This leaves just one extremal pair per band for the weighted test.
Individual action bounds still have to refer to the correct date, branch
and endpoint.

The endpoints in order are 1, 2, 3, 4, 5, 8, 13, 20 and 33. Use 0 before
the first. Early uses dates 0 through 25 and middle uses 26 through 35.
At each date include the ordinary branch and include the triple branch
exactly when the date is at least 4. Hence there are 432 early and 180
middle indices. The old pair for (3,5] is absent. For (4,5] take both
actions at tariff 5, including the lower action at 4. For (3,4] use
tariff 4 for both. In particular the two actions at 4 cannot be cancelled
against one another by an appeal to equal endpoints.

## Estimate and replay

Run from the repository root with assertions enabled.

```sh
python3 -I -B docs/reduction/scripts/RetainedCompact2752.py
```

The default run recomputes the actions. For an existing replay, pass the
JSON lines output of [RetainedQuoteReplay2752.py](scripts/RetainedQuoteReplay2752.py)
as the sole argument. This shortcut checks the aggregate arithmetic and
index coverage only. The full check uses the middle guard increments
before the two directed recurrences. For the early band alone include
`spillS 32 29` once. The intervals below are reported in millionths of a
tick and are used only for display.

| Band | Lower | Upper | Ceiling in ticks | Target in ticks |
| --- | ---: | ---: | ---: | ---: |
| Early | 46833662779534 | 46833662779535 | 46833663 | 46833664 |
| Middle | 1367698588435 | 1367698588436 | 1367699 | 1367699 |

## Domination proof

Write D = 32²⁹ · 2²⁰⁰ = 2³⁴⁵. For each supported index i write Hᵢ and
Lᵢ for the upper and lower integer numerators after the initial binomial
dot product. At endpoint 1 use Lᵢ = 0. Keep the pair intact through this
dot product. The replay checks Hᵢ ≥ Lᵢ. Put dᵢ = Hᵢ − Lᵢ in the natural
numbers. Equivalently a directed pair acts on a nonnegative test weight
w by w(Hᵢ − Lᵢ), so removing min(Hᵢ,Lᵢ) from both coordinates preserves
every such test. No independence between coordinates is required.

For any subfamily A and any costs cᵢ satisfying D cᵢ ≤ dᵢ, we have

    D ∑_{i ∈ A} cᵢ ≤ ∑_{i ∈ A} dᵢ ≤ ∑_i dᵢ = M.

The second step holds by nonnegativity. More generally it suffices to
assign each index a disjoint set of certificate entries covering its
cost. Summing the assignments counts each entry at most once. Empty or
unused entries cannot increase the left side. This also gives a sharp
extremum for the box of allowed costs, attained by taking the whole
family and cᵢ = dᵢ / D. After cancellation the unique maximal amount
is represented by (M,0). Only the following two values of M enter the
weighted checks.

```text
early   2441705539318890247746159630383647297212445482521294362156038788067666722
middle  71434555563282319697802806870632298239448760810333626871599754099399665
```

With W = W(1,29) in the zero-based width index, S the applicable spill
and T the target, compare M with D(T/W − S) by cross multiplication.
Positivity of W and D gives W(∑ cᵢ + S) ≤ T. For early this succeeds
even at T − 1 and fails at T − 2. For middle it fails at T − 1.
These are exact rational comparisons. No extra rounding of a cost,
partial sum, spill or weight is used.

## Size and proof boundary

The two reference lists of exact differences in endpoint, date, branch order take
40,824 bytes as compact decimal JSON including all delimiters, under
0.04 MiB. Their integer payload alone takes 16,870 bytes with each
integer stored in the minimum number of whole bytes. Even allowing 64
extra bytes per entry for explicit indices and Lean punctuation keeps the
data below 81,000 bytes, well under 32 MiB. The reference lists take 54,112 bytes as Lean text. The
[directed intervals](RetainedIntervals2752.md) give the larger
integer differences now used in `Uniform2752RetainedConcrete.lean`.
They preserve both whole tick ceilings.

The domination argument proves the budget given the inequalities for
the individual directed costs. It does not turn the Python recurrence
into a Lean proof of those inequalities. The physical cap used to cover
ticket fibers is a separate input. In particular the signed difference
of two actions has no assumed monotonicity in the tariff.
