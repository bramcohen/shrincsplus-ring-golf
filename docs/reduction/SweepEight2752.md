# Eight sweep brackets with a common predecessor

Audit of 3.1.1.5 at bramcohen/w2-heavy-retained
`af03faba05a079265e086eca4058e761332cdea9`.
Source suffixes below refer to Uniform2752LargeSweep files on that
branch. The destination uses RetainedRows2752 §2 at 7804c3cce7.

## A mixed schedule drops a trace

The preceding definition in the Schedule
file uses endpoints true true. Its value at 5 is **4**. If just
the outer sum drops 4 then a trace of eleven exits (4,0,…,0)
is lost. At 5 its upper comparison succeeds but it has no exit
strictly above 4. It exceeds every smaller remaining endpoint and
fails the crossing test at every larger one. This is a counterexample
on traces, independent of whether that trace has positive physical
mass. In particular the literal equality preceding 5 = 3 is false
for the donor definition.

## Replacement and physical comparison

Use the namespace and opens of Products. Keep the donor intact.
Here and below these are paper statements.

~~~lean
def pred8 (e : ℕ) : ℕ :=
  ((MiddleBand.endpoints true false).filter (· < e)).sup id

theorem bracket8 {e m : ℕ} (he : e ∈ MiddleBand.endpoints true false) :
    MiddleBand.bracket (MiddleBand.endpoints true false) m e ↔
      m ≤ e ∧ (e = 1 ∨ pred8 e < m)

theorem peak8 {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)
    {e : ℕ} (he : e ∈ MiddleBand.endpoints true false) :
    MiddleBand.atPeak k true false e a r ↔
      MiddleBand.sweepAllowed (MiddleBand.physical k q) a r ∧
      accepts (pred8 e) e (decide (e = 1)) (encode k a r).2
~~~

By Uniform2752MarkedExits.endpoints the optional union is empty
and the last entry is 29. The finite suprema are

| e | 1 | 2 | 3 | 5 | 8 | 13 | 20 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| pred8 e | 0 | 1 | 2 | 3 | 5 | 8 | 13 | 20 |

The first filtered set is empty. For every later column the preceding
entry belongs to the filter and bounds all its elements. Apply
MiddleBand.bracket_iff with this entry and commute the inequalities.
For 1 every endpoint is at least 1, so the least-cover condition
follows from m ≤ 1 alone. Requiring a positive exit here would
incorrectly discard the all-zero trace.

Unfold atPeak. On either side obtain sweepAllowed first, then use
Encoding.encode_exact. For the first nine entries the encoded exits
equal the adjusted values with the given survivors. The final two
are zero. Thus for every natural cap c, all eleven exits are ≤ c iff
the physical peak is ≤ c, by MiddleBand.peak_le. Negating that
equivalence at pred8 e converts strict crossing to an existential
witness in the trace. Apply bracket8 and the definition of accepts
in Gate. This proves both directions with the retained hypothesis
kept explicitly. Off the retained set encode may reduce modulo 30.

## Directed comparison at the same endpoints

~~~lean
def Schedule.directed8 (s : Schedule) (k : Fin 3) (q e : ℕ) : ℚ :=
  quote (startMass k q) (s.terminal e)
    ((s.blocks e).map (splitBlock (pred8 e) e)) (decide (e = 1))

theorem sweep8 (k : Fin 3) (q : ℕ) (s : Schedule)
    (cap : ∀ e ∈ MiddleBand.endpoints true false, ∀ h : History,
      accepts (pred8 e) e (decide (e = 1)) h.2 →
      prob q (fun a r =>
        (Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
          encode k a r = h) ≤
        startMass k q h.1 * productMass (s.terminal e) (s.block e) h.1 h.2)
    (budget : W k q * (MiddleBand.sweepCharge k q +
      ∑ e ∈ MiddleBand.endpoints true false, s.directed8 k q e) ≤ sweepTicks k q) :
    W k q * (MiddleBand.sweepCharge k q + prob q (fun a r =>
      Event.regular k a r ∧ MiddleBand.sweepAllowed (MiddleBand.physical k q) a r))
      ≤ sweepTicks k q
~~~

Apply MiddleBand.partition k true false to the regular event.
For each e use fiber_sum with encode. Bound each fiber by its
startMass times traceMass at p = pred8 e and initial paid flag
decide (e = 1). By trace_gate this follows from cap when accepted.
Otherwise peak8 makes the fiber empty and both sides are zero.
Sum over the initial index and trace by Fintype.sum_prod_type,
pull out the initial mass and use trace_sum as in Fibers.price_sum,
with p substituted throughout. The result is a sum of walk values.
Apply walk_le at p, e and that same flag using startMass_nonneg.

Indeed the upper path filter requires every exit ≤ e. Except at 1
subtract the paths with every exit ≤ p. The smaller filter implies
the larger because p ≤ e. The remainder is exactly accepts, and
both filters must use the terminal and blocks priced at **e**.
At 1 there is no subtraction. This explains why simply summing
the old directed costs for 4 and 5 would require a separate price
comparison. Finally sum the bounds, add sweepCharge once and use
W_nonneg and budget. Neither the numeric budget nor the product
cap is supplied by this implication. They remain separate checks.
