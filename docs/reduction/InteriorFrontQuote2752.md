# From trace to the first mixing rate

Use the History namespace at 9c25b7459, with Bands, InteriorFoldRecur
and Uniform2752InteriorBandFirstTerms open. The quote is determined
by the same rate rows as firstTerms. Supply the rows as a function
of Case at the fixed pair. These are the rates before any rounding
up to a grid endpoint.

```lean
def rowFront (R : Uniform2752InteriorBandRates.Rates) (f : Fin 8) : Front :=
  let p := R.front.getD f.val (0,0)
  ⟨p.1,p.2⟩

def frontLimit (k : Fin 3) (c : Case) :=
  c.2.1 + if k = 0 ∧ c.2.2 / 4 = 0 then 2 else 0

def frontQuote (k : Fin 3) (R : Case → Uniform2752InteriorBandRates.Rates)
    (c : Case) (u : Program.Trace State 11) : ℕ :=
  if h : c.2.2 / 4 < 12 then
    let s := vert u.1 u.2 ⟨c.2.2 / 4,h⟩
    (rowFront (R c) s.2.1).rate s.2.2.1.val (frontLimit k c)
  else 0

theorem frontQuote_trace {k : Fin 3} {q : ℕ}
    (R : Case → Uniform2752InteriorBandRates.Rates)
    {c : Case} (x : Desc k q) (date : c.2.2 = x.date.val) :
    let b : Fin 12 := ⟨x.date.val / 4, by omega⟩
    frontQuote k R c (trace c x) =
      (rowFront (R c) (flag x b.val)).rate (x.blockCenters b).val (frontLimit k c)

theorem front_allowance (p : Front) (n cap : ℕ) :
    p.early ≤ p.rate n cap + n ∧ p.late ≤ p.rate n cap + (n-cap)
```

For the trace equation use x.date.isLt and date to discharge the
branch test. Identify the two Fin indices by Fin.ext and date.
The last two projections of trace_vertex give the required
rewrites. For the allowance use Nat.sub_le_iff_le_add on the two
inequalities into max in Front.rate. At every physical first date
b ≤ 6, so the conditional in frontLimit is exactly extra k at b
in Fin 9. All non-first blocks are irrelevant to this rate.

To use the equation, take Q = frontQuote k R in traceRate_eq. The
date equality follows from Matches. This identifies the rate passed
to menuExact with the rate in mixAt for the actual incoming count.
For a collapsed final mixing row the bound must cover this count
within its interval. Substituting the representative count before
applying Front.rate would require a separate domination argument.
The allowance proves only arithmetic. Physical exclusion of n and
n-cap labels and the construction of the rate rows remain separate.
