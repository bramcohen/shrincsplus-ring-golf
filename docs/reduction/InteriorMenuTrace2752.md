# One first-menu rate per supported Interior trace

In History with the opens of InteriorParamFields, let a quote be any
function of the priced case and its trace. This includes taking only
the incoming flag and count at block j/4. We can realize the quote
before sampling any marker orders. The following construction uses
InteriorDrawRate2752.

```lean
variable {k : Fin 3} {q : ℕ}

def chooseQuote (hq : 0 < q) (Q : Case → Program.Trace State 11 → ℕ)
    (d : Desc k q) : ℕ :=
  if h : (descKey d).Valid k q then
    let c := (PathKey.unique h selected hq).exists.choose
    Q c (trace c d)
  else 0

def traceRate (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (Q : Case → Program.Trace State 11 → ℕ) (a : Bucket q) (r : Ticket) :=
  chooseQuote (by omega : 0 < q) Q
    (((fromTickets k q lo hi (menuAt q 0)).family.data a r).base)

theorem traceRate_eq (lo : 4 ≤ q) (hi : q ≤ 28)
    (Q : Case → Program.Trace State 11 → ℕ)
    {a : Bucket q} {r : Ticket} {x : Desc k q} {c : Case}
    (hc : c ∈ cases selected k q)
    (hm : (descKey x).Matches selected k q c)
    (nz : (drawSource k q lo hi (traceRate k q lo hi Q)).family.mass x a r ≠ 0) :
    traceRate k q lo hi Q a r = Q c (trace c x)
```

Put F equal to the family in nz and d equal to (F.data a r).base.
This d is definitionally the same base as in traceRate. Indeed the
menu only changes Recipe.length and hence g1. The raw descriptor
passed to measured is unchanged. This also proves there is no
circular dependence on the requested rate.

Obtain the event E and trace equality from support_fields nz c.
Then F.valid a r E gives validity h of descKey d. Reduce nz with
Family.mass and if_pos E. DrawData.key_of_mass now identifies
descKey x with descKey d, so hm transfers to d. For the witness in
chooseQuote use (PathKey.unique h selected hq).unique applied to its
exists.choose_spec and the pair of hc and the transferred hm.
Thus the chosen case equals c. Change the left side of the goal to
chooseQuote hq Q d, unfold it, reduce dif_pos h, rewrite the chosen
case, and use the trace equality.

The membership hc matters. Matches does not itself include membership
in the selected case list. For m = e = 0, prev is zero so InBand
holds, but cap_pos excludes e from every positive-load list.
No claim is made about zero-mass terms.
In a splitDraw slice whose nonzero terms have trace u, this lemma
identifies the actual rate with Q c u throughout those terms.
Choosing the coefficients and proving the slice price remain open.
