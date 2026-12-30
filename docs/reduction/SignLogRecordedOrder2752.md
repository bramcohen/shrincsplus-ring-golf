# Ordered payments of a returned scan

Work in Alias29.U2752.SignerLog.CapIssue.Recorded. This supplies the
list in the order used by Uniform2752.Reader.PM.payments, including
every charged failure and the final success. It needs only the equation
for an active positive-fuel step, so it can be used independently of the
other branch's scan tables. Put

```lean
abbrev PaymentList := Nat → Nat → Nat → History Place → List Place

def PaymentStep (z : MachineState) (h : Hash) (tag : Mark) (V : VisitProgram)
    (B : PaymentList) : Prop :=
  ∀ n i j fs, LogCap.Active i j →
    B (n+1) i j fs =
      match selectPhys tag fs (answer z h i) with
      | none => B n (i+1) j fs
      | some q =>
        q :: match evalWithAnswerFn h (V (saltAt z h i) (answer z h i) q) with
          | .inr _ => []
          | .inl f => B n (i+1) (j+1) ((q,f)::fs)

theorem Trace.account (trace : Trace z h tag V i j fs)
    (step : PaymentStep z h tag V B) (live : LogCap.Active i j) (fuel : Nat) :
    B (i+fuel) 0 0 [] = (fs.map Prod.fst).reverse ++ B fuel i j fs
```

Induct on trace with arbitrary remaining fuel. At start there are
no recorded payments. At either successor, the previous state was
active since the counters increased weakly and the second activity
bound has nonnegative coefficients. Use fuel + 1 for the induction
hypothesis, and unfold the resulting last term with step. A skip
changes only the index. A retry adds q at the front of the remaining
list. Moving q onto the end of the already paid prefix matches precisely
the reversal of the new history. No ordering commutation is needed.

A selected successful scan gives Active i j by ScanKept and hence
i < 2^25. Use fuel = (2^25 - (i+1)) + 1. Its sum with i is 2^25.
The last step selects p and returns success, so the residual list is
exactly [p]. Therefore

```lean
B (2^25) 0 0 [] = (fs.map Prod.fst).reverse ++ [p]
```

Its length is j+1 ≤ 15 by ScanAt.length and activity. The selected
place cannot occur in the prefix, since selectPhys_some forbids
exclusion and every stage address relation is reflexive. Indeed the
whole list has no repetitions by Trace.separated. Each earlier place
is paired with its precise raw pick index by Ledger.first, and
Ledger.firstSelected gives the analogous property for p.

To instantiate the premise on the nonce branch use z = tailEntry sk m,
V = visit sk m and B = Uniform2752.Reader.PM.payments sk m h tag.
The premise is the successor equation there after if_pos on activity.
Given the returned top pair, signPayments reduces to B at initial fuel
and counters. For signing bytes, selectedOfResult supplies this top
pair and the SelectionAt needed above. No claim is made for a run
that returns no bytes.
