# CERT.8.1 and CERT.8.3 termination projections

Source inspection at `392d49252324b179ae3e5e49eb9ccc72cdf3564f`.
The two required termination inequalities follow from closed
producers at this revision. No VM or axiom result is claimed.

## CERT.8.1 key generation

The recorded `Top2752KeygenTieFull.total_2752` concludes that an
output key exists. The cycle bound uses `Keygen.Local.run` from
the very same evaluated path. In namespace `Alias29.U2752.KeygenTie`,
fix h and sk and instantiate `path_of_tie_at (tie sk) rfl (tie_hm sk)`.
Its run at `tie_fits sk` and h has fifth conjunction component
`cycles ≤ (budgetOf (tie sk)).bound`. Transitivity with
`tie_fits sk` supplies the strict goal. The corresponding closed
expression is

```lean
fun h sk =>
  lt_of_le_of_lt
    ((path_of_tie_at (tie sk) rfl (tie_hm sk)).run (tie_fits sk) h).2.2.2.2
    (tie_fits sk)
```

The literal `total_2752` only projects the output. For a checklist
row that names an existing exact theorem, use the termination
projection of `Keygen.total_and_terminates` with the common tie
budget, or name a closed specialization with the displayed type.
The audit verdict on the closed source path is **SOUND**.

As an independent integer check, with `retry_numbers` the budget
is at most
`130*(380723+59570+1000000+3)+12+37602250+4*2027799506+4*14000000000+104+1`.
This equals 64,336,038,871, which is 4,383,437,865 below
the 68,719,476,736 cycle limit. This is an upper bound from
the source constants, not a measured run time.

## CERT.8.3 verification

Apply `Alias29.U2752.Verifier.LayerBudget.limits_proved` in
`VerifierLimits2752` to `Keygen.Image2752.image` and `SignerLog.image`.
The result's submission is the definition of `images2752`
at this revision. The fourth component `.2.2.2` is exactly
`∀ h x, (evalWithAnswerFn h (images2752.run .verify x)).cycles < CYCLE_LIMIT`.
This is the same universal path as CERT.4 through CERT.6,
including rejected and arbitrary verification inputs.
The bound is 502,029 cycles, strictly below the limit.
The audit verdict is **SOUND**. Both checklist premise lists
can remain empty for the closed specializations.

Certified value and Lean source deltas are zero.
