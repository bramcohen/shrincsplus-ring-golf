# Late direct replay on RT-14b

This is the executable test for [LateLeastFrame2752](LateLeastFrame2752.md)
at 23bac364036feb0ddd7edc2f722462835f25f7e6. The target is the installed
integers themselves. This is stricter than checking an aggregate budget.

## Inputs and substitutions

Keep the directory, map, levels and masks. Decode old payments only to
extract presence or compare results. Each experiment uses the installed
input to its own layer. Equality of the output digits on the entire
domain read by the next experiment allows substitution without any
monotonicity assumption. No materialized generated tables need be shared
between the experiments.

* For each date use the 23-bit level decoder and the original degree
  predicate. The scalar recurrence consumes one tick, summing four
  child values with the idle, fresh, joins and select coefficients.
  The children respectively keep the indices, increase r, increase a
  or increase d. A suffix with no ticks returns the decoded level if
  the degree survives. At dates 40 through 43 the zero shortcut at
  a+r>4 is checked on all in-range leaves. These indices never decrease.
  A pooled word uses the minimum positive bit length less 15 for its
  base and upward rounding to 14 significant bits. Check the whole
  integer including its base. This removes even the need to store
  264 bases in the previous estimate.
* Decode the terminal rate rows and use the old mass bound from total
  degree nine onward. Evaluate the bivariate coefficients below the
  limit and the symmetric upper coefficients thereafter. For detail
  entries convert each directory bit to a trit of value zero or two
  before passing the state to the historical evaluator. Add all four
  dates before dividing upwards by 2^(38n−151). Use the least code
  dominating the quotient. Store one plus this code for present detail
  cells, including zero prices. Leave absent cells zero.
* Regenerate frames backwards. At each page store only keys in its
  original support. A full lookup lifts first and uses the marker on
  a miss. A short lookup lifts first and pays one step against the
  next full lookup on a miss. The clipping limit in that step is
  the marker. For stored keys use the successor threshold instead.
  The two channel sums are evaluated separately with clipping only
  on the low channel of the combined part. See the carry bound in
  LateLeastFrame2752. Use the original denominator, both upward
  roundings and the additive twelve. For each positive target v
  check decode(c−1) < v ≤ decode(c) and compare c to the old code.
  At the opening use the full first page, then sum the binomially
  weighted payments with their original rounding.

## Observations

Across loads 7 through 28 the 264 terminal words, 26466 pooled
charges and 92022 present detail charges matched. All 302318
nonzero frame codes matched. Every one of the 66 opening sums was
equal to its installed numerator. This leaves zero change in direct
ticks and zero new security cost. It does not release per-row slack.

Run each script under docs/reduction/scripts with python3 -I -B,
no arguments and assertions enabled. SHA-256 of stdout follows.

| Script | Digest |
|---|---|
| LateLeastBills2752.py | 4fcbc5719f03cfe1d76f731e2168f6855b51a01a358809fe2dae41e8196c4603 |
| LateLeastReplay2752.py | 4579f4be396d83db3d562dcf179a1f3627a17943509592d7bed22fb31790aa20 |

These two tests start from the installed rate bank. A separate bank
replay must cover both headers and payloads before claiming that
layer as well. No Lean declaration, kernel check, production runtime
or incremental packed byte measurement is supplied here. Use the
existing whole-route cost scenarios without adding another saving.
