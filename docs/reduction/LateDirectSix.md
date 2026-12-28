# Pooling continuations from degree six

## Approach

For each noninitial continuation use the [middle calculation](LateDirectMiddle.md)
at degrees 6 through 10. This leaves only degrees 0 through 5 in the
detailed triangle. Keep the [uniform terminal mass](LateDirectUniformMass.md)
and the [rounded invoices](LateDirectInvoiceCache.md). Use the same
[raising operation](LateDirectTags.md) with threshold 5 through load
10, 6 at loads 11 through 13 and 7 thereafter. The age-two increase
is allowed up to block 7 throughout.

The scalar check here is for the total weighted charge. It uses the
existing low-load allowances and takes the ceiling after converting
each new high-load opening numerator to ticks. It does not establish
the separate high-load targets of the earlier table.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_six.py`.
The [check](scripts/late_direct_six.py) evaluates all 66 high-load
openings. The combined charge is 706,801,117 ticks. Adding the
16,334,585 low-load ticks gives 723,135,702, leaving 474,051 within
the direct allowance. Together with 89,609,654 for projected and
384,789,314 for incomplete the sum is 1,197,534,670, leaving
2,036,274 ticks at the 2,752-byte target.
The replay visits 492,755 fine states. The shared directory has
5,379 keys. The estimated page payload is 1,747,355 hex digits,
with a further 583,658 for invoices, before Lean source overhead.

## Math for the proof

In a noninitial block the test for increasing age requires j ≤ 5.
Hence every degree j ≥ 6 resets the age. If s < j, raising the
new first tag to 2 bounds both possible tag classes. If s = j the
first cohort is empty. For such an age-one state its next degree
is at least j, so the following transition also resets and never
reads that tag. The age-one invoice ignores the tag as well. Thus
zero suffices for this empty cohort. The old binomial column
comparison then applies starting at j = 6.

For the scalar step use the common direct fee formula with each of
the new numerators and check the 66 rational inequalities separately
from the recurrence. Sum those bounds and the original small-load
allowances before comparing to 723,609,753. The scalar check alone
does not establish the recurrence.

## Lean

Regenerate the scalar module from the repository root with
`python3 -I -B docs/reduction/scripts/late_direct_six_fees.py > src/LateDirectSixFees.lean`.
The companion `LateDirectSixBound` uses the earlier low-load premise
unchanged. Its high-load premise uses `Six.numerator`.
