# A last payment for a recurring query

Fix h,sk and an available top pair (a separate issued launch
suffices). For any signing message m and any signing query q
whose row is present and whose first word is not 3, there is
a paid attempt x on h,sk,m with TopBank x.old and Arrived from
x.entry to x.t, such that q recurs at x.t and there is no
FailedAt of this attempt at which q still recurs. No successful
output for m is needed.

A reject state at PC 0x136c cannot have a recurring query. Its
two remaining ordinary instructions load halt mode and failure
code. Propagate recurrence through Steps. The ECALL in halt
mode has an empty query list even for failure. Hence a Cut with
a recurring query must satisfy its live alternative.

Use topAgreement and arrivedBank to enter the first scan.
By signer_recurs the signing query recurs at the initial state.
It cannot lie in startup since every startup call has no row.
Thus it recurs at the scan. At each active scan dispatch_banked
supplies a path and the skip or payment alternative. The scan
query has first word 3, so propagate recurrence past this hash
and the ordinary steps. A skip returns a Cut, hence a live scan
as just proved. In the payment case package the current Paid.
If no failed exit has recurrence we are done. Otherwise choose
such an exit and use Back.zeroRead to propagate to its retry Cut,
which again must be live. The existing arrival proofs compose
along both transitions. Induct on 2^25 minus the current scan
index, which strictly decreases in either recursive case. At
zero the active index bound is impossible.

This is a last payment relative to the query. Further attempts
may occur in the execution. Its significance is that
when the payment is decomposed neither a failure with recurrence
nor a returned offer with recurrence is possible. Thus the query
must have occurred inside a payment segment.
