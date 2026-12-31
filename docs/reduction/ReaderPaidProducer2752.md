# Produce a traced receipt with its own kept bank

W21.144 transcribes the scan induction in NonceUpperMarks2752 on
57cca3ad6. The goal at one reached output is

~~~lean
theorem Reached.producePaid (a : s.Reached D w m z) :
    ∃ l : Receipt, l.At s w m (issuedKey w m z) z ∧ Traced l ∧ PaidKept l.x
~~~

Use the actual boot and arrivedBank for arrival and the initial
ScanAt. In the second component of ScanKept retain BankFrom at
the same startup state. The initial TopBank is already available.
Use keptBoot followed by startup_eq_first and first_mem for Kept,
as in initialKept. No assertion about another scan is needed.

In dispatch_banked keep both the miss equation and the concrete
history fs. Replace the ready predicate with ScanKept and use
KeptSteps.direct_exact and marked_exact on the two live skip paths.
The terminal PC argument is unchanged. For payment x use the small
projection at x.old when invoking the physical launch. Preserve
the full BankFrom x.old t in addition to FailedAt. At a lower zero
it is record.top. At owner zero it is f.topBank.move kept.

For another iteration use transitivity from the incoming bank to
x.old and then to the actual t. Move along caller_zero by of_frame.
In failure_banked use BankFrom.extend on the displayed banks and
ScanKept.reenter on the restored state. This gives a Cut at exactly
the extended history and incremented counters. live_cut now suffices
for the same induction hypothesis as in bankTracedWinner with
ScanKept and no change to Past.

On success attach PaidKept.ofScan at the same x before returning
the strengthened winner. Keep this extra conjunct through the
existing receipt construction and project it away for tracedAtTop,
tracedOf and produceReached. In Reached.paidCatalog use the new
producer directly so both sides keep their own bank until the
comparison. No other worker module needs modification.
