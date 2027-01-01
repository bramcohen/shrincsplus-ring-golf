# A stopped prefix at the counted row report

## Approach

Fix one request, its leaf entry and its built heap. Use the search witness
for that heap exactly once. Keep both parts of the resulting span, including
the stopped observation and the ordered list of oracle calls. The report,
its status register and the preserved table refer to the same final state.

## Estimate

At initial credit m and zero pad, charge at most two blocks per record
and one per slot. The ordinary cost includes 14 draws at 65,536 each.
The stopped prefix instead reserves 12,244 units per slot on top of twice
the record count and the heap work. With the installed schedules the
largest search prefix costs less than 17 billion fuel units. The script
checks the three bounds and adds the builder allowance separately.

## Proof

Apply the initialisation lemma at the built state. The loop consumes the
remaining record and work budgets. Compose its span with initialisation,
weaken using the credit equalities, then transport its report over the
preserved frame. Concatenating an incoming stopped prefix appends the
search calls in order. This retains the caller's prefix and its actual
length even when the outcome is a miss. The caller supplies the incoming
prefix, the layer-specific search witness and any subsequent dispatch.
No relation between two different hashes follows from this construction.

## Lean

SignLogOfferSpan2752 provides counted_span and extend_span in
Alias29.U2752.SignerLog.Scan.Offers. The check script is
scripts/SignLogOfferSpan2752.py.
