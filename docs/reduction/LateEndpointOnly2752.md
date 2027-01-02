# Late padding without a separate direct proof below seven

This refines LateWholePad2752. Allow the first block to start at 3
but require every endpoint m ≥ 7. The physical proof is unchanged,
because the bound on the event whole and the class partition have no
lower cutoff of 7. The first bound now transports even the cells at
3 through 6 to a larger checked endpoint. The existing below-three
zero argument and the separate pooled incomplete proof are still
needed. This avoids the low direct premise of Six.weightedDirect.

## Exact direct interface for one cell

In the context of LateDirectLoadRead, fix k : Fin 3 and i : Fin 28,
with n = i.val + 1, u = Event.width k and N = Six.numerator k i.
The local implication needed at a retained endpoint is

    Numeric.Lookup.Valid (Twin.prices Bank.Run.Shared.rates) →
    7 ≤ n → Load n u N →
    acrossDates direct k i ≤ (Six.ticks k i : ℚ).

Use the following pointwise composition to avoid a universal premise.

1. Apply cell to i.isLt, widthOK k and the Load witness. This gives
   T and a Cell at exactly the indicated parameters.
2. Build T.Sound as in Six.high from book_ordered, book_free,
   book_zero, the invoice fields at positive indices and pages.
   The invoice at zero supplies PageBelow at the opening. Apply
   Tape.opening_le with the validity proof, width and load bounds,
   these two proofs and the root field. Its result is the desired
   result inequality at this cell only.
3. Obtain shared_agrees from Direct.agrees for this width. Apply
   directPrices.invoices_ok at u,n and rewrite canonical_eq as in
   direct_high. Apply Ordered.Census.satDirect to that agreement,
   the invoice fact and the result inequality. Compose with
   Six.amounts k i using 7 ≤ n.

This is the pointwise content of the universal wrappers. In
particular a call to LateDirectChecked.verified would reintroduce
all 22 loads. For projected terms use the one-cell payment procedure
in LateWholePad2752. A mask on the final sum after constructing an
all-load certificate would not yield the deletion.

## Size and arithmetic

At 696ed294df50 group the five files LateDirectFrames, Charges,
Dates, State and Ready with each numeric suffix from 7 through 28.
Use their full Git blob sizes in the recurrence instead of just
Frames. The script scripts/LateEndpointOnly2752.py keeps the
nondominated pairs of ticks and retained bytes. It uses the same
endpoint payments and 512/511 transport as LateWholePad2752.

At D=624509691, F=1136, J=2135.5 and L=1440 retain exactly
9,12,14,15,17,19,20,22,24,26,28. Charge 1500900504 ticks including
the unchanged incomplete supplier, leaving 9048936 ticks. The first
endpoint covers loads 3..9. The omitted 55 files total 876585 raw
bytes after RS-08. This inventory includes the omitted frames for
this schedule. It replaces the earlier frame-only objective.

With F=1250 and the joint receipt split at the same D and J, retain
11,13,15,16,17,18,19,20,22,24,26,28. Charge 1407343550 ticks and
omit 765485 raw bytes. Both cases require the tight joint provider
and leave the outer price unchanged. No extra credit is taken for
low direct, projection or incomplete modules. An actual cut depends
on all consumers, the surviving lookup validity proof and the new
per-endpoint dispatch. The main kernel work is the original endpoint
checks on three widths plus 78 scalar reratings. No elapsed time or
incremental packed saving is claimed.
