# Paired callback credit

A 12265 instruction estimate on each of 1150000 offers cannot fit
the physical allowance. Use two reads at each call site.

    credit s = 138 * slots s + 12127 * (14 - pad s)

Assume pad s < 14. Ready.more gives 1 ≤ slots s. The called path
always costs at most 12265, so even a terminal selection or refused
call fits credit s. For a non-draw use the stronger after_hash bound
73, hence 40 + 73 + 25 = 138. Keep this implication in goodBody and
goodTotal. The 17-instruction refusal path fits the same upper bound
on the suffix.

Use a resume witness carrying status s a = 0. In the no-draw case
Done.pad gives the same pad and Done.debit decreases slots exactly
once by the nonzero count. In the drawn case a screened answer
contradicts zero status. A non-screened drawn answer returning zero
must have new pad below 14. Done.pad then gives pad t = pad s + 1
with no wrap since pad s < 14. Thus in both cases

    j + credit t ≤ credit s,   slots t + 1 = slots s,   pad t < 14.

The bound 12127 is the exact difference 12265 - 138. Equal pads
and counts imply equal credits, but no equality of instruction
lengths is needed. On paired resume, Done.pad and Done.debit also
give equality of the next pads and counts using the equal query
and target. The terminal cases use no further credit after the
callback. Keep the cost of packing or reaching the retry cut in a
separate allowance.

For the traversal let the two remaining budgets at a callback be
L + credit s and R + credit u. Assume L,R ≥ 84845. If both callbacks
return to retry, reserve four instructions on each side and compose
with their offer frames. If both select, apply the supplied read
proofs to get Typed and reserve 84845. On paired resume use the
continuation at L + credit t and R + credit v, prepending the actual
paths by pairBudget.prepend with the inequalities just proved. The
continuation has a strictly smaller slots argument. The other
instructions of the search must be charged separately to L and R.
At 1150000 slots and pad zero the callback credit is 158869778.
