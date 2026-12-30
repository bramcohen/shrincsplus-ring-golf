# Making room for orientation at a lower root

## Approach and estimate

Follow the instruction account in Uniform2754WorkerThreeLogCap2752.
Allow 56 ordinary cycles at each search suspension for orientation.
Keep the same overall callback price 206 per remaining offer plus
65536 per unused draw. A continuing undrawn refusal fits in 140
ordinary cycles, leaving ten spare after orientation. A terminal
callback may use the last draw allowance. This account concerns
the FixedSegment termination path.

## Return and loop proof

At a continuing refusal the result is zero and the remaining count
is nonzero, by again_zero, the two debit equations and Again.more.
There is a prefix of 24 ordinary steps costing 24 cycles. Use
the common restore window of length 13, take the untaken branch
at 35 in the capped code, execute the status instruction at 36,
then use the remaining count test of length two and ports of
length seven. Transfer each unchanged window with Walk.shorter.
The untaken branch has the same successor despite the altered
offset. For an observed ordinary return of at most 25 steps,
subtract the shorter of this prefix and the observed return from
the longer. Costs are nonnegative and the one extra step costs
at most four. Thus the actual return costs at most 28 even
without an endpoint comparison.

Use priced_enter at 39, the undrawn body at 73 and the return
at 28. For a drawn continuation, or any terminal callback,
39 + 12179 + 61 fits in 150 + 65536. A plain miss or exhausted
exit fits by the five-step bound. Each continuation has one
fewer offer. Again_bonus equates the previous draw reserve to
the new reserve plus the current bonus. At a terminal callback
pad is still below 14, leaving at least 65536. Induct on the
number of offers with the same non-offer ledger. At a search
cut allow d + rest ≤ o + 56 and c + left ≤ b. The extra 56
is consumed even on the last span and cannot be reused. The
sum of search and callback therefore fits the original budget.

## Proof cost

Keep the old return and search lemmas unchanged. Use case splits
on the three layers only to check the short code windows. Use
symbolic natural subtraction for the common prefix and linear
arithmetic for the budget. Keep trace and instruction claims
out of the fixed-hash induction.

## Supplying a counted row

Use built to pay the entry instructions and builder residual.
Initialize the search only on the actual leaf pair and First
returned by begin_search. Include the 40 plus setupCost charge
in work. The initial credit is positive and the pad zero, so
the fixed loop applies. The two identities of ceilings give
the search prices. Compose preservation across the builder,
setup and all suspensions before projecting to a Report and
Tables. The final FixedSegment uses Eq t, so reverse the
orientation of the last equality when binding. Apply accounting
once per layer. This reduces CountedSupply to an oriented search
invariant and its initial bounds. No assumption about any
unreachable caller is needed.
