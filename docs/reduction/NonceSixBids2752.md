# Six priced bids suffice on every snapshot (R.12.3–5 support)

Specialize ReaderDeskCases2752 to the actual table in
Uniform2752FinalPExtMeterRates. The maximizing row u is 9. The exact
fee order is 8 < 10 < 2 < 1 < 9 on the five rows with cap m.
This follows by rational comparison using 2^64 mod 131 = 65,
m = (2^64 + 66)/(131 * 2^185) and ceiling = m/(1 - 24m).
The Lean check needs only weak inequalities. Map 0 and 6 to 7,
1,2,8,9,10 to 9 and 3,4,5 to 4. Keep 7,11,12,13. On all 14
indices the resulting row has equal k, weakly larger fee and weakly
larger physicalCap. Check by exact rational arithmetic, including
128070 * 131 ≤ 2^24 for row 5. Activate the bid and keep its target.
By validity this also dominates an inactive bid. By FitsRow the
original cardinality bound remains true on the new row.

Write Improves a b for equal ticks, fee(a) ≤ fee(b), identical
targets and both bids fitting. At a desk replace bid pointwise by
this transformation, keeping panel fields fixed. Priced on the old
quote supplies the fit proof after unpacking every history. The new
quote is priced and its seedBid improves the old one everywhere,
since Form always forces the identical silentBid 6. Identical
silentBid rows fit by FitsRow.empty.

For arbitrary proposals related pointwise, proposed is related at
every snapshot. Split on the snapshot and the query tests, keeping
silentBid 11 on absence, 0 on frame, cached, done and sign, and 6
on padding. The actual act at a given balance is guarded (proposed ...)
when its k fits in balance + 1 and blank 0 otherwise. For the latter
case, all forced rows have k ≤ 1, so only a free query can be
rejected. Equal k makes both affordability decisions identical.
In the affordable branch Bid.guard and the two fits give identical
marks, while rates retain the fee comparison and k equality. In
the rejected branch both actual choices are blank 0.

For balance j c v x d n compare the two proposals on the same
snapshot stream v, labels and tape. At n = 0 both balances are 0.
Through n < q, state_next updates by balance + 1 minus actual k,
so induction using the actual choice equality of k suffices. Hence
at every i : Fin q, traceChoices has the same marks and no smaller
fees on the new proposal. This also gives the sum inequality and
the same disjunction of marks on any common finite subset of indices.
Independently the proposed tick counts agree pointwise, so PrefixBudget
is equivalent in the two directions. No prefix budget is needed to
compare actual balances. All results concern equal streams and fixed
responses. To use them for an installed path one must identify that
stream and supply feasible original bids or construct the six-row
assignment directly.
