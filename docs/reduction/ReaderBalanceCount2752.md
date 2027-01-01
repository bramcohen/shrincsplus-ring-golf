# R.12.4 — exact balance of the installed desk proposal

Measured source at a26965a5ae, Uniform2752ReaderBalance,
ReaderProposal, ReaderSeedBid, ReaderService and ReaderFee.
The count is exact for every tape and snapshot stream, so this
part needs no P/W, row coupling or prior budget hypothesis.

Take j = padding, c = seedBid p.quote, where p uses an active
row 7 at every free key, with any target as in the fee optimum.
For v : Fin q → Snapshot and n ≤ q let E(n) count indices below
n with v i = none. Claim

    sum (ticksAt j c v) over range n + E(n) = n.

For i below n unfold ticksAt with i < q. A missing snapshot gives
silentBid 11 with k = 0. Present sign and done both give silentBid
0 with k = 1. For asks, frame and cache branches give row 0,
padding gives 6 even when cached, and the remaining branch gives
6 on Form and 7 otherwise. Each of these has k = 1 by Bid.ticks.
Thus the pointwise tick plus missing indicator is exactly one.
Sum, or use sum_range_succ inductively. In particular done is not
a saving unless the launch itself has become none.

Dropping E(n) proves PrefixBudget on the full horizon q = Q - 2,
including the first four places. Apply balance_eq and cancel the
common tick sum to get balance n = E(n). Apply choice_eq to every
index, then restrict to Suffix.idx. The guarded proposal is therefore
the actual choice for the fee and hit sums. No independent balance
on a restarted suffix is used. The argument specializes to every
initial slot, tag and grid observation by taking v to be launches
on cleanCore. In particular, changing a target without changing the
row preserves the whole balance equation.

For arbitrary proposed rows define Cj(n) as the count of proposed
row j below n **after** forced choices. Bid.ticks and the table give

    sum ticks + C11(n) = n + C12(n) + 2*C13(n).

Consequently PrefixBudget is equivalent to C12(n)+2*C13(n) ≤ C11(n)
for every prefix, and under this condition actual balance plus
C12(n)+2*C13(n) equals C11(n). A free save contributes to C11,
a cached or framed skip does not. This is a test for the proposed
stream. If it fails, act may substitute a blank and the proposed
fee and target calculations cannot be reused without recomputing.
This resolves the balance obligation for the row 7 construction.
The target selection and response obligations are independent gaps.
