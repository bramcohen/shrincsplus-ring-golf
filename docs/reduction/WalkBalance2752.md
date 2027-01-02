# Owner walk balances

## Scope and estimate

I counted emitted S2 member bodies on 80971278e9 with pack2752.py
from 5ef31bf9c4, using the same baseline as PairedLowProfileSeeds2752.
I counted inner lines of coalesced members and excluded shared section
wrappers. The measured columns below use the module name after
SignLogCap. Low includes Lower. Accounting selects names containing
Reserve, Spent, Budget, Usage, Account, Charge, Capacity, Balance,
Credit, Sum or Phi. Extended also selects Bank, Arrival, Return,
Pending and Skip. Both filters are case sensitive.

| Prefix | Shaken files | Shaken bytes | Member bytes | Accounting bytes | Extended bytes |
|---|---:|---:|---:|---:|---:|
| Child | 157 | 535767 | 386386 | 14811 | 63708 |
| Low | 120 | 340903 | 256881 | 11308 | 23784 |
| Walk | 68 | 317652 | 248794 | 15291 | 19535 |

Even deleting the entire extended selection would remove only 107027
member bytes. This is a diagnostic on the named subset. There is also
inline arithmetic in other files. The initial estimate of 177000 bytes
requires removing substantial replay material outside the selection.

## Worked balance

For a list of pending children keep its physical stack witness and
the current phase. Use the existing reserve at the stack's active
depth. For ordinary work write F(x,r) = G(x) + r, where G is the
sum of the first seven terms of WalkPhi.phi. At fixed usage x, a
transition costing n with n + r' ≤ r gives

    n + F(x,r') = G(x) + (n + r') ≤ G(x) + r.

The pair, menu and offer components of least are independent of r.
Apply spend_plain with the three component equalities and this
inequality. For a chain of steps, addition of successive inequalities
gives total ordinary work plus the final potential at most the initial
one. Induct on the chain starting with zero work for the empty chain.
For steps that change x, use their original Spend component inequalities
in the same induction. No subtraction through a truncated difference
is needed. This preserves each fee exactly.

Measured by inspecting spend_plain sites, eight transitions in
WalkEdgeRoot, WalkEdgeBack and WalkEdgeSeekTip preserve usage. The
two WalkEdgeScan transitions advance the test count and need their
existing usage proof. For example, seek to tip at a fixed depth
releases 51 − 45 = 6 cycles, seek to scan releases 51 − 36 = 15,
and back to scan releases 42 − 36 = 6. These are exact differences
from the pinned phase table. I estimate under 1000 bytes of savings
from the eight substitutions.

## Limits

The existing accounts already telescope. LowerBalance.Pays also
requires strict descent for termination. ChildHitBudget.budgetAt
subtracts spent and a per-index amount from the initial allowance.
WalkPhi.OK tracks three ticket counts in addition to ordinary work.
A list of pending children alone cannot determine the budget. For
example at fixed depth and phase the ordinary potential changes by
206 when the remaining debit count increases by one with all other
usage fields fixed. This is a statement about the formula, with no
claim that both states are reachable.

The physical SlotBanks and Heads witnesses contain pointer chains
and disjointness facts. An arithmetic inequality supplies neither.
The pilot keeps those obligations and changes only the unchanged-usage
case. A full unified replay invariant remains open. No saving from
such a replacement is included in the estimate.

## Pilot result

The bundle pilot factors the fixed-usage inequality into spend_same.
Measured by file byte counts against 2a3215ed5, EdgeBack, EdgeRoot
and EdgeSeekTip shrink by 66, 202 and 276 bytes. WalkPhi grows by 198
bytes. The net saving is 346 source bytes. I do not recommend queuing
the pilot for size alone. The unchanged imports resolve in the local
dependency plan. Kernel acceptance is unverified.
