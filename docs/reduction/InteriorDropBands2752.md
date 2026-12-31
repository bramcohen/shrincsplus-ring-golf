# Trade an interior split for its terminal cap

This is an alternative to the binary profile at 6.2 in
[LowBillTrades](LowBillTrades2752.md). Keep the strict kernel
and make a subset of the active plan digits zero. By the menu
definition that digit has just one cap, q. The option changes
the charge of that group as well as the enumeration of cases.

## Pair arithmetic

Index a group by width u, load q, date j and triple bit. Its
original contribution X is the sum over the installed caps in
order with predecessor reset to zero. Its new contribution Y
is the single endpoint q with predecessor zero. Use
[InteriorStrictPairs](InteriorStrictPairs2752.md) for both.
In particular the endpoint-q program is reusable in the two
calls at fixed group. The change of predecessor still requires
a new value call.

For a pair start with the **unrounded** original result P.
For each changed group add Y−X at that pair, using signed
integers. Groups partition the original sum, and no other
group reads their predecessor. Hence the resulting P' is
nonnegative and gives precisely the changed plan's sum.
If W is the installed pair weight use

    S = sum over pairs ceil(W P' / (u^q · 2^200)),
    J = 3752528 + ceil(257 S / 256).

The spill occurs once. The revised proof must replace the
old cs75 caps and the old plan digest. The pair inequalities
are at the **new** rounded values. It would be invalid to
keep using the old cs75 proof without checking each new result.

All changed groups keep the endpoint q which was already in
the plan. No added sieve endpoint or rate menu is required.
At the changing date the unique interval is now (0,q].
All other dates retain their own intervals. In particular
the history proof must use the new predecessor in the terminal
guard. Positivity of the varying-source comparison and the
same per-case 257/256 handoff give the displayed sufficient
charge once its physical premises are instantiated for this
plan.

## Selection rule

Rank each candidate group by W(Y−X)/(u^q · 2^200 · g),
ascending, breaking ties by the group tuple, where

    g = (number of removed cases) · (9 visited + 2 mix)

uses the [dense work model](LowBillDimensions2752.md) for a
case at that date and triple bit. Try each group once. Keep
it exactly when the updated J fits the proposed total.
This is a feasible greedy construction. It makes no assertion
of optimality. No date with only one original band is considered.
The ranking omits matrix generation, sparse zero removal and
reuse of equal entries.

## Replay

Use separate temporary output files strict and changes.

    python3 -I -B docs/reduction/scripts/InteriorStrictPairs2752.py > "$strict"
    python3 -I -B docs/reduction/scripts/InteriorDropBands2752.py > "$changes"
    python3 -I -B docs/reduction/scripts/InteriorDropBands2752.py --price "$strict" "$changes"

The first digest appears in InteriorStrictPairs. The second
and third stdout digests with LF are respectively

    46691d1d64e74ad7f3134f98fb2845e0309baa4ec7d8a67e1cb8f022a0aa90a8
    63a2dd7235fde4ad56e0b2d6b2b9b853543b19fa56af50b3f8d23d711304c565

The search starts at 2232948933 ticks with the strict
ceilings. Budgets in the first column are additional μG
above 2135.5. The final field of each result line is the
digest of the new ASCII digit stream in frozen.groups order.


| extra | cases removed | dense products removed | J ticks | estimated seconds saved |
|---:|---:|---:|---:|---:|
| 0 | 23 | 1365260 | 2239225186 | 13.7 |
| 1 | 27 | 1533428 | 2240242548 | 15.3 |
| 5 | 40 | 2155852 | 2244398091 | 21.6 |
| 10 | 54 | 2813016 | 2249583864 | 28.1 |
| 20 | 82 | 3921470 | 2260078236 | 39.2 |
| 50 | 138 | 6237962 | 2291415024 | 62.4 |
| 100 | 204 | 8820234 | 2343829015 | 88.2 |
| 200 | 284 | 11932682 | 2447956196 | 119.3 |
| 290 | 335 | 13859768 | 2543146339 | 138.6 |

All 2725 nontrivial groups were tested. At 5 μs twice per
product the first option saves around 14 seconds, leaving
8862 ticks at the working cap. Charge zero source savings
for a digit change in a fixed-size stream. Use this option
only if updating the plan and pair targets is cheap. Even
the last option saves under 140 seconds in this model and
exceeds the weaker 2530580843-tick endpoint, so it requires
a direct revised balance. The numbers do not establish a
complete checking-time fit. The new proof obligations and
these estimates are alternatives to the installed census,
with no change to the source plan in this experiment.
