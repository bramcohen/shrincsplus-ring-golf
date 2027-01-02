# Price of H-pad with the stronger survival lemma

Use HeavyExtension2752. Keep all sweep rows. Use separate endpoint
sets for First plus Middle and for Final. All widths share each set.
For q in 29..45 let r be the first retained endpoint at least q.
Use the same physical dates and unrestricted keepAll as in g6r7's
proposal. The old failure allowance is already included in the
unrestricted early bound.

## Weighted transport

Write w(q) = W k q at the fixed width u, p = u/(u-1),
z = 8u/(8u-1), and d = r-q. All weights here are positive.
For First plus Middle use the sum over widths of

    w(q)/w(r) * (p^d firstPrice(k,r)
        + z^d (midPrice(k,r) + w(r) middleSpill(k,r))).

The row at r must first be converted into an unrestricted probability
bound. Apply the extension lemma d times at fixed date, sum over
dates, multiply by w(q), then use the endpoint prices. This includes
the actual formula from LargePortSpill once at the endpoint instead
of charging the entire 21242 to every omitted load. Preserve the
credits at width 32 and load 29 only for the price of that endpoint.

For Final use w(q)/w(r) times z^d times the sum of dateCap(k,r,j)
for 36 ≤ j < 44. Apply HeavyFinalEval2752.checkLoad_sound only at
the selected endpoints, as opposed to reusing final_of_loads, whose
hypothesis checks every load. First and Middle likewise need an
endpoint-only assembly. The original fixed all-load fields cannot
be recovered by this argument.

## Exact schedules

For either family let C(q,r) be the sum over widths above. Minimize
the charge for the prefix through r with c endpoints by taking the
minimum of the previous cost through l-1 with c-1 endpoints plus
sum of C(q,r) over l ≤ q ≤ r. Start at load 28 with cost zero and
no endpoints. Each solution has exactly one final interval, so the
recurrence is exhaustive for this transport rule. Sum the two
families, round up once and add the sweep cap 5284316.

scripts/HeavyExtensionPrice2752.py uses rational arithmetic on the
existing LargeOriginalCaps, LargeDateCaps, middleSpill and pooled
weights. Results at F=1250, J=2135.5 use JointReceiptFrontier2752.

| First/Middle endpoints | Final endpoints | D ticks | simultaneous L cap |
|---:|---:|---:|---:|
| 17 | 17 | 518498808 | 1445.9 |
| 10 | 17 | 609093949 | 1359.5 |
| 10 | 6 | 625560779 | 1343.8 |
| 11 | 5 | 611160586 | 1357.5 |
| 12 | 4 | 628347604 | 1341.1 |

For 10 endpoints omit exactly 33,35,37,39,41,43,44. This is the
same S1b subset as g6r7, measured here at 1068838 raw bytes across
the fourteen named files at 5e5a8d2f5. Nine endpoints with Final
unchanged cost 667910578 ticks, over budget. With six Final endpoints
retain 29,30,32,34,39,45. This reduces 408 date checks to 144,
saving eleven load checks. The three Final slab files together
are only 4102 raw bytes and the common evaluator remains. Dropping
Final endpoints buys potential kernel time with little direct size
value. Prefer the 10 and 17 option for size unless check cost binds.

These figures are conditional on the physical extension and dispatch
proofs. They do not certify packed deletions. No extra S1b credit over
g6r7 and no price increase at the outer security statement.
