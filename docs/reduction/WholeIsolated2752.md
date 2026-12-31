# Six compulsory singletons exclude every listed WPT schedule

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WPI | 2 high | astra-w20 | WholePrune2752.py isolated | 0 | 0 | 0 credit |

For the five fixed WholePrune schedules even flat C56 exceeds
ten hours, however the unplaced work is distributed **inside
the existing bundles**. The issue is transitive dependence.
This strengthens the volume bound for these schedules only.
Repartitioning, adding independent jobs or changing proofs
requires recomputation.

## Certificate

Number the bundles as in WholePrune2752. Define the ancestors
of i to be the union over direct parents j of j and its ancestors.
Every j is smaller than i. By induction this gives precisely
the vertices with a nonempty path to i, since the last edge of
any path comes from a direct parent. Two jobs with such a path
cannot overlap. Call a job isolated when each distinct job
either has a path in one direction or exceeds 20 GiB in
combination with it. This is the empty partner case of PairIdle2752
at 6888cf1e5. Every unit of isolated work requires an idle worker.
Isolated jobs themselves cannot overlap, so these charges add.

The first four singletons of WholeLimit cost 4693.92 s.
FullLowShape4 and FullLowShape5 cost 677.17 and 545.98 body
seconds. In each row every memory-compatible partner of either
shape is in the indicated range and is a descendant. In
particular the apparent small jobs at the end cannot run early.
Use the same script and inputs as WholePrune2752. The shape
lines check cardinality, minimum index and descendant count.

| Plan | Six bundle indices | Compatible indices for each shape | All isolated | Wall lower s |
|---|---|---|---:|---:|
| WPT670 | 176 198 203 228 230 231 | 664–669 | 12 | 36437 |
| WPT675 | 173 201 204 230 233 234 | 668–674 | 30 | 36460 |
| WPT683 | 176 205 206 229 236 237 | 676–682 | 39 | 36498 |
| WPT699 | 180 208 210 235 241 242 | 692–698 | 40 | 36573 |
| WPT710 | 183 213 216 241 244 245 | 704–709 | 45 | 36625 |

The lower bounds use only six witnesses and round down.
Their idle charge is 4693.92 + 677.17 + 545.98 + 18.80 =
5935.87 s. Total work is 60640.995204 + 9.40 times launches.
An additional job admitted as a partner would change the
certificate. At 670 launches at least 874.865204 seconds
of the six-way idle charge must be recovered or eliminated.
Adding launches costs another 9.40 each.

The precise scalar implication in microseconds is

~~~lean
theorem six_exclusion (n wall idle : Nat)
    (count : 670 ≤ n) (forced : 5935870000 ≤ idle)
    (account : 60640995204 + 9400000 * n + idle ≤ 2 * wall) :
    36000000000 < wall
~~~

Substitute the two lower bounds in account. The left side
is at least 72874865204, enough by linear arithmetic.
