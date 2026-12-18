# From physical route prices to grouped rows

Import `Uniform2754ChainHistoryGroupCounted`. Namespace `Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group`. All bounds use rational arithmetic. They concern one block and one continuation lane at a time.

1. `partition` and `assemble` partition the profile by the selected free, W and H subsets and recover the three binomials.
2. `scaleBill` factors out the prefix and cohort charges. Free arrivals cost `4096*startRate u b` times the normalized fee. A single W with no other arrivals retains the slot-zero enhancement. A single H retains the complete four-slot spike. For other arrivals the charge is two for W or four for H. Quiet routes cost one.
3. `exchange` transports the entire weighted rank sum by a permutation matching the six input counts and the selected counts. Its only continuation condition is `Symm G`. In particular, all owners use the same fixed continuation before reducing the contribution of an H to one of four profiles via `oneProfile`.
4. `diagonalEq` changes from free count a and W count q to t=a+q and q, independently of the H count l. `groupedStep` takes the resulting table of charges, a nonnegative symmetric continuation and representative checks into the physical `Step`. `toRows` is the corresponding single-lane inequality. Large and small rows both participate in this sum.
5. `compressedCover` reduces the representative checks to one ordinary row per (t,l), plus the W-only singleton if reachable. It uses `mergeLocal` to identify normalized free and W rows, including their quiet shifts. The resulting W count is still determined by actual H entrants.

6. `subtotalSlim` drops blocked active choices by their zero weight, proves the uniqueness of the quiet choice, and cancels the quiet rank multiplicity exactly. `rosterCard` gives k+t+l active labels. The reduced sum retains the prefix restrictions in `choices u b` and the exact denominator for active ranks.
7. `destination` recovers the six output counts. The next W count is H−l, while the next free count is free+W−t. For a count-based table, `countedSymm` proves the required permutation law. Use `rowRepresentative` with four upper bounds on `activeRow` to construct a representative, then `compressedCover` and `toRows` or `groupedStep` to apply those bounds.

All 14 modules passed the 11 GiB guard. The maximum resident set was 5.876 GiB. Successful checks took 128.26 seconds in total on this machine with dependency artifacts present. Source hashes and timings are in `Uniform2754ChainHistoryGroupMetrics.jsonl`.

The remaining numbers are input assumptions. A caller must prove the representative row estimates (including any overflow bounds), the aggregate comparison against its table, and the symmetry and nonnegativity of the continuation. Neither a numerical test nor equality of the projected budget is assumed in these modules.
