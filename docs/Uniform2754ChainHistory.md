# Ordinary histories and slot prices

The namespace is `Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory`.
Imports `Uniform2754ChainHistoryEnvelope` and `Uniform2754ChainHistorySplit` bring in this whole group.

## What is proved

* Profile and Transfer prove the slot-specific cost against the number of physical paths. An ordinary release has radius one or two and its mark is true. The proof fixes the common target and uses a sparse upper bound at the exact departure site. A quiet choice keeps the full prior allowance.
* Envelope proves `envelopeBound` and `summed`. For a given history the same peak works at every slot. In a nonnegative sum over possible entries the maximum over four whole profiles is sufficient. The free rate uses the block-specific start allowance.
* Joint proves `jointBound`. Given a nonnegative continuation bound on each product of restricted path sets, the corresponding sum over all physical paths is bounded by a sum of products of route prices. The target remains fixed throughout. This avoids multiplying marginal averages over different targets.
* Flow and Counts prove `actual`. Center, two blocks out, one block out, first eligible (H), next eligible (W) and free update exactly for matched ordinary paths. The W count is the old H count minus physical entrants from H.
* Terminal proves `terminal` with the older charge of 48/2048 for H and W. Guard uses the actual supported sites and sparse fibers to improve W. Tight proves `tightTerminal` with 48/2048 for H, 12/2048 for W and 6/2048 for free, for either moment. Split proves `splitTerminal` which also eliminates the age-two H charge. Its proxy affects terminal pricing only. All three use the existing first and second moment machinery.

## Integration boundary

This proves unnormalized upper bounds. It gives no discount for prior inactivity and makes no assertion of independence after conditioning on coverage. The joint bound needs a continuation on the individual sectors. Numerical pricing of those sectors, the treatment of extra assigned roles and the overall comparison remain separate tasks. No resulting savings are booked here.

Check each module in dependency order with `LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh Uniform2754ChainHistoryProfile` and the corresponding suffix. The successful run records for these sources are in `Uniform2754ChainHistoryMetrics.jsonl`.
