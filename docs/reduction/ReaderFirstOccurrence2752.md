# Strict prehistories of actual reads and signing replies

Use u i = (p.machine t).run x i and H i = (u i).1.2. Assume
real pg sk h p t i = u i for i ≤ N. These are exactly the public
prefix agreements in release_pair. For every i the transition in the
public run either keeps H i or adds a head, hence H i is a suffix of
H N when i ≤ N by induction on the inequality. For e in H N take the
least index whose history contains e. It is positive since H 0 is
empty, say i+1. Thus i < N, e is absent from H i and present at i+1.

For e = read q (h q), inspect the session at i. The public done and
sign cases cannot introduce e. In the ask case the new read has the
same address by constructor injectivity. If cached q (H i) = some v,
the cache lookup itself witnesses read q v in H i by list induction.
Agreement at i and cache_true give v = h q, contradicting minimality.
Thus the cache misses, and the new read identifies the actual answer
of p at H i and PublicRun.visible x (u i).2. The merge here adds no
grants. Keep the ask continuation, i, cache miss and suffix witness.

For e = issue m v, only the sign step can introduce e. Its head
identifies p.sign on the view after merging the current grants, not
the ask view. By agreement at i and i+1 and walk_step the same head
is issue m (evalWithAnswerFn h (pg.sign (sk,m))). Keep both equations
with the sign continuation and the strict suffix. This supplies an
actual sign site even on repeated messages and absent answers.

The read suffix specializes grant_mem at exactly the service state
that computed the first answer. No grant or ticket from the remaining
history can justify the answer locally.
