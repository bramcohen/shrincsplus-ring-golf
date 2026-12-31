# The score of the final pool

Use the namespace and opens of Uniform2752NoncePoolScope with the
Strong2754P and ReaderCharge namespaces and Short2755.Windows
(biasFactor). Specialize the preparation in [ShellInstalled](ShellInstalled2752.md)
at the given pool. The transfer is valid on every scope, so it also
applies if the owner needs extra coordinates fixed before the pool.

```lean
variable {Ω V E : Type} [Fintype Ω] [Nonempty Ω] [Fintype E] [Nonempty E]
    {n : ℕ} {a : Adversary size}
    {D : Finset Query} {B : Draw Ω Empty V n D}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D}

def PoolReadout.preparation (u : PoolReadout B a sites E) (Q : ℕ) :
    Preparation a Q D installationSeed sites (B.score a Q)

theorem PoolReadout.scoreBound {extra : Finset Query}
    {G : Draw Ω Empty V n (scope a extra)}
    (u : PoolReadout G a (scope_request a extra) E) (Q : ℕ)
    (complete : SignerLog.sub.Completeness) :
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (G.score a Q))
```

For each pair of columns, transport the expectation of the arbitrary
joint test through u.pool. Its two arguments become Sampling.source
and privateTape by u.last and u.coins, respectively. Apply source_mean
with the same replica type E. This proves mixture for lastTable.
Identity exchange preserves both arguments pointwise. The target is
lastTable again and the paid win is definitionally the score. Apply
Preparation.transfer with scope_log and scope_honest. Proof irrelevance
identifies PopulationScope.sites with scope_request on its domain.
The bound uses the supplied draw on every row including fallback.

For this application scope_log composed with log_book_sub gives
Bank.book inclusion. Hence Bank.included supplies every index-zero
query to the owner as explained in [VisitedUniform](VisitedUniform2752.md).
The score theorem uses neither that inclusion nor any pre-exchange
counting claim. Completeness and the matching GridBounds remain inputs.
