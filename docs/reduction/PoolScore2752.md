# The score of the final pool

Use the namespace and opens of Uniform2752NoncePoolScope with the
ReaderCharge and ReaderCharge.Log namespaces and Short2755.Windows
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

A domain containing honest and adversarial queries need not contain
every query of index zero by set theory alone. For example two
footprints equal to a singleton can miss a different word. No claim
that the actual footprints miss a word follows. If using visitedUniform,
either establish the extra inclusion for that scope or enlarge extra
before constructing the physical population and its representation.
The score theorem uses neither that inclusion nor any pre-exchange
counting claim. Completeness and the matching GridBounds remain inputs.
