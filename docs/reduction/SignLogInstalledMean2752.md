# Installed retained probability on the capped grid

Use S = SignerLog.sub at 6ec9f6fc9e. This is the comparison needed by
LogCapAlignment, Reader and retained inputs. The row identities of
SignLogInstalledGrid concern individual queries. They cannot establish
a probability law. Here the unit of comparison is one complete trial.

## Target

Fix the adversary a, budget Q, installation map σ and **one** domain D
containing logDomain a, the sites, the honest footprints and all extra
preparation coordinates. Use this D throughout. For each key k and
rational table test f put

    L(k,f) = (Σ u ∈ layouts, layoutPay (σ k) D (sites k) f u) / fieldCount.

This averages uniformly over layouts, then uniformly within each raw
fibre, then over ordinary assignments before installation. It keeps
unused preimages with their multiplicities. Let v(k,g) be
`Retained.reward (machinePrograms S) a Q D (Retained.failed S D) k g`.
For a common finite nonempty Ω and X : PairValues Ω the target is

    installed S a Q D σ sites ≤ castQ (gridMean X).

By `trialStep_mean` and `idealEqTrial` at k, the conditional probability
is castQ of L(k,v(k,·)). Average over the uniform 256-bit key. The
two halves give a bijection by `key_lo`, `key_hi` and division with
remainder. Thus the target follows if for every pair j = (a₀,b₀),
k = key a₀ b₀, we prove L(k,v(k,·)) ≤ Eω X(ω,j). The sum exchange
and denominator |Ω|·2^128·2^128 are exact. Substitute the target in
`Log.retained_transfer` by monotonicity.

## Sufficient physical inputs for each column

Write c for the actual private coins, τ for their law, T for the
pre-exchange table on D and g for the destination on D. All data refer
to the same ω and j. Include fallback copies. A common exterior with
the same law across columns is required for the subsequent service
bound. The marginal comparison here only needs the following facts.

1. **Installed law.** For every rational test F of a table and coins,

       Eω F(Tω,cω) = L(k, fun y => Eτ F(y,c)).

   Equivalently check this on singleton indicators and sum. This is
   the physical mixture condition. It must include unusable leaves.
2. **Exchange.** On usable copies g is the restriction of gridDestP
   with the original service suffix. On other copies g = T. Preserve
   the joint law with c. A sufficient witness is a permutation π
   of copies with T(πω) = gω and c(πω) = cω. To obtain it, partition
   at fixed exterior, coins, free set and schedule as a function.
   With equal multiplicity for each free assignment and suffix,
   index each fibre by that pair and a spare copy index. Apply
   `Coupled.exchange` to the pair and leave the spare index alone.
   `exchange_bijective` and `exchange_fill` give the two equations.
   Use identity on fallback copies. No assertion that the original
   suffix survives the permutation is needed.
3. **Coin realization.** Let W(k,y,c) be zero if the all-message test
   fails. Otherwise take the indicator of true and count ≤ Q after
   running the counted continuation on extend D ∅ y from zero with c.
   Require Eτ W(k,y,c) = v(k,y). This is the finite private tape
   realization of `runFixed`. If coins are kept abstract, this
   equality is an explicit input.
4. **Path.** Prove W(k,gω,cω) ≤ X(ω,j) on that very copy. For the
   actual retained indicator take equality. To price it by the reader
   path, use the same capped machine, selector, opening and original
   suffix. For each successful sign, replay the failed and skipped
   prefix at its absolute indices. Use the row exclusion and
   `Success.localSupply` for the selected site. Match guard exits to
   the actual failure branch, count retries inside the sign, and use
   the final store for every issued field in the 2752-byte buffer
   before interpreting the service response. Preserve the history,
   cache and counter for the next request. A per-message success flag
   alone cannot identify that continuation. Charge fallback copies
   by one if needed.

Apply 1 to W, use 3 inside L, then 2 to reindex the sum and 4
pointwise. In particular do not compare the coin-averaged win
probability with one fixed transcript. No enumeration of secrets,
tables or tapes is involved. Kernel computation suffices for fixed
word sizes. The proof uses finite sums, reindexing and monotonicity
and adds no calls, machine steps or probability fee.

**Boundary.** The reduction below these inputs is reusable for the
capped signer. The audit does not supply a concrete common population,
its physical mixture, uniform free fibres or an end-to-end service
trace. The conditional comparison leaves these visible. For example,
X identically zero preserves any nonnegative upper price constraint,
so an upper price alone cannot imply this lower comparison.
