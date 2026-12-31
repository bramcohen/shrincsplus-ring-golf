# Installed source and lookup within 222000 new bytes

Use the PoolReadout from poolReadout on the final direct sourceRows
with selector none, as in NonceSplice2752 at 90e738c01. It remembers
a permutation for every column and both the table and private tape.
This gives the joint law needed by the security transfer without
constructing a second back table. The following argument applies to
the last table including the fallback population.

## Exact transfer interface

In Nonce.Installed with the opens of NoncePoolReadout and
SignLogInstalledGridMean, open the parent ReaderCharge and Log
namespaces for logWin and castQ. Use Classical and the existing
installationSeed and key.

```lean
variable {Ω V E : Type} [Fintype Ω] [Nonempty Ω] [Fintype E] [Nonempty E]
    {D : Finset Query} {n : ℕ} {B : Draw Ω Empty V n D}
    {a : Adversary size}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D}

def PoolReadout.preparation (u : PoolReadout B a sites E) (Q : ℕ) :
    Preparation a Q D installationSeed sites (B.score a Q)
```

Set both source and target to B.lastTable, coin to B.coins. For
exchange use the identity permutation and two reflexivities. Path is
le_rfl by Draw.score. For mixture at i,j and test f use transitivity
with source_mean a D E installationSeed sites (key i j) f. The first
equality follows from Fintype.expect_equiv (u.pool i j). At w rewrite
u.last w i j and u.coins w i j, then reduce Sampling.source. No
independence assumption between the two marginals is required. As a
check, separate uniform marginals would be insufficient on two rows
where the bit table always equals the coin in one law and always
differs in the other.

Use Preparation.transfer with scope_log, the actual completeness
proof and scope_honest. Specialize n to Q-6, D to PopulationScope.domain
a Q and E to the direct rows’ Replicas. Supply nonemptiness using tickets_pos,
the replica inhabitant, the constant table and tape and the plan's
hasSpare. The identity exchange here concerns only Preparation. The two
permutations used to construct u, live source mass and the pre-exchange
tape argument for hL are still needed. In particular do not assume
B.before equals B.lastTable. Using completeTransfer independently would
supply an existential back table with no equality to this one.

## Reuse of a single path proof

In ReaderCharge.Log, use the variables of physicalReader with F the
actual productFail, z b the log slots T a Q panels b, and fixed hu,
Us, X, fee and η. The following change of default is enough.

```lean
theorem changeDefault (b c : T.B)
    (h : GridBounds F T Q (slots T a Q panels b) hu Us X fee η) :
    GridBounds F T Q (slots T a Q panels c) hu Us X fee η :=
  ⟨h.count, h.source, h.path⟩
```

Count and path are independent of the slots. In source, restAt reads
only the slot at some tag. Its reduction for that constructor ignores
the default, including under the sum binder. This gives the universal
bound of [ShellSecurity](ShellSecurity2752.md) from one proof using
active_exists. An arbitrary family of slots changing at some tag
would invalidate this argument.

## Allocation and local obligations

| Rows | Original B | Ceiling B | What to construct once |
|---|---:|---:|---|
| 4 | 1856 | 2000 | Common local definitions |
| 4.1 | 12106 | 12000 | rep, hu, full on the same tags and source |
| 4.2 | 96396 | 38000 | Factory.service and one inverse member with multiplicities for CM |
| 4.3 | 13504 | 10000 | FF for that same book, conditional on the fixed cells |
| 4.4 | 103692 | 56000 | Live counts, source and pointwise fee |
| 4.5 | 97203 | 52000 | Actual issued lookup and ring transport |
| 4.6 | 58464 | 31000 | Room via one joint column law |
| 4.7 | 90480 | 21000 | Specialize one grid and transfer |
| Total | 473701 | 222000 | |

Build one ColumnLaw sample on all rows. Show live_eq for every completion
and law for the joint coin/table atom with its full table multiplicity.
Use ColumnLaw.room at Q-6 and poolReadout.
The alternative selectedOfShots supplies the same kind of readout
for different rows with a salt selector. It cannot be substituted
for the reached writer with selector none. Keep the common exterior
and the chosen member fixed before selecting the key halves. Equivalence
of two completed column laws does not imply equality of their inverse
members. The lookup proof uses the actual inverse member, one catalog
before expansion, OnIssued and the failure-address argument at the
reached terminal. Omit the superseded universal OrderAt route. Keep
ringAcross, the final carry, Genuine and MenuRows on this same index.

For 4.4 apply one pre-answer conditional sum lemma to each of D0,M,A
with the actual history used by its hit predicate. Budget 27000 of
the 56000 for the projected middle term. Keep the readerGamma factor
on Z and readerGamma' in budget distinct. Use the live-kind bounds
and Jx pointwise on this draw, and prove the source inequality with
fee plus the marker. At 4.7 specialize gridBounds_of_place_pop once.
Use unusableMass for count, score_le and score_eq for x1 and hX.
The nonce and verifier suppliers must see the same gate, tape, fee
and signal. No new interface should repeat their expanded telescope.

All figures are design limits on raw additions, including queries.
The readout proof is a conditional bridge. It does not produce the
column law, lookup, physical source, comparison or gate inputs.
No numerical or runtime change is assumed.

## Direct transfer specialization

In the Installed namespace open Strong2754P for logWin and ReaderCharge
for gridMean and castQ. With the preceding finite Ω, E and arbitrary V
and n, the direct specialization at 144905187 is

```lean
theorem PoolReadout.scopeTransfer {Q : ℕ}
    {B : Draw Ω Empty V n (PopulationScope.domain a Q)}
    (u : PoolReadout B a (PopulationScope.sites a Q) E)
    (complete : sub.Completeness) :
    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (B.score a Q))
```

Apply (u.preparation Q).transfer with scope_log and scope_honest
at PopulationScope.extra a Q. No new assumption on the relation
between n and Q is needed for transfer. The application at the
reader still sets n to Q-6.
