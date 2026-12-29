# The two reader marginals on one population

This is the R8 interface to [ReaderPath](ReaderPath2752.md) and
[ReaderTop](ReaderTop2752.md). All names below are in
`Uniform2752.Machine`. The security game uses the
[loss and issuance test](ReaderIssueMachine2752.md). The full
certificate still requires its own completeness argument.

## 1. Choose the population before testing any table

Fix s, the adversary, Q, one domain D and a coefficient seed per secret.
Include in D every game query, every seed site, the footprint of loss
and each joint loss and signing footprint, and all additional service
sites. The [tape bound](../../src/ReaderIssueTape2752.lean) is the maximum
coin bound of the counted continuation over secrets. A compiler needing
more independent entries must justify that extension and its agreement
on the counted continuation.

Use [readerBaseDraw](../../src/ReaderInitialLaw2752.lean) for a raw
packet table ρ, a uniform refresh z on D and a private tape. This draw
is independent of the secret. A [Replica](ReaderReplica2752.md) r
represents its complete joint law on an equally weighted finite index I.
Use the population

    P = I × Fin (2^128) × Fin (2^128),    W = |I| · 2^128 · 2^128.

For (i,a,b) write sk = key a b and (ρ,z,t) = r.out i.
Two maps on P provide the initial laws.

| Map | Output | Justification |
|---|---|---|
| readerInitial | (sk, ρ, install sk ρ z, t), where install uses the chosen seed | [readerInitial_law](../../src/ReaderInitialLaw2752.lean) |
| readerSource | (ρ, sk, z) | [sourceReplica](../../src/ReaderSourceLaw2752.lean) |

The second law is avgKeys nu (original D). It follows by commuting
the independent secret and packet draws and integrating out t.
The source retains the refresh values at overwritten sites.

## 2. Present the physical population

A convenient index may have repeated preparations and dependent
sets of free coordinates. Use [Replica.reindex](../../src/ReaderPermuted2752.lean)
to change its presentation by an equivalence. Alternatively construct
r with the required index, proving its mean identity for every
nonnegative rational observable. A fibre with twice as many copies
has twice as much mass. In particular, selecting a layout uniformly
and selecting a packet table within its fibre uniformly must both be
reflected in the multiplicities.

For the destination give an injection e from P to P. Finiteness makes
it a permutation. For a preparation tag and its free words and service
tape, [readerExchange_injective](../../src/ReaderExchangeLaw2752.lean)
supplies such an injection from Adaptive. The free set and length are
fixed by the tag, while the schedule may also depend on both secret
halves. An additional placement permutation can be composed with it.

For the source use a possibly different equivalence from P to the
index of sourceReplica. It must identify the normalized key actually
used by the pricing argument. Both projections refer to the same
physical copy. Preserving each law separately does not prove the
pointwise agreement needed on that copy.

## 3. Supply the two inequalities

* **Destination.** Take X to be readerIndicator for readerInitial
  composed with e. [installedWin_permuted](../../src/ReaderPermuted2752.lean)
  bounds the security probability by FAILURE plus the bias factor
  times the normalized triple sum of X. It takes the loss and joint
  output bounds at 717/2^142 and 1/2^395. The joint computation is
  definitionally [withKeyEvent](../../src/HonestPointwise.lean)
  applied to loss and the signing run. For a direct joint-law proof
  use [installedWin2752](../../src/ReaderDestination2752.lean).
  [keptWin_facts](../../src/ReaderKeptFacts2752.lean) recovers the
  successful key, all signing outputs and the metered log and check
  from a retained win on its actual tape.
* **Source.** Take the charge to be one on unusable copies and
  4f + T + 1[η] on usable copies. For each k sum its charges over
  the corresponding copies and bound by their count times amount(k).
  [reindexed_source_price](../../src/ReaderUsable2752.lean) yields
  the source inequality in the same triple sum convention. Empty
  fibres have zero charge. No division by their sizes is used.
  [reader_unusable_mass](../../src/ReaderUsable2752.lean) uses Laws
  and the usability factorization to give both the exact count
  identity and ε ≤ 2^−160.

## 4. Remaining physical checks

Prove that the actual source and destination maps have these
representations, including the player tape and all unused words.
For the exterior index in [ReaderPath §3](ReaderPath2752.md) show
that the source usability decision is independent of a and b after
placement. A law averaged over a and b alone cannot give this fact.
Supply the same per-key readout used for comparison, the path
inclusion and the fee estimates. The permutation argument makes no
claim about that readout or the service history.
