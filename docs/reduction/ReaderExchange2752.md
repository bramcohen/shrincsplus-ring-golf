# From the fair reader tape to the installed marginal

Paper argument at `3296d667d4`. This identifies the exchange used by
[coupled_full](../../src/Uniform2752CoupledRest.lean) with the change
of variables in [Upper law §5.2](Uniform2754WorkerThreeUpperLaw.md#52-the-source-key-and-the-permutation).
It accounts for the reader's four extra steps, the two tape types and
the genuine cells. Its hypotheses concern the draw **before** any
successful-run test.

## 1. Two presentations of the same finite draw

Use Dm large enough for the complete installed experiment and the
service, including all free cells used below. Fix Q ≥ 380724, put
q = Q−2 and n = q−4. Draw the preparations of
[Upper law §5.1](Uniform2754WorkerThreeUpperLaw.md#51-one-exposed-sigma-algebra).
For the source key include the normalized assignment y on **all** of Dm,
including the unused originals of installed coefficients, message
placeholders and low salt placeholders. For fixed raw table ρ and
secret sk the source calculation requires the following block identities.

1. In the prescribed order the chain and upper record mixtures restore
   the full uniform blocks. Average a record with its actual weight,
   including frozen outcomes. For a cylinder fixing h cells out of m,
   its weight 2^(−256h) times the free-completion probability
   2^(−256(m−h)) gives 2^(−256m) for each matching assignment.
   This calculation uses a partition or a mixture with the same total
   weight per assignment. Counting several witnesses separately without
   their conditional weights would fail it.
2. Given higher inputs the deep placements restore uniform blocks.
   For a projection fibre of size a > 0 each word receives probability
   (a/2^256)/a. Include the [extra deep sites](PlayerGuards2752.md#installation-and-the-new-reads)
   and seed exceptions. At fixed bank the normalized owner change of
   base permutes coordinates. The status and record mixture must restore
   the owner product law there, including inactive records.
3. The remaining indexed words, independent originals, placeholders and
   background have the product law on the disjoint complement. Salt
   halves use 164 high and 92 low bits. Positions may depend on sk
   since sk is fixed in this calculation.

For rows independent of ρ, normalize each chain class on the source
by putting its prescribed full answer at a distinguished fixed query,
and the other words on the ordered complement. At fixed ρ and sk each
true physical query is determined by the earlier classes. Moving the
distinguished reply there and mapping the ordered complements in order
has an inverse in the same class order. Conditional on the prescribed
answers the complement map is a fixed permutation. Thus a free word
change on the physical side pulls back to a free word change on the
normalized side without changing any input to the next placement.
This convention lets the source determine the endpoint triples without
reading ρ. Use the decision-level extraction to prove mask constancy.
Agreement at every raw row coordinate would be stronger and can fail
on a free completion.

Multiply the block kernels in order, averaging any retained record
dependencies in reverse order when taking the marginal. This requires
the uniform conditional block identity at each stage given the earlier
preparations. Equivalently one may first group dependent stages and
prove the identity for the group. It gives exactly

    λ(ρ,sk,y) = ν(ρ) / (|SecretKey| · 2^(256 |Dm|)),

the law of [avgKeys](../../src/Uniform2752MaskAverage.lean). The required
local identities are the physical inputs of
[MachineReader §2.2](Uniform2754WorkerThreeMachineReader.md#22-first-passes-and-the-source-law).

Let a denote the entire pre-reader draw, including the independent
player coins, with weight p(a) and source key k(a). At a supported
usable k take the auxiliary tag (a,i) with weight

    1[k(a)=k] p(a) Pr[SF(dec(a))=i] / λ(k).

Here dec uses the failure mask and physical carry. Summing over i and
then a gives one. Multiplication by λ(k) cancels the denominator, so
adding independent starts, the option table H of ST(dec(a)) and a
fair q-tape gives precisely the source law for tables. A tag may store
more information than the channel reads. On unusable keys use fresh
uniform physical messages and starts and the identity exchange.

For the destination calculation sum out the source-key conditioning.
For fixed preparations [decoded](../../src/Uniform2754TransportBottomDriverOuterLift.lean)
recovers H on support and [raw_ev](../../src/Uniform2754TransportBottomDriverOuterRawLaw.lean)
gives the uniform message table by taking the indicator of each
assignment. The resulting law is constant in the decoder. Combining
fresh uniform starts with the high salt parts restores the physical
salt replies. The source placeholders stay unused. In this presentation
the input to the exchange is the physical installed assignment T, with
the actual coefficient entries and physical owner locations. Its
pre-exchange installed marginal jointly with ρ, sk and the player coins
follows by the same block calculation with physical placements. A mere
uniform marginal for y would not imply that joint assertion.

## 2. Exactly what can be held fixed

Fix a preparation fibre P with the data needed to instantiate
`schema Δ`, the suffix tree t, labels x, secret sk, the gate families,
the usable test and physical placements. Include ρ, player coins,
the message and salt realizations and the fixed replies outside the
free set. For the usable case set

    N₀ = N0 Δ (N1 fams3),
    N = Nfree N₀ sk = {c ∈ N₀ | ¬ Gen sk c}.

Use [Ndeep and N0](../../src/Uniform2752CoupledDeepRule.lean),
[the free gate test](../../src/Uniform2752CoupledGate.lean) and
[Nfree](../../src/Uniform2752CoupledService.lean). In particular a
seed-form site in N₀ does not suffice for membership in N. Keep the
genuine exceptions fixed. Require the following fibre identity.

    T = fill_P(w),   w uniform on Cells N → BitVec 256,
    fill_P(w)(c) = w(c) on N, independent of w elsewhere.

The schedule parameters must be fixed throughout this fibre. This is
the conditional free-completion property of the records. If a larger
set of independent free cells is available, fix the unused ones too
after N is determined. This restriction works because each assignment
on the smaller set has the same number of completions. To include the
selector and H in P, check first that mask and carry are unchanged on
every free completion. Their decoder then gives the same conditional
selector and option weights for every w. A full key containing the old
free cells cannot be included in P. Neither can the realized service
history. This argument does not condition on All, a win or no marks.

## 3. Transport across the four extra asks

The [reader tape](../../src/Uniform2754TransportBottomDriverResample.lean)
has entries in [Fin (2^256)](../../src/Uniform2754Menu.lean).
The service Tp n has entries in BitVec 256. Split the reader tape d
bijectively into a four-word prefix p and suffix e by

    p i = d i                     (i < 4),
    e j = BitVec.ofFin (d (4+j))  (j < n).

The inverse takes p at the first four indices and (e j).toFin at 4+j.
By [fair](../../src/Uniform2754TransportBottomDriverFair.lean) each pair
has mass 2^(−256·4) 2^(−256n). Fix p as well. The remaining pair (w,e)
is uniform on the product. The four padding reads use the same fixed
background word. The suffix service starts at index zero of e. Its
internal sign padding, repeats and halted steps retain their clock
indices. No compression to the subsequence of fresh reads is valid.

Use [the schema](../../src/Uniform2752CoupledSchema.lean) S = schema Δ
and let A = sched S.service N₀ t x sk (uses_schema S). This is the
[adaptive schedule](../../src/Uniform2752CoupledService.lean) computed
with withTape. Its pre field uses strict prefixes and distinct follows
from the cache. It is fixed as a function on all suffix tapes. The
schedule need not be constant as e varies. For every w,e,

    destS S N₀ t x sk (fill_P(w)) e = fill_P(dest A w e).         (1)

Indeed destS unfolds to destFull. At a cell of N apply
[destFull_restrict](../../src/Uniform2752CoupledExchange.lean) and the
definition of fill. Elsewhere A.inN rules out every scheduled index,
so dest_same gives the unchanged word. This proves (1) on the full
hash, hence also on restriction to Dm.

For any function G of the destination assignment and fixed data, take
F(z) = G(fill_P(z.1)) in sum_transfer of the same file. Divide by the
product cardinality. By (1) this yields

    E_{w,e} G(destS S N₀ t x sk (fill_P(w)) e) = E_w G(fill_P(w)).

The discarded coordinate is tape' A w e. The service log still uses
e. The destination need not be independent of e. Average over p and P
and include the unchanged unusable branch. Taking G to test a full
assignment together with ρ, sk and player coins proves the claimed
joint installed marginal. Taking G to include the honest success test
is now legitimate.

The remaining path argument must identify the physical suffix with
this schema at the shifted indices, including the effect of the cached
padding query. It must also supply the local mixture and free-completion
facts above. The exchange identity itself requires no agreement of a
real and serviced run.

[Small exact check](scripts/ReaderExchange2752.py) enumerates a binary
three-cell instance with four prefix words and a prefix-dependent
schedule. All 1024 output atoms occur once with the spare tape. Fixing
either the old table or input suffix can remove destination atoms.
A second check composes this exchange with three two-cell chain
classes. For each initial position all 512 destination and spare-tape
pairs occur once, preserving all three prescribed replies pointwise.
