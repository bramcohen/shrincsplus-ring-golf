# CERT.3.2.7 — The keygen tree cannot read a signing scan coordinate

## Approach

**True for the concrete tree.** Use the low byte of the first query
word. The existing TreeQuery.separate lemma excludes all message queries
from the static footprint of a tree with the required header invariant.
Prove that invariant on the actual HT3 computation, then restrict the
footprint to the calls made with the sample hash.

An arbitrary OracleComp does need a premise. For instance fix the
all-zero table g₀ and take top to be the single hQuery at scanQuery
computed with g₀. Its calls at g₀ contain that query. Specialize top
to the concrete tree below or assume TreeQuery.Tree top.

## Estimate

Estimated extra moment charge is zero. The exclusion below is pointwise,
including on failed searches. It uses no union bound or sample restriction.
All numerical parameters here are exact, measured by reading the named
definitions at revision aff3e1afc92f5704cf0e1e1d9b0e0bcbcd965770.
This is a paper argument, with no build measurements.

## Worked argument

Write T(p) for Alias29.U2752.TreeQuery.Tree p in
`src/Alias29TreeQueryFootprint.lean`. It is Calls with predicate
`tag q < 2`, where tag is the low byte of unpackWord q.2 0.
By `Alias29TreeQueryLayout`, Calls.done covers pure, Calls.bind
requires the continuation for every answer, and Calls.map preserves T.
These rules allow dependent choices of the next packet.

### Leaves

In `Top2752Leaves`, prove T for chain by induction on the remaining
step count, generalizing the current step and node. Zero returns a
singleton. At a successor, stepQuery selects wireF for c < 13 and
wireFold otherwise. Both unfold in `Alias29TreeFold` to wireCircuit,
so TreeQuery.node covers either call (tag 0), regardless of foldPair.
Use the induction hypothesis at the updated node and prepend the old
value by a pure return. Induct on the remaining chain count in chains,
generalizing the chain index and endpoints. The successor binds this
chain proof and the induction hypothesis on the enlarged endpoint list.
This covers leafMarks at 22 chains.

In refresh the nonrefresh branch is pure. At i divisible by 12,
coefsM in `Alias29TreeCoef` is TreeQuery.coefficients with layer 3,
tree 0, group i / 12, count grpCalls 3 (i / 12) and key seed128 sk,
followed by pure coefficient arithmetic. Every such wirePrfHt has
tag 1. Induct on the remaining length in walk with arbitrary i and
coefficient list. Bind refresh, leafMarks and the recursive walk, then
return the cons. Thus T(leaves sk) at length 412. This induction uses
the actual list-returning walk and needs no accumulator conversion.

### First pass and recovery

Fix any list of triples. Both tipQuery and joinQuery in `Top2752Scan`
are wireCircuit, hence tag 0. TreeQuery.node followed by pure decoding
proves T for tipP, askP and recovery's askB.

* For fillP assume both child functions satisfy T on every state.
  Induct on fuel with arbitrary half state. Exhaustion and a nonempty
  queue return directly. Otherwise bind the selected child. Failure
  returns directly and success uses the smaller fuel at the new state.
* Induct on Shape for nextP, generalizing the state. A tip returns or
  calls tipP. A join returns or uses fillP with the child hypotheses,
  then returns or calls askP. Shape mismatches return directly.
  Applying fillP at the two root shapes and mapping decide1 proves
  T(firstPass T₀) for the given triples T₀.
* In `Top2752Recovery`, induct on the remaining count in tipsB,
  on fuel in moreB and on the list of pairs in useB. Generalize the
  accumulators. tipsB binds tipP. moreB either returns, recurs without
  asking, or binds askB before recurring. useB reuses a found entry
  or binds askB for a missing entry. Both alternatives consume the head.
  Thus both branches of batchNode satisfy T. Induction on the node
  count with arbitrary heap proves T(batchDown T₀ n H), in particular
  for n = 822. Flattening and rootPick are pure. This proves T for
  recover and therefore for fullPass on both picked and retry outcomes.

### Concrete consumer

By `Top2752Retained`, Top.root Top.scanFull sk binds leaves sk and
maps the pair projection over fullPass of the triples. The same proof
with a different pure projection covers Top.cached Top.scanFull sk.
By `KeygenTie.model in Top2752KeygenTie`, KeygenTie.plan.tree sk maps Option.map
narrow over the root, so it too satisfies T. If the tagged plan is
used, TreeQuery.tagged also covers the fallback and the final merge
and two repeat calls by TreeQuery.root. The plan's root field is
Pk.root by definition. This argument concerns the oracle computation
used by keyRead. Equality of the machine's output or cost alone would
not identify its query list.

For any such top, any state s, hash h and natural i, suppose
SaltWire.index s h i belongs to Uniform2752.Asked.calls h top.
By `Uniform2752.Asked.calls_subset_footprint` (namespace
Uniform2752.Asked) it belongs to the footprint of the lift to World.
TreeQuery.separate s applied to the T proof excludes membership in
the range of SaltWire.message s. But by `SaltWire.index in HonestSaltHistory`
and `SaltWire.stream_eq in HonestSaltWire` a witness is

    SaltWire.start (h (SaltWire.seed s)) + ((BitVec.ofNat 64 i).toNat : Salt).

Indeed the message has tag 3 for every salt. This contradiction is
independent of counter wrap, the message contents and the seed reply.

Specialize s to entryOf sub sk (m,g) and h to hashOf (m,g). Unfold
scanQuery and keyRead in `SignLogCapMomentTraceData2752` to obtain
exactly the universally quantified hkey argument of cut_hinv in
`SignLogCapMomentCutClass2752`. No bound on i or domain membership is
needed for hkey. The other argument hunread concerns the signing prefix
and remains a separate obligation. No Lean validation is claimed.
