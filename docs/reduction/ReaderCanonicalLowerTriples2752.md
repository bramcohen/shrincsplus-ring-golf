# Canonical triples stored by the lower builders

This is the lower-layer part of PR #681 and the entry bridge in
PR #682. Let b be the actual Builder h l o v qs. Suppose its seed
words equal seed128 sk, its tree register is in range, and we have
CoeffAt sk raw h and Scheduled raw H h. Supply the same endpoint
word premise as canonicalLeafEndpoint for this layer and tree,
over all i and j. Then

    storesTri l v (tau hb (layerNumber l).val (o.getReg .x11).toNat Y).

For a leaf i use b.sourceResult to identify each of the nine
addresses in v with the corresponding result of its actual leaf
run. Rewrite the seed in that run and use BuilderReplay.leafFacts
with the coefficient and schedule proofs. For column
c = plain l + 6 + j.val the EndRead result gives each field of
the final mark X. BuilderReplay.reference is leafL at refCo by its
definition, using block at zero and builderPlain, and c equals
18 + L % 2 + j.val for L = (layerNumber l).val.

For the three source words of this column use
k = 3*j.val, 3*j.val+1, 3*j.val+2. Dispatched.output.words, followed
by the exact address equality, identifies all three with
endpointAddr c plus 0, 8, 16 respectively. The latter equality
for arbitrary j : Fin 3 follows by cases on j and l, as in
LowerLeaf.source_off with its actual offset witness. The three
EndRead equations are therefore the low and middle extracts and
the high bit of X. With X of width 129 its high bit equals
X.toNat / 2^128. HT3.word preserves this value. The two low
extracts and this quotient reconstruct X.toNat by division with
remainder, which canonicalLeafEndpoint identifies with tau.

The same Builder's cut provides the actual lead and Built
witnesses, giving TaggedLeaf. There is no comparison with another
builder or another chosen result.

Generalize StageReturn.builderInputs to accept the Request used in
its proof, then specialize back to that method. The request has
exactly the same type in Entry, including retryExtra, x.old, d,
place, nonce and trial. Thus Entry supplies the seed and tree
premises before a search succeeds. At Entry.req, buildOne uses
the PC, stack and link fields to produce the required Builder.
The request-level lemma ensures this derivation works for zero
search traces as well as handed-off traces.
