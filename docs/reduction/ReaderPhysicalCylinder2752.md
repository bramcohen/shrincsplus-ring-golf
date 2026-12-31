# Exact content of the active trace hypothesis

This expands census 2.1.2. The plan is allowed to ask an arbitrary
coordinate after leaving the observed path. That freedom removes any
need to design a small off-path simulation for this definition.

Fix a place p, vectors L and a proof y of L.success p. Write I for
the finite dependent sum of an Owner p, a site t : Fin 6, a rank
i : Rank p t and a degree k : Fin 8. Write T[c] for T o t k i at
c = (o,t,i,k). Let P be the subset where y.choose.2.2.present o t i.
Use classical decidability and define F(T) = Vectors.resultAt p T.
Say T is physical if T = vectorAt p (physicalZeros sk q p) q for
some sk,q. The chosen realization implies L p is physical.

## Exact equivalence

In the namespace of SignedRow.Certified the intended equivalence is

```lean
Certified L p ↔ ∃ y : L.success p, ∀ sk q,
  let T := Count.vectorAt p (Count.physicalZeros sk q p) q
  (∀ o t i, y.choose.2.2.present o t i → ∀ k, T o t k i = L p o t k i) →
  Count.Vectors.resultAt p (L p) = Count.Vectors.resultAt p T
```

Forward, use the y and plan supplied by Certified. Rewrite the two
answers using its run equations. Plan.transfer proves the equality
because covered follows the observed path and all requests on it
are in P.

Conversely first construct a fallback plan B computing F everywhere.
Flatten each table into a function on I. Reindexing the arguments
back in the order o,t,k,i unflattens it, with both inverse laws by
function extensionality. For a list J of coordinates and a current
function v define B(J,v) as follows.

* At the empty list stop with F of the unflattened v.
* At c :: J ask c. On reply a continue with B(J,v[c := a]).

The invariant is that v agrees with the actual flattened table
outside J. On the continuation, a coordinate outside the tail
either equals c and was just written with the actual reply, or is
outside the old list and was unchanged. At the empty list v thus
equals the entire table. Starting from the flattened L p and a list
of all of I gives B. This proof uses neither a distinguished label
nor an enumeration of the alphabet.

Now recursively test a list J of elements of P against L p. On
exhaustion stop with F(L p). On a mismatching reply use B from
its initial state, including a fresh read of the mismatching cell.
On a match test the tail. Induction on J gives both properties below.

* The observed run is covered, since membership in P authorizes
  each query and the observed answer always takes the matching arm.
* On any T the run is F(L p) if T agrees on J, and F(T) otherwise.
  For the induction step split on equality at the head. Failure
  invokes the proved specification of B. Success reduces agreement
  on the list to agreement on its tail.

Take J to enumerate all of P. The first property and self-agreement
give the first two obligations. For a physical T, mismatch gives
the right answer directly and agreement gives it by the proposed
stability hypothesis. This also covers the empty P case.

## What must be proved about the actual selector

For y as above let a be the chosen reading. On each physical T agreeing
on P, equality of F is equivalent to the conjunction of the following
two facts.

1. T has a realizing reading b. This is an existence statement about
   the completed vector, with a witness allowed to depend on T.
2. For the reading selected by the existential in resultAt at T,
   both the present function and the pick function coincide with
   a's functions. A witness in item 1 carrying those functions alone
   does not imply this statement.

Indeed, unfold F using the two existence decisions. On L p the answer
is some by y. The none case at T is impossible by disjointness. In
the some case Option and pair injectivity give the two equalities.
Conversely substitute them and use proof irrelevance for the witnesses
of existence. Pointwise iff on present yields equality by propext
and funext. This is the same comparison as Vectors.SameControl.

An important necessary test uses two active ordinary vectors L and M.
If a physical T agrees with each on its own present set, both certificates
force F(L p) = F(M p) by transitivity at T. This holds even if no
representative of L is a compatible signing trial of M. It gives a
concrete target for a counterexample search. One would need two actual
active inputs and a physical common completion with unequal selected
controls. The three-rank abstract example supplies none of those
machine witnesses.

The equivalence does not prove either of the numbered facts. In
particular the fixed-key, fixed-message theorem firstShotControl
compares two specified paid trials. It does not constrain the choice
inside F. Any restriction to compatible trials must preserve the
common comparison object used by controlReplay and controlsAt.
