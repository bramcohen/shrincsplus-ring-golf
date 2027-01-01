# Reference queries for a single builder leaf

W21.146 follows the reference run in NonceBuilder2752 at 4de58acaa.
Use the following notation inside TopReplay.

~~~lean
def Listed {α : Type} (x : Hash) (f : OracleComp HashSpec α) : Prop :=
  ∀ q ∈ queryList x f, q ∈ queryList x (allTrees 0)

def refCo (x : Hash) (l t f : ℕ) :=
  evalWithAnswerFn x (coefsM (seed128 0) l t (f/12))

theorem leafListed (x : Hash) {l t f : ℕ} (hl : l < 4)
    (ht : t < treesL l) (hf : f < htN l) :
    Listed x (leafL l t f (refCo x l t f))
~~~

By queryList_bind the two pieces of a listed bind are listed,
using the continuation at the evaluated first piece. Split allTrees
at its three binds. The indicated treeSeq is one of its four pieces.
Induct on the remaining tree count n with index i ≤ t < i+n.
If i = t take the first piece. Otherwise use the second at i+1.

For walkL retain i ≤ f < i+n and the implication that if i is
not a multiple of twelve, the incoming coefficients are refCo at i.
At zero the implication is vacuous. The evaluated refresh always
gives refCo at i by the two cases of refreshL. If i = f use the
leaf piece. Otherwise take the continuation at i+1. When i+1 is
not a multiple of twelve the quotients at i and i+1 coincide,
which supplies the implication for the next call.

For a listed chain with positive turn count, queryList_cons gives
membership of the step and the actual continuation. Use cls_step
with st+1 below widthL, then Scheduled to equate the physical
answer to H and the classified branch of mixed to identify it with
the reference answer. Keep the recursive chain listed by splitting
the continuation at its bind. This does not require agreement on
queries outside the list.
