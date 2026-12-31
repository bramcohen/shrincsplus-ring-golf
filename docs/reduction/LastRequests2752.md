# Separate dispatch from the final verifier request proof

Row 5.8.2.1, stage 5, W22. This is a paper decomposition for W2 at
2cde5f1d0. In follow13 the kernel exhausted memory checking
`Reference.last_requests`. No change to any exported statement is needed.
The memory effect of the decomposition remains unmeasured.

## Dispatch with a symbolic continuation

Use the namespace, parameters and hypotheses `d` and `r` from
`last_requests`. Keep the index fixed at 3. Write S for
`initialState (submission kg sg image) .verify input`, K for `input.2.1`
and C(v) for `children h a w 3 v`. Take arbitrary functions
`next : Children → Option PublicKey` and `qs : Children → List Query`.
Define R(qs) by matching on `screen w 3 (bits h a 3 p)`. At none return
`[DrawEntry.request a 3 p]`. At some v return
`layerCalls h a w 3 p v ++ qs (children h a w 3 v)`.

The private dispatch lemma takes these two further arguments.

* `ok : dispatch h a w 3 p next = some K`
* `tail : ∀ (t : MachineState) (c : Children), After S K a w 3 t → c.inputs t → next c = some K → FinishCalls h image t (qs c)`

Its conclusion is `FinishCalls h image s (R qs)`. Unfold only dispatch
and R. Split the shared screen result with equation pass. In the none
branch ok contradicts disjointness of the option constructors. In the
some v branch rewrite ok by pass, giving next C(v) = some K. The existing
`dispatch_calls d r pass` yields t, the After witness, the input witness
and first, a PrefixCalls proof for the layer. Apply tail to t, C(v),
both witnesses and the rewritten ok. Prefix composition by first.finish
gives the conclusion with exactly the displayed list append.

## Prove the tail with a free child

Take the same t and an arbitrary child c. Set M to
`(Uniform2752.Digest.layout a).2`. Specialize next to
`fun c => (PathFull.top h w c.lf c.tree c.leaf c.sibling M K).value`
and qs to `fun c => PathFull.topCalls h w c.lf c.tree c.leaf c.sibling M K`.
The private tail lemma has exactly the tail type above with these two
substitutions. Given atTree, pos and ok, obtain u, y, metadata and keep
from atTree.metadata. In the mark obligation, keep at address 4384 with
the two numeric bounds transports the memory read, then metadata.token
identifies the resulting natural number with M.val. Apply PathFull.top_calls
to atTree.tree, pos, atTree.records.fixed.quotient, this mark, atTree.key
and ok. Both the outcome and the requested list use projections of the
same variable c throughout.

Finally apply the dispatch lemma with these explicit functions and the
proved tail. Its ok is definitionally the given last success. Its list
is definitionally lastRequests by reducing the let-bound child in the
some branch. To keep both matches literally identical, one can factor
lastRequests through R when defining it, preserving the two branch bodies.
Existing callers and the failing theorem retain their original types.
The case split then checks only symbolic next and qs, while the final
path argument never has to reduce a concrete computed child.

Check both private lemmas and the four existing reports. A report that
still mentions last_requests as a dependency after a kernel error gives
no proof credit.
