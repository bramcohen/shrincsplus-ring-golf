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

## Follow14 refinement with a variable layer

At 1e9519240 the kernel ran out of memory in both last_dispatch and
last_requests. A symbolic next and qs alone did not suffice. The first
failure occurs even without the final path argument. The following
refinement keeps the concrete layer out of the screen split and avoids
comparing two independently compiled matches in the final application.
This is a proposed proof boundary, not a measured diagnosis.

Define `dispatchRequests h a w (l : Fin 4) p qs` to be R(qs) from above
with **every** layer 3 replaced by l. In particular the entry in the
some branch now has type `Uniform2752.CountScreen.Draw.Entry l.val`.
Use the same binder order and types as Reference.dispatch, except that
qs returns List Query. Define lastRequests by applying dispatchRequests
at 3 to the explicit topCalls function in the previous section. Its two
branch values are unchanged, by substitution alone. Do this before
defining upperRequests so the same constant occurs in every caller.

In the dispatch lemma, bind an arbitrary `{l : Fin 4}` and replace all
layer arguments in Before, After and dispatch by l. The conclusion is
`FinishCalls h image s (dispatchRequests h a w l p qs)`. Unfold the two
dispatch definitions and use the same proof as above, replacing 3 by l
also in bits, screen and children. The argument is uniform since
dispatch_calls quantifies over exactly this l and its dependent entry.
No inequality or case split on l is needed. In particular this proof
does not instantiate Draw.decode or the layer membership predicate at
a concrete layer. Reference.dispatch_run already uses such a variable.

Prove the free-child tail separately as above. For last_requests,
unfold last only in ok and lastRequests only in the goal. Apply the
polymorphic dispatch theorem at l = 3 with both functions given explicitly,
ok and the free-child theorem. The success premise and result now have
literally the same heads as the specialized theorem, dispatch and
dispatchRequests respectively. No equation between functions by cases
on a concrete screen is needed. Require named axiom checks for the two
private lemmas as well as every public theorem before crediting the row.
