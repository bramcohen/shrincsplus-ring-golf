# Public compiler sessions after setup

Fix a Raw tree t and a deterministic signing response r(es,m) as
functions of the setup frame. For a full table f, simulate the
session part of Compiler.real starting at (t,[]). Done is stationary.
An ask q gets extend D ∅ f q and records the read. A sign m gets
r(es,m) and records the issue. Slot i is the in-domain ask at the
start of step i, if present. The sign transition consumes one slot.

This yields a TableScan D N. Indeed, by induction on i, if all
in-domain asks strictly before i along f have equal answers on g,
the sessions at i agree. At an ask use the earlier-answer premise,
or the fixed outside value if q is outside D. At a sign use equality
of histories. At done the assertion propagates. The next address
is a function of the session. This accounts for every slot including
padding without spending public slots on internal signer instructions.

Compare with real programs sk h service t for h = extend D ∅ f.
At every step j < i where the real raw state is sign m, assume
r(es,m) equals evalWithAnswerFn h (programs .sign (sk,m)) on that
real history. Then the simulated session at every step through i
equals the first component of real. Induct using walk_step and
follow. Its release vector has no influence on honest. Hence ask
addresses agree through i, and the first-occurrence filter gives
exactly the same reads there. This implication uses only responses
before i, so it also identifies the state at a first uncovered sign.

One specific response uses the table reconstructed from the frame's
masked hash and cached public reads. For a query in the signer's
query list, a cached answer is correct by cache_true. A cache miss
is correct when that query is outside the hidden tree set, since
masking there is the identity. Hence if each signer query in the
hidden set has been publicly read, queryList_and_eval_eq supplies
the comparison premise. This is a sufficient condition. An internal
read of an unseen tree cell cannot be justified by cache_true alone.

Take the key generation setup and use treeAt on the public key
recomputed from the frame, with the pool basis coins. By key_eq
and PoolReadout.coinsAt and secretAt this is the actual padded
tree. Apply Exposure.population to the simulated scan without
conditioning on agreement. Any event witnessed by the corresponding
first reads on the real session before disagreement inherits this
bound. The full unconditional estimate applies to the simulation.
Mapping an actual failure requires the indicated prefix comparison.
