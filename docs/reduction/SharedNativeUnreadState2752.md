# Identify the physical state at the next unread request

Fix an image, a stopped continuation predicate, raw fuel `k`, and a
partial answer table. Replay the native instructions up to the first
HASH whose answer is absent. At fuel zero, a stop, an invalid step or a
terminal instruction, report no unread request. At a valid HASH use its
actual physical input. If the answer is present, apply the normal HASH
write and continue. Otherwise return the current machine state and that
input. Ordinary instructions continue through their installed transition.
This replay is determined by the known answers and fixed starting state.

Forgetting its state yields exactly `nextUnread` on `selfRunUntil` with
the same stop, fuel and starting state. Induct on the fuel. Both cases
stop together, both follow the same ordinary instruction, and at a HASH
the known-answer fold chooses the same continuation when the answer is
present. The result maps in `selfRunUntil` adjust its state or counters
without changing its oracle queries, so they do not affect this comparison.

If the partial answer table agrees with a real hash, every successful
replay result occurs at an unfinished state of the real raw execution
at some fuel strictly below `k`, and that state is a valid HASH for the
returned query. Again induct on fuel. A first unread HASH is witnessed
at time zero. In a known HASH branch the supplied answer equals the
real one, so prepend that actual step to the induction witness. In an
ordinary branch, prepend its actual step. This gives a physical state
for the causal ordinal decoder. The proof does not assign a tree site
or assert that the decoded sites are distinct.

The direct `nextUnread` interface follows without another execution
induction. If `nextUnread known (selfRunUntil im stop k s) = some q`,
`firstUnreadNative_query` says that mapping `Prod.snd` over the state
replay gives `some q`. Therefore the state replay itself is `some (u,q)`;
the `none` case and a different query are ruled out by option equality.
Apply `firstUnreadNative_physical` at that result to obtain the exact
state witness and a raw step index strictly below `k`. This is the
physical first-read witness needed by the cylinder decoder. It still
requires the installed state-to-site map. The index bound is proved
symbolically from the replay lemmas; no run-time figure is claimed.
