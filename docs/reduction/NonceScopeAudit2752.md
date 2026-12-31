# Grid launch and writer audit

TrialScope2752 at 885d0aea0 passes on paper against
Uniform2752NonceDraw, Uniform2752NonceScope, ReaderWriterLaunch2752
and ReaderSupply2752 at 0254befc1.

Fix a usable row and both halves. Write R for Run at index i,
U for real at the unrestricted grid oracle and T for real at the
trial hash, all at the trial arguments. OnDraw.hash and lastTable
at this usable row give pointwise agreement inside D by extend.
Use OnDraw.domain to apply scopeWalk. Its output is U = T
and rawScope of the raw component of T contained in D.

For launch the witness predicate is the conjunction of U = R
with tests on the service, bounds, event, Active and Fits. Rewrite
only U using U = T, under the existential. Even though Active and
Fits can themselves inspect the trial, both are already functions
of i at the fixed w on both sides. Thus the equivalence is exact.
Rewrite the trial arguments on the unrestricted side using the six
OnDraw equalities for the key, service, tree, labels, size and event.
The trial side implies I by Trial.hIL.

For the writer assume U = R. Then T = R by symmetry and
transitivity. This is precisely Trial.Agree and transports the
second scopeWalk output to R. Now scopeStep at R identifies the
two follow values. Congruence of the predicate of inequality to
the fixed machine step gives the Diff equivalence, so exclusion
on the trial implies exclusion on the grid. No injectivity of the
step is needed. This use of scope is only at an agreed prefix.
The producer still owes OnDraw and the trial writer hypotheses,
including the actual visit and its matching output.
