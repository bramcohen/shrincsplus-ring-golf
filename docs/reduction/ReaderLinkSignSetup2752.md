# Whole-session real first reads

Use one setup program per basis point b. First run the submitted
keygen at its secret key. Next, for each message in a fixed finite
list, run the submitted signing program at this same secret key.
Discard all outputs. Query lists concatenate by queryList_bind,
since each continuation ignores its argument. Each signing trace
is the trace on the actual hash, including internal adaptive choices.

By used_iff, the setup footprint in D is exactly the union of the
keygen reads and the listed signing reads in D. A query outside D
has a fixed answer under extend. On a query in D from one of these
programs the frame mask preserves the answer by membership in the
union. Apply queryList_and_eval_eq to keygen and separately to each
listed sign. This recovers the actual key and all listed responses
directly on the masked hash.

Message is Bytes 32. Taking the list of all messages is finite.
This is a mathematical construction and requires no evaluation of
the list by the verifier. Now the response r(es,m) evaluating sign
on the frame hash agrees at every sign step, regardless of history.
By replay_real the simulation and the actual session agree at every
step. Hence a first ask on the real padded tree at i < Q−6 is a
first scan read at i whenever its address lies in D. Restrict to
tree queries outside this setup union. Any Records.Exception using
these first reads with rules fixed by the frame implies the counted
exception. This gives the whole-session population inequality by
Exposure.population, using tapeAt and secretAt on this same pool.

This strengthens time coverage while narrowing address coverage.
For instance if a message never asked by the public session would
internally read q, that q is still excluded. The argument proves
nothing about exceptional reads inside the setup union or about
uniqueness of prescribed records there. No inference of the form
"an excluded query must be prescribed" is valid from this bound.
