# Active writer and oracle transfer audit

Use bramcohen/astra-w21-measure at
`a7220268aef439d6159e4259a8f2c44d9b6d5e87`.
Source names below are in src. This review records no new queue result.

## 8.2.1 and 8.2.2

The body of ReaderInstalledActive2752.lean, splitOfRows, lines
55–58 contains both steps of [ActiveWriter](ActiveWriter2752.md).
They occur inside the signSplitKG_launch continuation where both
IsSign and Active are premises. Line 57 eliminates IsSign, obtaining
m, k, es, rel and a node equation at i. Line 58 specializes Active
to exactly those witnesses and that equation. By the definition in
ReaderWriterLaunch2752.lean lines 75–77 the conclusion is

~~~lean
∃ z, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z ∧
  w.kept (w.place m z)
~~~

This checks the two local steps at stage 5. There is no assumption
that IsSign implies Active. The continuation already took the latter
as a separate argument. In particular these two lines do not supply
ActiveRows. Line 56 obtains that from an additional input. The use of
physicalBootGoal at line 63 is after both eliminations.

## 8.1.1.5

The statement of scope_writer in [TrialScope](TrialScope2752.md)
uses a common trial, a full hash H agreeing on D, coverage of the
initial tree and a full-run equality at i. Check the conclusion at
this index before any successor step.

* From Uniform2752NonceScope.lean, scopeWalk, let e be the equality
  from the H state to the trial-hash state. Then e.symm.trans same
  identifies the latter state with Run, exactly Agree in
  ReaderWriterLaunch2752.lean.
* Rewrite the second projection of scopeWalk by that identification.
  This supplies the rawScope inclusion required by scopeStep at Run.
  Take the first projection of scopeStep. It equates the two follow
  expressions at the identical Run argument.
* In Uniform2752PlayerPathReal.lean the other operand of Diff is
  (p.machine t).step x z. This expression stays fixed when replacing
  the hash. Substitution of the follow equality proves both implications.

For the grid specialization, Uniform2752NonceDraw.lean, drawCoupled,
obtains coverage from OnDraw.domain. Its hash calculation uses
OnDraw.hash, Draw.lastTable at the usable exterior and extend at
each member of D. This gives the agreement on D for the same key
pair. No equality outside D is needed. restrictCoupled alone proves
a Coupled implication. The pointwise Diff equivalence above is a
separate argument, reviewed at stage 4.
