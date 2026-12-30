# Control comparison along the observed path

The carrier comparison has a common local trial vector by vectorAway.
At an inactive place inactiveVector recovers the entire local vector.
At an active place only the entries indexed by present ranks are
guaranteed by replayAt. The following reduces the two-column control
goal to one-column trace certificates. The inactive case requires no
trace certificate, including on a failed search.

At a place p encode the observer's result as an option. Use none
when there is no realizing reading. Otherwise use the pair of the
predicate present and the option-valued function pick of the exact
chosen reading. Equality of two such results implies Controls by
case analysis, injectivity of some and both product projections.

Fix the higher inputs, carry and owner join and draw table. A
deterministic bounded search for the control result can be unrolled
to a tree. Each internal node requests an owner, sector, index and
degree, and branches on its Alphabet answer. A leaf stores a result.
To certify a successful active reading require two facts.

1. The tree evaluates on **every local input under consideration**
   to the observer result for that input, including changed unused
   entries. Equivalently one may prove this only on the observed
   input and its actual trial completion.
2. At each internal node on the observed branch, the requested
   rank is present in this reading. Only the reached child needs
   this certificate.

Induction down the tree shows evaluation at the trial completion is
unchanged. At a query apply replayAt at the named rank and degree,
rewrite the branch argument, and invoke the certificate for the
reached child. No uniform set of examined entries is required.
An inactive reading instead uses equality of all local entries.
This proves, with T the local trial vector,

```lean
theorem ActiveTrace.transfer (e : ActiveTrace L p T)
    (agree : ∀ y : L.success p, ∀ o t i, y.choose.2.2.present o t i →
      ∀ d, T o t d i = L p o t d i) :
    resultAt p (L p) = resultAt p T
```

Applying the lemma twice and composing through the common vector
gives Controls even if only the first observer is active. In
particular failure and success are compared without an induction
on the failed execution.

## Scope of the certificate

The use of an arbitrary existential witness in matchesAt does not
prove the first fact. For example, take three Boolean ranks. Allow
two readings for each input, both visiting ranks zero and one, with
different selected outputs. Choosing the output by the unused bit
is permitted by these existential conditions. Inputs (0,1,0) and
(0,1,1) replay on their respective visited sets against the same
trial (0,1,0), yet the chosen outputs differ. This is a counterexample
to a deduction from abstract replay and existence alone, not an
example of two actual signer executions. In the signer the control
certificate must identify the chosen view with the chronological
return. The current Realized predicate has a separate existential
Hit and OwnerView. A proof about the Hit alone does not identify
that view. Also fixed join replies and carry cannot be inferred from
the labels by definition. Thus the trace lemma is conditional until
the realization and choice problems are resolved.
