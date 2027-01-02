# RS-24. A common paid family

The reader and owner need the same failure function and selector on
the same paid base. In Uniform2752.Reader.ConcretePopulation move the
existing ConcretePopulationSpec.C, F and tg abbreviations before
the structure. Keep their names and define the following abbreviations
in the same namespace as C.

```lean
abbrev PaidSelector (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :=
  (forwardLeaves (domain a Q) (bank a Q) (C a Q input)).2.2.LiveLeaf
    (fun k => usable (F a Q input k)) → Draw

abbrev PaidPanels (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (sel : PaidSelector a Q input) :=
  (tg a Q input sel).T.B → PhysicalTag SignerLog.sub.sizes Empty
```

For each selector the tag family is exactly the old dependent index.
Expand tg once to see all four rows use C at the original bank proof.
Expanding F gives the same predicate on live leaves. Both equalities
hold by reduction, so replacing the repeated types leaves the identity
as the transport map even inside the dependent fields of the population.
In particular no equivalence between an old and a new fallback table
is invoked.

Keep the generic population for arbitrary kernels. In the installed
producer factor the repeated liftedMove2752 and liftedMemberTab2752
applications at InstalledPosterior.decoded a Q input into abbreviations
using installedFresh and installedFresh_same at this very selector.
The masks and fixed-table agreements reduce to the original equations
on expansion. Do not abstract over a second fresh count witness.

Use the common family in the direct population, installed producer,
winner, certificate and reader signatures. The projection still has
type TagLeafProjection (tg a Q input sel).T.B and supplies its own
panels. The active-count and physical hypotheses remain obligations.
This change carries no μG charge. The measurable scope is the files
repeating these indices, not the full nonce and reader families.
