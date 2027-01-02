# RL-42. Constructing a paid population from active row counts

Fix a, Q, input, sel, panels as for ConcretePopulationSpec. Use the
installed posterior from 700ac5892. In ConcretePopulationSpec define

```lean
def installedPopulation (R : InstalledRows a Q input sel panels) :
    ConcretePopulationSpec a Q input sel panels
```

The input InstalledRows has the following exact changes to the fields
of ConcretePopulationSpec.

* Fix B_ker, X_ker, ker and dk to RawTable, InstalledPosterior.Payload,
  InstalledPosterior.kernel a Q input and InstalledPosterior.decoded a Q input.
  Use installedFresh and installedFresh_same with this same selector.
* Set projBase e = e.2.1.1, independent by projecting the first component
  of e.2.1 equality. For ker_same require preservation of rowDecisions
  at the decoded seed, carryOfTop at this raw table and observedWords
  under overlay. Apply InstalledPosterior.kernel_congr in that order.
  This is a sufficient condition, with no converse claimed. Proof
  irrelevance identifies the equality arguments to fiberEquiv.
* Replace tagRow_fresh by a proposal tag on all rows. Set the output
  to the proposal when installedFresh is true and none otherwise.
  Hence hdead. Replace freshRowCount by the same normalized formula
  counting installedFresh e = true ∧ tag e = some b ∧ obsHead_fresh e = (r,H),
  only at b₀ = b. All other input fields remain unchanged after substitution.

For each b₀ and b the active slots both evaluate at some b to the slot
of panels b. Thus gameAt and optionsAt reduce to the same terms as at
b₀ = b. The two filtered finsets coincide by splitting on installedFresh e.
The false case uses none ≠ some b. This proves the required full row count
without a default inhabitant of the tag type. The result can be used
directly as S in installed_rows with the same f and ordered proof.

This construction still needs the active tag and observation distribution,
physical overlay and scope data, plan agreements and completeness. In
particular installedFresh_same alone identifies only the Boolean marginal.
