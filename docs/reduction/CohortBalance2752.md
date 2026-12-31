# Conservation of the live and newly released cohorts

In Uniform2754OrdinaryHistoryProbePickBandsCohorts at 9d3caf2bf193831e601d94e6fdfa92e02305ae5e
work inside Seam.PhysicalSum.Bands.Cohorts with the existing variables.

```lean
theorem allActiveOfWell (h : Well b g) :
    live (moved b g r) ∪ released b (moved b g r) = live g ∪ entered g r
theorem allActive (h : Well b g) (mem : r ∈ Wide.available u b g) :
    live (moved b g r) ∪ released b (moved b g r) = live g ∪ entered g r
theorem latest (h : Well b g) (mem : r ∈ Wide.available u b g) :
    (released b (moved b g r)).card =
      (live g).card + activations g r - (live (moved b g r)).card
```

For a dark run at j, movedOff preserves the old status. Neither entered
nor released at the current date can contain j, the latter by origin
using Well. Thus membership on both sides is exactly the old live bit,
whatever its value. This part does not require the available menu.
For a nondark run, the old live bit and entry are complementary.
By the two nondark branches of Status.after the new status is live or
released at b. Hence both sides contain j. This proves the first equality
by extensionality. Restricting to available runs gives allActive.

New live and released are disjoint by the status constructors. Old live
and entered are disjoint by opposite values of the old live bit. Applying
cardinality and cancelling the new live count gives latest, using the
definition of activations. Keep the public hypotheses unchanged for
existing callers. The six consecutive blocks use identical namespace,
opens and variables, so retain their common context once.
