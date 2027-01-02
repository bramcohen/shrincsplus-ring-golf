# Close the final-level endpoint condition for shared stages

For the concrete keyed signing tables, `InstalledSharedStages`
takes the pass and failure fiber prices and an endpoint condition at
level 14. The latter says a failed reached stage cannot stop at a
Ready state for the next scan with the old payment level.

A sample in the reach event is already in the initial shared stratum.
In particular, its cut (i) is live at level (j) and its selected
kind is shared. If (j=14), the established
`canonical_keyed_shared_last_no_ready` excludes unchanged-level
Readiness at every time from this cut onward. It applies both to
rejected paths and to successful paid paths through the available
terminal endpoint.

The stage end used by the recurrence is in that range. The shared
prefix endpoint is at or after the cut by `le_e0C`. Every scheduled
stage end is at or after the prefix endpoint by
`Chain.stageEnd_mono` starting from stage zero. Composing these
orders gives the required comparison with the cut time. The
failure hypothesis is only needed by the interface. The exclusion
applies to any reached stage endpoint at level 14.

Factor the two fiber prices out of `InstalledSharedStages` so a
caller with canonical data can supply only those prices.
`reached_inputs_of_installed_stages` then gives the reached tail
estimates and the canonical shared prefix theorem supplies the
class bound. The remaining local probability conditions are exactly
the pass and failure fiber prices, including the terminal Owner
stage. No additional endpoint hypothesis is needed for the
canonical shared bound.
