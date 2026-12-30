# The reference target at the normalized owner entry

## Approach and scope

Use the HT0 result in the reference run. Reached at row zero says that
the **base** run succeeded. The outgoing word in r1 comes from a replay
at the **chosen** first coordinate. These facts are connected by the
trace containment and path agreement fields of Retry.Reports. We expect
the chosen word to be the actual HT0 return modulo 54398 under this
report. The report and its request must use the projected reference
hash and corresponding launch state.

## Evaluation

Write v for launch evaluated under ref, h for rowHash p ht0 ref and
d for the third component of r2 evaluated under ref. The base place
is (0,p.2), the chosen place is p. By flag on the branch address and
Reached.first, run v ht0 d (0,p.2) evaluated under h has the success PC.
For a trace inclusion from the chosen to the base run, apply
Issue.trace_subset and leaf_eval. This identifies the third component
of r1 with readTarget at the end of run v ht0 d p evaluated under h.
Indeed select_eval takes the flag and the selected pair out of the
tree, segment evaluates launch under ref, and restrict_eval projects
only the tree evaluation. The inclusion licenses replay at p.

## Path return

Apply the success arm of Reports. Its three results are the hit bit,
the trace inclusion above and agreement on every completed short path.
Apply PathWindow.report_cut to the corresponding request, report and
hit. The supplied path meets the length condition for agreement.
Consequently the chosen readTarget equals the target at this path's
exit. By path_target that word is the HT0 label modulo its divisor,
which is 54398, equal to newCT 0. Taking the natural remainder gives
the strict bound needed to construct the finite carry. The carry
depends only on the reference result, so the same equality can be
used for every owner execution hash without another lower path.

Substitute that carry in launchOwner. The launch and pick premises of
that theorem concern the current run. The lower report concerns the
reference run. No equality between those two hashes is required.
