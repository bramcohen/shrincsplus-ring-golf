# RL-02. A coordinate on each inhabited live fiber

Work on the original finite D and fix sk, m, i and j. Assume coverage
of the sign footprint by D, termination at CYCLE_LIMIT on live tables,
and EntryGap and StepGap on these same tables. Take the installed top
tree. No condition on scan coordinates at nonlive indices is needed.

For a representative g live at level j put n = cutTime(g).
By FreshScanBoundary2752 the machine is open at n + 13, the prefix
has queried scanQuery(g), and its blocks are feeAt(g) + 1. Terminal
stability implies n + 13 < CYCLE_LIMIT. Monotonicity of execute calls
and covered_of_run now give scanQuery(g) ∈ D. Use precisely this
subtype element q for the entire fiber. It need never be defined for
a fiber having no live representative.

By FreshSeedSeen2752 and view_iff_kap, equality to the representative
transcript is equivalent to equality of kap. Given any h with equal
kap, cut_hconst transfers liveness and scanQuery_class gives
scanQuery(h) = q.val. The gap lemmas and the top tree give unreadness
before the cut and absence from keyRead. Hence kap_update applies at
q to any new value, preserving kap. For the reverse implication start
with h updated at q, use the same argument with old value h(q), and
simplify the double update. In particular we need no premise about
the original h in this reverse direction.

Use StageData with q in place of q0C. For each member of the selected
fresh width, require its tScan value to be its own cutTime + 13.
The scan cost field follows from the exact block equation above.
All other stage fields are unchanged. In hfresh_w_concrete the
coordinate equality is scanQuery_class again. Fee, mark and history
are constant by the existing live class lemmas. Apply hfresh_full,
choosing q only after extracting g from its live class witness. This
gives the fresh sheet inequality on the original trace. Neither the
top tree nor any setup or replay condition has to change domains.

This does not prove the four stage estimates, stopping laws, gaps or
termination. It eliminates the total scan-domain and SeedSeen inputs
and replaces the scan cost hypothesis by a literal timing equation.
