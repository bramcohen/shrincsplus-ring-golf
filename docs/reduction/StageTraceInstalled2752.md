# CERT.3.2.6.C — install the lower-stage trace on a key cylinder

Use the existing StageEnd proposition for a successful
lower-stage endpoint. Require an unfinished execution
there, so a terminal snapshot is not a handoff. Given
equal endpoint executions and the common tree, mark,
seed and scan data, stageEnd_congr transfers the
handoff predicate and equality of the exit flags
transfers openness. The resulting success indicators
are constant in each recovered endpoint fiber, without
assuming that an arbitrary equal endpoint determines
success across different scan contexts.

Define the times by installedScanTime and the three
successive lowerStageStopTime calls for layers two,
one, and zero. Each call is at or after its given
start, so the three monotonicity fields are immediate.
Use the caller's bounded owner endpoint after HT0,
with its chronological inequality supplied. This
constructor does not identify the owner endpoint.

Fix a reference table and take its keyView domain
with the values of that table there. For any member
of this cylinder keyView_eq_of_cyl gives the reference
key-view and read-list equalities. Hence any pair
of members has equal key read lists, and each such
read in D belongs to the cylinder domain. A tree
and a mark built via keyedView take their reference
values on the cylinder.

The StageTraceCyl witness then consists of coordinate
coverage, key-view replay, seed visibility at live
cuts, the exact scan checkpoint, the three first-hit
formulas and three endpoint-success formulas.
The scan read and scan formula follow from the
installed scan lemmas and terminality at the global
bound. For the installed top computation, seed
visibility is seedSeen_on_live. The existing HT
fiber proofs can consume this witness directly.
Their concrete boundaries and success decisions still
need to be connected to query-ordinal refinement,
physical charges, and the stage failure cover.
