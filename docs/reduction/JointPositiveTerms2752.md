# Ordered terms on the original tapes (extraction)

At fixed pinned columns t and roster f let Y be the modified
draw, d the recipe selected at Y, and S the fixed ticket source.
Index terms by

    InjTuple 28 Marker × (Fin 44 → OrdTerm) ×
    (Fin 44 → InjTuple 14 (Fin q)).

If forcedDraw is zero assign every term zero. Otherwise multiply

* d.firstMass on the original helpers at the first tuple,
* the product of all slotMass values on the original draw at
  the chosen terms, retaining d.slot,
* the product of orderMass values at the extra tuples, using
  the arrival sets of Y minus d.removeAt.

Their sum is forcedDraw exactly. Indeed a nonzero draw gives
matchBase and the event at Y by fixedProjected. For the first
factor only the length bound is required by seqExact and only
the legality bound by seqMass_nonneg. Both come from the facts
at Y, and neither bound mentions the original helpers. In the
triple case use the sole empty tuple. Likewise each slot sum
uses only the side bound from Y. For every arrival date event.2
and extra_limit give cardinality at most fourteen even after
deletion, so orderExact gives total one. Expand both dependent
products by prod_univ_sum, separate the Cartesian sum, and
apply forcedPlain. All factors are nonnegative. No second guard
ordering or guard factorial is introduced. The zero test here
is a support restriction, never evaluated as a numerical test.

This converts the first factor and 44 slot choices back into
individual terms while keeping the changed recipe fixed. Ordered
arrival sets are still read from Y until position preservation
has been proved. Deterministic witness assignment and terminal
column integration are separate steps.
