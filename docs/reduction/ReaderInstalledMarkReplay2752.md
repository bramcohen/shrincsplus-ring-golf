# Transport an installed free ask to the row-seven mark test

Fix the tagged grid g and its leaf L with the same two assumptions
as installed_grid_fee_count: the installed copy tree is L's
physical tree, and the installed copy matches L's response desk.
Use the exact installed grid atom y, its game x.game, its original
copy c = paidCopy d hb Q x, and the installed suffix walk W.

For j : Fin ((Q - 2) - 4), suppose

    Ask (gridServiceP GD.Δ B.suffix g.carrier) (B.tree g.carrier)
      (B.labels g.carrier) j.val r es
    frame r = none
    r ≠ padding
    cached r es = none
    ¬ Form r
    (tapeAt c.tape es).toFin ∈ target (c.entries es) r

The target here is already specialized to the tag of g. Then j
belongs to row7FreeSet L.physical a x.game y. Writing k for the
visible key at that snapshot, the same witness satisfies

    y.2.2 (Suffix.idx j) ∈ target k.1 k.2.

Use the same copy c' as in ReaderInstalledFeeReplay2752, cast
from length Q−6 to (Q−2)−4. Isolate the common panel equalities
from the fee proof into installed_grid_copy_coordinates:
the tree, copy match, suffix tape, digest, and lookup equations.
There is no dependence on j or the installed history in those
equations. For c', the tapeAt expression agrees with that of c
by cases on the length equality at generic lengths. The
annotated entries agree by comparing the lookup fields, or
by the same equality elimination.

Apply run_cast_length to c and compose with
gridPaidCopy_run_installed to reach the exact installed walk.
The given ask gives a continuation and internal state; composing
its run equation with this path equality gives an Ask for c'.
The other four tests concern r and es alone. Feed the ask, the five
panel equations, and the target membership transported from c to
c' to row7Mark_of_matched_ask. The result is the desired evidence at
the same index, including the full-tape index from that theorem.

The input membership is on the tape word. If a later supplier
provides membership of the ordinary service's reply, apply
ordinary_reply_of_no_rule with the actual none branch at the
indicated ask before using this result. A prescribed reply gives
no equality with an arbitrary tape word. The theorem has no
claim about existence of a target or total mass covered by it.
