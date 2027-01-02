# Stable mask before selection (R.14.1)

Fix input, hb, raw, point owner X and a base menu b : Menu Supplier.Var.
They need not come from an eligible member. For any hash h, let
Y = PointOwner.offers input X raw h and c = Y.requests h. In b replace

    active       by c.active
    visits       by c.examined
    examined     by b.examined ∨ Y.quarter h
    recorded     by (b.recorded ∨ DirectGate.Direct) ∨ extraRecorded c
    keep         by (b.keep ∨ keptScan raw h) ∨ root
    fixed        by ((b.fixed ∨ DirectGate.Direct) ∨ keptScan raw h) ∨ root
    chainPacket  by (UpperWalk.undo raw h D).packet hb

where root means membership in rootCells h ((normalized raw h).getD
(0,0)). Call this menu m h. Put S = X.seed. For a table t take
h = extend D ∅ t. The mask consists of the members of D in
freeP ((m h).four S h) ((m h).layer S h) sk. In particular it excludes
Gen sk by the filter. This mask is invariant upon replacing t by its
overlay with any z on the mask.

Proof. For the initial menu use the installed gate of (m h).ordinary S h
with raw, S, arbitrary salt and sites. The five structural fields of
Attached are reflexive, and the last is installed_seed. The new hash g
equals h on D off freeP by extending the overlay. Fits follows from the
definitions above. By offersOffMask the requests and quarter predicates
are unchanged. The same protectedReads gives Scheduled, so scheduledPackets
and UpperWalk.recover with undoPlaced give identical chainPacket. Use
scanRead_of_agrees_off_free with the two scan inclusions. Apply
extra_scan_fixed to that result and mixedOnList restricted to firstTree.
It gives identical normalized and keptScan, including failure. Apply
rootRead_of_agrees_off_free and packetRoot_eq at the old defaulted pair.
Substitution gives all seven fields of Freedom.Same. For deep labels
complete g with G.T on D outside freeP, use readDeep on that completion,
transfer the reads to g by cases on membership and apply labels_eq.
Now Same.free_eq gives the conclusion.

For b = (d.row u).input and X = pointAt d f u at a member u, the
seven fields coincide by reduction with those of the compiled ordered
menu using offerInputs. The same comparison works with a different b
sharing recorded, examined, keep and fixed and a different X sharing
seed, one and two. The seed, salt and raw fields of the actual ordered
row give the live fixed comparison by physical_fixed. No policy change
or constraint on the selector is involved.
