# Reusing sampling columns for paid replies (R.13.7, R.14.1)

Fix d, input, f, hb, Q, sites and MemberTab as in NonceWinnerRoom2752.
Let O = orderedData d (offerInputs input f), W = winnerOrdered input d f hb Q.
Write P(e) = plan (compiled (directRows e hb) Q) sites.

For any i,j and member u, P(W).mask i j D u = P(O).mask i j D u and
P(W).fixedTable i j D u = P(O).fixedTable i j D u. Consequently
Room (directRows W hb) Q sites ↔ Room (directRows O hb) Q sites.
Indeed any ColumnLaw on O transfers to W with the identical sample.
This also works for any reference e with e.row = O.row, e.cache = O.cache,
e.quarterExam = O.quarterExam, e.profile = O.profile, e.cap = O.cap and
e.release = O.release. No equality on catalog or accepted is required.

Proof. The ordered table and cache see d.row, ordinaryHash and the fixed
owner inputs. The ordered quarter predicate uses these same data.
Thus ordering after winnerData gives the same cache and quarter predicate.
The extra updates set accepted and catalog. After pinnedRow, scanInput,
directSource and build, the signing pair and salt, seed, menu input and
tree agree. In particular compiled adds the same root cells. At atHash,
the two signing records can change only payload in the menu. In ordinary
the payload enters the sign field of layer. Neither FreeDeep (deepAt,
kind and gen) nor any family defining N1 examines sign. Hence N0 and
freeP agree. For installedGate.T, placeT examines deepAt, kind, gen,
D, U, the family predicates and words, the background and the installed
answers. These agree too, since the answers use the same member table,
raw, key, seed and salt. These projection equalities reduce by definition.

For Room, apply Template.overlay_eq on each active local point. The two
equalities imply equal placed functions. The demand fibre is then the
same subtype and the supply never involved the plan. For ColumnLaw
reuse sample and law verbatim and rewrite live_eq with the two equalities.

In particular if d.cache = O.cache and d.quarterExam = O.quarterExam,
Room on d suffices for winnerRoom. Further, in ConcretePopulationSpec the
only fields depending on d after it is introduced are hmask and hfix.
Keeping every other field and composing those two equalities with the
projection equalities constructs a spec with W. Apply the new spec's
back_phys_and_readout. This proves existence without identifying its
chosen fallback with the old one. Nothing here transfers signature
responses, or Room through an arbitrary change of cache.
