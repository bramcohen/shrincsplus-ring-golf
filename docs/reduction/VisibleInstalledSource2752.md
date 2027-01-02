# Paid source constructor for VisibleRequirements (RL-06)

Take the inhabited paid family from VisibleJointProjection2752.
Use the source type consisting of P : B → ReaderLeaf, the row
function r and the compulsory answer predicate M. All three are
chosen before the projection. The family, programs, prefix, cost
and need are ambient parameters. The class constructor is outside
bundle e. Parameterize the interpretation over its constructor at
exactly these types, in the order of Uniform2752CertificateReader
at 37f4fb37a. In that file specialize the constructor argument to
VisibleRequirements.mk with Source = VisibleSource B.

The six initial fields are carry, coins, pk, back, selector (all
from P) and the following nontrivial opening predicate. For each
copy i require

1. the leaf coins at tag i equal coinAt on the member and the leaf
   pk equals packetKey at ordinaryHash and the direct signing pair,
2. the paid tree equals the physical tree compiled from this leaf
   with programs, a and Q - 2,
3. the lookup of the paid copy equals the posterior opening computed
   from the direct signing game and starts of its salt, with the
   observed digest table of this copy.

The first two data equalities of item 1 imply item 2. Indeed compiled
uses precisely those coins and that packet key at extend D ∅ (tab t).
Both trees pad 3115008 steps at query (0,255) and compile at Q - 2.
Item 3 follows from matching the observed game and head start with
the signing game and starts. These are the posteriorGame and
posteriorStart identities for the transported member, with the
observed projections fixed accordingly. Only the observed digest
enters the annotation. This does not identify that digest with
the signing digest. The sign payload is still tested independently
by Matches on the actual ordinary path.

Prescribe payload and partialWord by equality to the corresponding
P fields. This is sound on the paths under panelAgreement from the
first note. Use feasible, balanced, markedAt of ReaderLeaf.Visible
as the last three fields at key (b,E,q). At the source selected by
visible_projection we get the following literal arguments of
installed_source_and_projection. The opening follows as above.
Both response witnesses are the specified values. The local choice
at each k supplies action feasibility. Project the two conjuncts
of local_fields for the balance and mark implications.

Finally any returned projection satisfying these field equations
is exactly projected P A, for A read from its own desk bids. Apply
function extensionality first to the payload and word equations,
then use the five Desk fields and four projection fields. Therefore
the universal conclusion of visible_projection applies to the
returned projection as well as to direct construction. In particular
there is no second choice of history responses or marked targets.
The reduction remains conditional on key and coin transport,
posterior start and game alignment, and the response and row tests
on one family.
