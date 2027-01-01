# Composing the stage split on the exchanged product

At b3a4551ff4 the useful consumer is stage_succ_fail_split in
SignLogCapMomentStages2752. All coefficients below are exact, read
from StageBounds, OwnerPrice, HTCouple and CallsDegrees.

## No change to the outer physical expectation

For a fixed stage fiber E, apply stage_succ_fail_split with X equal
to the physical product times independent full ordinal arrays and
spares. Pull E, succ and cost back along fst. Only Good and the four
defects see the second factor. The conclusion and the hard and failure
premises simplify to physical ones by averaging the constant inner
function. Thus one may replace the three premises hord, hhard_pt and
hbad_mass of the success part by a single physical success bound

    E[1_(E ∧ succ) R^cost] ≤ (ordBound + hardBound * stageBadQ s) Pr(E).

Keep the factor hardBound. The failure term is still multiplied by
Y_fail, with no second copy of the success surcharge. Each stage can
use its own auxiliary space since the conclusion has eliminated it.
This avoids requiring a physical indicator with fractional mass.
It needs a change inside the stage reducers, since the current
hstage interfaces require a predicate on physical tables alone.

On each disjoint post-setup cylinder exchange the unread product
with the ordinal targets. Define Good by excluding loss, overflow,
veto excess and old-profile miss there. Apply hbad_of_four_defects
on the product. Union bounds do not need independence between defects.
Sum over cylinders by disjointness. Each right side contains its
cylinder mass, so the sum is the same coefficient times Pr(E).
For failure use the separate stageLimit miss test in stages 0 and 1.
An old-profile miss is not necessarily physical failure.

## Schedule and simulation relation

Use a target for each output rank, with a separate scratch target
for the first hash at each HT double tip. Generate the second packet
only after the first reply. At a join the parent tape has a left and
right slot for each child rank. Put the FINAL child answer there,
never also in an independent slot at the child. Place root callbacks
in offer order. Use a deterministic simulator with the fixed prefix
and previous answers. Repeated reads already resolved by the simulator
are local lookups. Stop before a conflicting fresh target, unread-set
violation or old cap overflow. This defines a total causal exchange
even on defective arrays. Distinctness and reproduction are required
only up to that stop.

For owner retain the seven intermediate degrees per quarter and half
key in the Quarter and Half factors of CallsDegrees. Degree zero goes
in the corresponding child slot of ShpSite. Encode cold fills only.
A live flag is a lookup even if its payload is zero. For the old
profile the all-matching private levels consume the distinct prefix
of size min {u : floor(u²/4) ≥ T} for demand T, alternating sides.
Each cold key costs eight calls. This accounts for the private weights
provided the installed traversal has exactly this prefix order.

The induction needed at a nonprivate join is stronger than list
membership. After k draws, child prefixes have lengths ceil(k/2)
and floor(k/2), and emitted pairs form the discovery prefix, including
the position inside the current bucket. The next fresh child appends
only when that bucket is exhausted. Each discovered match advances
the pair cursor. Stopping at T outputs then takes at most reach(T)
draws. Charging one block per child plus its recursive work yields
WShape, since a tip adds wt-1 blocks. At the root add the callbacks
through tries. For owner use work_mono when the physical walk stops
earlier. This comparison fails as a deduction from unordered sets:
with two matching pairs and acceptance only on the first, reversal
uses two callbacks where tries on the specified order is one.

## Pricing and outstanding obligations

On the exchanged product the owner embedding is fair and independent
of the intermediate factors. CallsDegrees.expanded_loss bounds flawed
by Shortage.bill, hence by 39/2^36 via owner_shortage_le. Add any
required low-119 repeat test by the single-list union bound once.
owner_loss_allowance_le absorbs that sum. HT uses the three analogous
allowances with shortage inputs 2^(-33), 2^(-38), 2^(-44).
The screened miss probability follows from independent callback slots
at fixed carry. Apply HT density to the unrestricted nonnegative moment
after dropping the joint good restriction, not to the defect budget.

Gaps: the machine-to-simulator relation through the first stop, including
setup disjointness, key identity, ordered bucket traversal and actual
cold-fill order, is not supplied by StoppedLists. Its agree and prefix
fields already assume part of that comparison. The concrete HT shortage,
bucket and veto bounds on these arrays and later failure coverage must
also be instantiated. StageBounds supplies numerical implications.
This closes the product composition argument only, not installed hcouple.
