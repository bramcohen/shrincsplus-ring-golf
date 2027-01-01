# Interpreting visible requirements jointly (RL-06)

Use the fields of VisibleRequirements at g6m42/cert-asm. The
structure itself is outside bundle e. Work directly with its fields
and TagLeafProjection so that the resulting projection also carries
the semantic conclusions, which the generic constructor lacks.

Take an inhabited indexed family of SignedRow.PaidCopy x, one
physical prefix of length min 4 (Q - 2) per copy, and C i =
paidCopy d hb Q (x i). Use the tag, game, opening head and suffix
of x i. The reader atom is the two head components followed by
joinTape Q prefix suffix, exactly the data of gridObs. Fix the
programs and adversary, cost and need for these copies. Carry,
coins, public key and selector must come from the same source,
with the R.12.1 opening proof supplied separately. The present
argument starts after that choice. It does not establish that
the family exhausts installed copies or supplies the opening.

First use Tests C fib and VisibleDesk.sufficient with initial
silentBid 0 to choose a desk P per tag with selector fib and
Matches for every C i. Conversely any such desks imply Tests,
using their own bids in necessary. Complete the leaves with the
fixed carry, coins and key. For the source's back, payload and
word fields prescribe the resulting P values, by equality at
each key. These are genuine witnesses on the installed paths
because of Matches. Replacing only the desk bid leaves its panel
unchanged by reduction. Thus Matches and all Run equalities up
to Q - 6 persist for every later bid assignment. Only require
the fee and mark tests on this chosen response family. If there
is a choice between compatible response functions the fee test
can depend on that choice. In an existence result quantify the
family jointly with the rows.

Fix a visible row function r and rowTest for the completed leaves
at the exact game and atom family. This tests actual total fees
and an allocation of one affordable free answer per missing copy.
Take its allocation f and let M k w mean some missing copy selects
(k,w). The capacity clause gives FitsRow (r k) (M k). Use these
local predicates for key k = (tag, annotated history, query).

* feasible k b means b.row = r k, b.active = true, FitsRow for
  its target, and M k contained in its target.
* balance k b means b.rate equals actionTable2752 (r k).
* marked k b means M k is contained in b.target.

The bid with target M k witnesses feasibility. Both implications
hold by projection and reduction. The predicates use only the
visible key at application time. In particular they never select
a fresh allocation per key. To see why that matters, consider one
missing copy with two possible keys and room for its answer at
either. At either key the empty target can be extended to a valid
global solution by using the other key. Choosing both empty targets
does not cover the copy.

For any simultaneous local choices A let T k = (A k).target.
Each chosen bid equals the active r bid with target T k. The
allocation witness selects a markEdge per missing copy, and M ⊆ T
hence Covers for T. Apply coverage_iff. Apply pays_iff to the
empty-target fee test and T on these same rows. This also preserves
the actual balance sequences by funds_eq. Thus the projection
formed from bidding P A supplies Priced, actual rateSum lower
bounds, positive marks, and charge_bill simultaneously, alongside
the paid source path equalities. For fixed leaves joint_bids_iff
shows that existence of some such rowTest is necessary as well as
sufficient for priced bids meeting these separate fee and mark
requirements. No per-step fee alignment or hidden witness is an
argument of the deployed desk.
