# Conditional review of the fresh decoder route

This reviews the optional 4.7.5.2.2–4 at ReaderForwardTickets2752
f09247853 and ReaderFreshReadout2752 568dd5bb9. Installed grid
source locations use b15134d40. The shared 4.7.5.2 uses the
original ready predicate and is unchanged.

## Leaf counts and eligibility

Use Sampling.tickets_mean for the indicator of a single projected y.
If L is the total ticket count and d the number of possible y, then
d times the fibre cardinality equals L. Positivity of L follows
from tickets_pos, and d is positive by hypothesis. The constant
fibre size n therefore gives a bijection with Y × Fin n. For a
fixed forward outcome x its fibre under this bijection consists
of exactly copies μ x tickets. This argument handles a zero-mass
outcome by the empty fibre. It requires the joint projection
including the table and both ticket indices.

For the leaf marginal first integrate later decorations in reverse
order, retaining the same source leaf on every branch. Each kernel
has total one even at failure. For a leaf z the sum of copies over
outcomes above z is consequently L times T.p z. The reordering
from Rows uses raw, table, private and R in that order in Pool,
with R = Fin n × Prefix. Move the old ticket and prefix outside
this count, multiplying both sides by their common cardinality.
For any test of the original residual index keep its inner sum
instead. This proves the forward_leaf application.

Take z at the decoded member, including on dead rows. Its fibre
contains the row itself. Thus T.p z is positive and so is the
mass of its key by nonnegativity. On the new live subtype the
usability proof is exactly the hypothesis needed with full to
deduce T.live. The other fields of fresh_usable_record reduce
along the generalized inverse link. No identification with the
old ticket is used.

## Common readout

For 4.7.5.2.4 use Template.room_of_prescribed on this new predicate.
The bound must hold for each coin and table pair separately. Equal
total numbers of live members do not supply it. For instance take
two live demands on one of two labels with one unit of capacity
per label. The total fits but the first label is over capacity.

At each i,j choose π by fillFallback once. Use the same π for
the fallback b and for Template.poolIndex. In the live case
reverse the placement equation on the active subtype. In the
dead case unfold b. In both cases reverse coin preservation on
the entire local pool. This is the pair of equations used at
SignLogInstalledGridCarrier2752 lines 231–238. Replacing the
predicate consistently leaves the product permutation at lines
204–215 unchanged apart from the spare width. Choose this width
after the new member type has been fixed.

In joint_readout apply physicalOfPool at p i j. Choose ρ by
Draw.free on this very B. For all w the two calculations are

    lastTable w = before (ρ w) = source (p (ρ w))
    coins w = coins (ρ w) = privateTape (p (ρ w)).

Thus the PoolReadout index is ρ.trans p. It has the orientation
inverse to the recovery in [BeforePool2752](BeforePool2752.md).
The statement supplies both witnesses at one B. If a consumer
needs the actual equation between their indices, retain these
constructed witnesses locally. Two arbitrary witnesses extracted
separately from the Nonempty conclusions do not carry that equation.

This verifies the application with the stated prescribed, free
and representation hypotheses. The generalized carrier, the
physical inputs and the downstream source comparisons remain
separate obligations.
