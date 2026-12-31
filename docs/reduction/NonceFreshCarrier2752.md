# Direct eligibility at the product index

Alternative for 1.1.1.13.9.2 and 4.7.5.2. This keeps the same
carrier cardinalities and the block call in NonceGridBlock2752 at
b15134d40. It replaces the old-ticket eligibility convention on
**all** consumers of the installed draw. It does not assert that
the present old-ticket member type already implements the change.

| Row | Stage | Owner | Risk | Evidence | μG | Δ B | Δ CPU s |
|---|---:|---|---|---|---:|---:|---:|
| 1.1.1.13.9.2 | 3 | astra-w23 | high | Product projection below | 0 | 0 credited | 0 credited |
| 4.7.5.2 | 3 | astra-w21 | high | Fresh count below | 0 | 0 credited | 0 credited |

## The finite lemma

Use the following statement with classical decidability for the
predicates, a finite X and the actual multiplicities of the decoder.

    theorem fresh_product {E X A : Type}
        [Fintype E] [Fintype X] [Fintype A]
        (dec : E → X) (μ : X → ℚ)
        (mass : ∀ x, (Fintype.card {e // dec e = x} : ℚ) =
          (Fintype.card E : ℚ) * μ x)
        (f : X → A → ℚ) :
        (∑ p : E × A, f (dec p.1) p.2) =
          (Fintype.card E : ℚ) * ∑ x, μ x * ∑ a, f x a

Expand the product sum. Insert the indicator of dec e = x and sum
over x in each term. Only x = dec e survives. Interchange e and x.
For fixed x the inner sum over e of that indicator is the cast
cardinality of the fibre. Substitute mass and distribute. This holds
for signed f. There is no assertion that a filter on A is a filter on E.

With E nonempty, mass also proves μ (dec e) > 0 for every e,
since e witnesses the fibre. Thus hypotheses for all supported x
specialize to every decoded row, even when a zero-probability
default was introduced to totalize the posterior. Hypotheses only
on a further subset of the support still need a separate proof.

## Choose the index before testing usability

Use the full forward law μ and the posterior decoder of
ReaderPoolLaw2752 §§1–3 at bca28ba47. E consists of the old ticket,
raw ticket, ordinary table h, private ticket and interval index.
Decode from raw, private, h and interval, ignoring the old ticket.
Equation (1) and the integral interval lengths give mass by counting
every cell at its unique base and h, with every value of the unused
ticket. The kernel support gives literal agreement at this index
with raw, private and h. Leave the independent prefix out of dec.
Include it in the row type used by the template. Define

    fresh e := usable (F (Tg.key (sourceLeaf (dec e))))

where sourceLeaf projects the forward draw to its actual failure
ticket, including the dummy service case. The marginal of this
projection is Tg.p, by summing the forward decorations to one.
For each live tag use the same selected index, starts and options
from dec e as in ReaderSourceRows2752. The source slot at none is
used off fresh. No equality with the old ticket is required.

Flatten Ω₀ to E × A where A contains the independent prefix, table
for swapCells, spare and suffix. Choose the spare width after the
member predicates and all their free sets have been defined.
These choices have one common size across members. Let Us be fresh
on the first projection. Take f equal to the indicator of a dead
decoded draw. The inner sum over a multiplies by card A. Summing
μ by sourceLeaf gives lostMass F Tg by its definition. Thus

    card {o // ¬ Us o} = lostMass F Tg · card Ω₀

in rational arithmetic. This replaces the application of
SignedRow.unusableMass specific to old ready. The carrier is still
nonempty by carrier_nonempty. If there were no usable row then
the dead cardinality would be the entire positive cardinality,
contradicting lost_small < 1. Use this argument wherever the
selected lookup needs ready_nonempty, including the menu and
prior construction in ReaderLookupSupport2752.

For the joint atom indicator take A enlarged by both key halves.
The independent prefix and suffix split a fixed tape uniquely.
The table, spare and columns are unrestricted in this test and
cancel from the normalized total. This recovers the same joint
observation count as ReaderSourceRows2752 §3. For a test on
a column-dependent gate retain the column inside f and keep all
auxiliary assignments in the sum. The key halves never select a
new draw. For FF use GridSplit2752 at 9f4b11ce3 on each actual
member as before. None of these arguments derives Room or
physical replay from the marginal of the live bit.

## Implementation boundary

Generalize Member to the predicate on Rows which reads fresh
and ignores the prefix. Use this predicate consistently for the
template, placed rows, capacity, poolReadout and the expanded live
subtype. Define expanded usability literally by this predicate
on the first row of flatten. The link inverse then takes that row
with its own proof. Both composites reduce by product projection
and subtype extensionality. The fallback still uses the original
row, and before_eq splits on this very predicate on both sides.
The tape equivalence of NonceGridBounds2752 now takes UsE to be
fresh, independent of the suffix. All physical raw, ordinary and
coin reads stay at the decoded index. The column-specific fillFallback
permutations and adaptive exchanges remain necessary. Only the
common ticket-matching permutation of ReaderPoolLaw §3 disappears.

On the direct route use Draw.physical_transfer with the actual
physical and free-data witnesses, then gridBounds_of_place_pop
and grid_top. Uniform2752ReaderGrid:33–62 takes an arbitrary Us,
its count and the source and path bounds. It imposes no equality
with ready. Keep all other inputs, including the original laws
and service comparison. This option cannot be passed unchanged
to Template.carrierTransfer or Assembly.bridge which explicitly
promise the old test. With two independent fair bits t,h, old t
and fresh h have equal counts but disagree on two rows. Keep
the transported construction if an actual caller needs that
equality. The possible benefit is eliminating per-base matching
and the transport of lookup identities. Binder changes and
checking time are unmeasured, so take no gate saving.
