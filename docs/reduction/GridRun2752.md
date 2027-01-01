# One population for the reader grid

At 339386afd1, ReaderPopulationGates2752 lines 38 and 129 accept
a function G. The two equalities hΔ and hk identify the deep
reader and the key. They do not construct G. In particular a proof
of an implication at arbitrary G may survive even when the set of
admissible installations is empty. Use the place route in ReaderGridPPop2752 line 38 at the
installed callers ReaderPopulation2752 lines 146, 287 and 372.
It has the same name as the aggregate declaration in
ReaderPopulationGates2752 but requires hε and hKb per exterior.
The parallel off-table pair also shares a name. The off route additionally needs T₀ and Inst with the
off-table conditions in ReaderGateOff2752 lines 195–210.

## A check on joining separate witnesses

For common row type X and key map k, suppose two implementations
give observations f and g. Equality of their individual marginal
laws is insufficient. On two equiprobable Boolean rows, keep k
constant, take f to be the input and g its negation. Both marginals
are uniform while no row satisfies f = g. In particular neither a
physical table marginal nor a conditional free word law may silently
replace a pointwise placement identity.

Here is a sufficient transfer rule when auxiliary records only
refine a common finite population. Use Mathlib with Finset sums.

    theorem pushRow {X Y : Type} [Fintype X] [Fintype Y]
        [DecidableEq Y] (π : X → Y) (μ : X → ℚ) (ν : Y → ℚ)
        (mass : ∀ y, ∑ x, (if π x = y then μ x else 0) = ν y)
        (f : Y → ℚ) :
        ∑ x, μ x * f (π x) = ∑ y, ν y * f y

For each fixed x insert the sum over y of the indicator-weighted
mass times f y. The only nonzero candidate is y = π x. Interchange
the two finite sums, factor f y out of the sum over x and apply
mass. No division by zero or support assumption occurs. For
dependent data one must first identify the row fields on support.
If an observable on X agrees with the pullback only there, every
other weighted term vanishes. This is an equality of totals. It
does not transport an unweighted pointwise premise at a zero-mass
row. For a usable row outside support give a witness separately
or restrict the population and redo the cardinality terms.

## Application obligations

Use a single physical draw with both key halves and the actual
private coins. At every usable point construct the record of
ReaderPlace2752 lines 105–126. ReaderPhysicalPlaces2752 §4 gives
the proposed quarter decoder, processed closure, examined menu,
grant test, residual owner and upper records. Use the deep
background and the actual completed table. Verify all shape,
selection, disjointness and Place obligations before applying
installedPath2752_place_pop. The construction must work on the
entire declared domain, including empty or inactive site lists.

For each usable row use the resulting Q and zavail for hD0, the
middle data and hid for hM, and U for hA. For the three summed
comparisons use D0 and H0, the middle *charge* and readerGamma
times Z, and A and Hu. The charge M and fee T here are distinct
from the middle record and the physical answer table G.T. Preserve
the same population in the launch hI, marker hK and link hL
bounds. Start with ReaderGridPPop2752 lines 93–101. Only after
proving the per-exterior marker bound may one sum and use hε
to get the aggregate at ReaderPopulationGates2752 lines 186–194.
See ReaderGateSuppliers2752 §5 at dd42e9cdd for a counterexample
to the converse. Where a refinement is used, apply pushRow
to both sides with the actual counting masses. Scale constants by
the same cardinality factor, including the unusable correction.
Do not replace readerGamma in eM by the budget's readerGamma'.

ReaderGridTransfer2752 §6 specifies the three laws. Prove CM per
exterior and key column with common usability. Prove PM including
unusable draws at every key, physical D assignment and coin prefix.
Prove FF on each supported usable schedule class with the entire
free assignment and suffix jointly uniform and the two fill
identities. Do not condition FF further on the exterior fixing the
suffix. These laws concern the same draw even though their
partitions differ. A proof of pushRow does not establish any of
the three mass identities.

ReaderMeasureProof2752 §6 names Uniform2752ReaderActiveMenu,
Uniform2752ReaderJointSpace and Uniform2752ReaderLiveProof as
transcription targets. None is a source path at this revision.
Equivalent declarations in other modules can discharge the census
items if they instantiate the stated physical inputs. An audit of
the interfaces alone does not validate those supplies.
