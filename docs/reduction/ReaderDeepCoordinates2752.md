# R.12.4 and R.13.3 — independent deep words in the seeded population

Paper at f490388a8905af3ce8f8badea8637b0502dc5871 with #667, #680
and the data of #684. Constants and coordinates measured from
ReaderInstalledDeep2752, ReaderInstalledDecode2752, ReaderPosteriorWeights2752
and Uniform2752ReaderDeepLaw. Equalities below are exact. This
derives the full uniform word fibres for the input observer at the
installed count. It does not condition on a fixed visible tag.

## A further permutation used only for summation

Write H for the ordinary table, h its extension, S the seed and
Y = V_r (phiShift S H). Deep queries are in D by Bank.included.
By encode_eq and cell_inj they are injective in the pair of
location and operands. They have byte 231 and row at least two,
so are neither quarters nor classified chain queries. Consequently
Y and H agree there, and the installed U S h can equivalently
be computed on the extension of Y by labels_eq.

For each location l with form neither seed nor out, exchange on Y

    deepQuery (l,(0,0))  ↔  packet (U S h) l.

Use the identity on equal ends. These exchanges are disjoint by
cell_inj, so simultaneous precomposition produces a table T.
For every l define

    a(l) = S l                          if form l is seed,
           0                            if form l is out,
           T[deepQuery (l,(0,0))]        otherwise.

The defining equations reply and unfoldU give

    reply S h (U S h) l = a(l),
    U S h l = deepOperand l (a(l)).toFin.

These formulas also prove invertibility. From S,T compute the
displayed labels, then perform the same disjoint exchanges to get
Y back. Thus the map Y ↦ T at fixed S is injective and hence
bijective on the finite table space. This inverse is explicit
even for unused cells. Compose with the inverse of #680 to
recover H. This is not another change to the decisions argument.

Every location μ selected by miss has form other than out. The
installed siteOK is True. A unary input has degree at most cap,
and at cap the location is a pair if the row is below 45 or the
seed on row 45 (cap 35). A pair input has degree zero. All caps
are positive by Uniform2754TransportBottom.cap. Quarter locators
also have degree zero, row two. Thus for each tested μ the word
a(μ) is a genuine coordinate of S or T, never the constant branch.

## What is fixed on varying one such coordinate

Hold raw r, all other S,T coordinates and the remaining decoded
payload (salt function, auxiliary key, dummy words, optional fibre)
fixed. Hold coins, suffix and all independent replica indices
fixed. Let a(μ) vary. All deep labels except possibly μ are fixed.
The reconstructed Y agrees outside deep cells. Indeed the exchanges
touch only deep cells, and T agrees elsewhere.

The failure fields calculated on Y are constant. For the upper
rows use the expansions of Step.tag and Step.next in #682, now
simply comparing two tables: tau sees only classified endpoints,
J_HT3 and the three upper blocks are Direct by #681. Induct down
the three selections. For the owner the whole leaf restriction
agrees since deepAway in NonceSnapshotDeep excludes every deep
query from that row. Thus Uo₀.t and nb agree. Apply the field
membership equivalences of #678. No condition on the fixed part
of layoutDeep outside the actual reads is needed.

The ordinary tables agree outside deep and quarter cells. In
detail V_r.symm maps the two Y to tables still equal off deep.
To see the classified part, the forward map on classified coordinates
depends only on those coordinates by #680 and is injective there:
extend any two inputs by the same unclassified values and use full
injectivity. Hence so is its inverse independent of the unclassified
values. All other coordinates are fixed by V_r. The remaining
inverse quarter shift changes only quarters. In particular the
message words, mixed, normalized top scan, signing pair and
packetKey agree by #668's scan argument (all relevant hash cells
are classified or Direct). So too do carryOfTop, the point decoder,
the observed digests, usability and the game selected from the
physical scan and the failure fields. The refined tag can change
in its seed or spliced table component. In particular this is not
a fibre of the map to the whole tag.

## Counting with decoder slots

Use the full sum, after moving members by liftedPerm2752 and
retaining their independent factors. Group the decoder slots
at each raw,H by their full payload. Their multiplicity is the
common denominator times posteriorProductWt. Equivalently, pair
slots inside each nonempty group by their rank in the increasing
Fin order. No equality of the literal decoder indices is required.

At fixed raw, summing over H and payload permits the preceding
change (S,H) ↔ (S,T), leaving all remaining payload fields fixed.
The weight in ReaderPosteriorWeights2752 is the constant reciprocal
of the product of four cardinalities times posteriorOptionWt at
the usable bit, decoder and observed words. In particular S
enters the nonconstant factor only through those inputs. They are
constant by the preceding section, **also when μ is a seed**.
Thus each slot rank present at one value of a(μ) is present for
all 2^256 values. The same is true on restriction to usable rows.
The independent prefix, suffix, spare and halves may simply be
carried along. This proves UniformOn for a(μ).toFin on each
nonempty such group, provided the installed count uses the
seeded decoder with the stated row multiplicities. One must
transport observers that depend on the numerical slot index
separately. In #684 the row inputs are functions of the decoded
data and the common catalog, with no separate slot test.

## Conditional hit bound

At a fixed suffix step partition by tested location μ using the
first unavailable side of ReaderExposure2752.dqRead. Suppose
that whenever one member of a μ-group selects μ, all members
select μ with the same supplied operand and same kind of test.
This is a prefix stability premise, **not** a consequence of
uniformity. For a deep call apply deep_law with the word just
constructed and use unfoldU for its cover. At a quarter the
tested location is row two degree zero, so the label is the
ordinary encode of Menu.label and the ordinary word test applies.
The two quarter branches are disjoint by availability. The deep
and quarter cases are disjoint by row. The prices are floorQ
at output (45,34), rateV at (45,33), and m otherwise.

Sum the group inequalities at each μ, charging only groups which
select μ. At a step a copy can be charged for at most one μ even
though the partitions for different μ are different. Then sum
over steps. This bounds D in #686 by the sum of the stated live
prices, since an existential hit is bounded by the sum of its
indicators. No restriction to copies surviving earlier hit tests
is used. Proving the prefix premise for all responses, especially
the chosen catalog, and the other population bounds remains open.
