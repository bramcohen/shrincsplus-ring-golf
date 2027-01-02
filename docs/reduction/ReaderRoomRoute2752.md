# R.14.1 via the installed column law

## Scope and estimate

Use the source tree of [#623](https://github.com/bramcohen/shrincsplus-ring-golf/pull/623)
at f490388a8905af3ce8f8badea8637b0502dc5871. File names below refer
to that tree. This is a paper argument. Exact factors below are
identities from the displayed definitions. The estimated port touches
three interface modules and the construction of the rows. No timing
or size claim. The numerical bound is unchanged.

The object needed by ReaderConcretePopulation2752.back_phys_and_readout
is SignedRow.Room on the ordered population. The following gives it
without assuming invariance of a posterior weight on a live slot.
It uses ReaderColumnMaskOnly2752 from 8dd094861. The counterexamples
in [ReaderColumnInputs2752](ReaderColumnInputs2752.md) and
[ReaderColumnRepair2752](ReaderColumnRepair2752.md) still apply to
the old reasoning.

## Choose the decoder and the row before selecting a fallback

Use the parameters of Uniform2752NonceInstalledWinner.InstalledRows.
Set D = domain a Q, hb = bank a Q, C = paidBase hb input, F and T as
in ConcretePopulationSpec.F and (tg a Q input sel).T. Use that same
input and C in all four constant wrappers, in the selector type,
and in rowDecisions. The literal §5.4 correction in
[ReaderPosterior54Repair2752](ReaderPosterior54Repair2752.md)
is now implemented for the count in Uniform2752CertificateReader.
Use installedFresh and installedFresh_same. The latter applies
certificate_same with seed projection Prod.fst, InstalledPosterior.shift
and InstalledPosterior.seed_count. No additional count hypothesis is
needed here. The tag proposal and observation counts are separate.

Take dk = InstalledPosterior.decoded a Q input, flat =
InstalledPosterior.flat a Q input, prefix R = Tp (min 4 (Q-2)).
Use the transported member instance liftedMemberTab2752 for these
freshness and count proofs. In DirectColumn.FixedTickets T a R the
base function is

    base t = t.2.1.1

since t.2.1 is the raw ticket. In particular it ignores the ordinary
table, slot, tag, coin and prefix. On a moved row e the label is

    label (dk.dec e.2.1.1 e.2.2.1 e.2.2.2.2.2).

Here label takes the seed and the **full** salt functions. This follows
by reducing unshuffle and decoded in Uniform2752NonceFreshSplit.
Stripping the prefix keeps these three decoder arguments. Hence on a
member u this is exactly the label decoded at freshAtMember u, by
Uniform2752NoncePosteriorMatched and the definition of liftedMove2752.
No new sample is drawn for the column.

Take a single reference menu b, initial data d₀, owner inputs f and
reference point owner X of the types in ReaderColumnMaskOnly2752.
The choice of X is immaterial to the actual member's read replies.
For the R.12 game, first update d₀ by posteriorData with
e = freshAtMember, H = obsHead_fresh, A = the decoded salt, and G
the service-free game on a present tag as in
[ReaderStartRepair2752](ReaderStartRepair2752.md). Supply a total game
on absent tags. Then apply pinData with b to obtain d. This retains
the game and installs the decoded seed, full salt and the four base
predicates recorded, examined, keep and fixed. In particular the five
fields of MaskFields for d hold by reduction. If H starts at the low
92 bits of A, writeStart A (H.1) = A by division with remainder by
2^92, pointwise. Thus the salt installed by pinData also gives that
start. This start condition must be checked for the actual H. Rebuild
the ordered cache **after** pinning the seed.

Write O = orderedData d (offerInputs input f). Since orderedData changes
only cache and quarterExam and computes both from the row and owner
inputs, ordering O again with those inputs gives O by reduction. The
pinnedReads variant takes f = pinnedReads f₀ and uses pinnedBase_ordered.
The general construction does not force the replies to zero.

## Why the column count holds

Fix both halves. Split the full row type, including ineligible rows,
using splitRows in Uniform2752NonceFreshSplit. At fixed tickets and
ordinary table the joint decoder marginal gives exactly

    dk.N / (card SeedWords * card SaltWords)

slots per label. This is the uniform fibre cardinality in splitSlots.
The residual slot indexes that fibre. The seed marginal alone would
not justify this step. Keep the tickets, label and residual slot as
one coordinate B, leaving h the ordinary table. Compute M(B,h) by
AllRow.mask with the fixed raw table, X updated at the decoded seed,
b and the chosen column key. AllRow.stable proves the mask is unchanged
when h is overlaid on M. AllRow.safe excludes genuine writes from M.
Use DirectColumn.physical, which installs the genuine words, and
physical_commute. In particular one may not write the same seed at
two different operands merely because both queries decode as seed.

Adjoin an independent table z. Interchange h and z on M(B,h), keeping B.
The mask at the image is the same, so applying this interchange again
recovers both tables. Next apply exchangeGenuine on B and the first
table and undo the split. These maps are permutations. By commutation,
the original table observable after the permutation is

    overlay (M B h) (physical B h) z.

Here physical B abbreviates the specialization in freshCoordinates.
The coin is preserved. Counting preimages of (coin c, table y) gives
the original row count at (c,y) times card (Tables D), exactly the
law field of SignLogInstalledGridColumn2752.ColumnLaw. The extra
factor is the unrestricted second table. Precompose with the lifted
permutation on rows, which preserves the coin. No condition of
eligibility was imposed during this count.

Only the live_eq field compares this sample to the actual plan.
AllRow.mask_fields permits different one and two replies. Indeed
projecting single and pair candidates to sources removes the reply
words, including the empty pair branch, and Match depends only on
the sources. AllRow.memberMask now gives the actual mask using the
four pinned predicates. AllRow.memberFixed identifies the physical
table off that mask. On the mask both overlays use z. Thus
orderedMaskColumnLaw supplies Nonempty (ColumnLaw ...) on directPlan
hb Q sites O. Apply ColumnLaw.room with n = Q-6. By unfolding
directPlan and SignedRow.Room this is exactly

    SignedRow.Room (directRows O hb) Q sites.

The image of an eligible row under the interchange need not itself
be eligible. The all-row count and the restriction of live_eq to
eligible rows are what allow this. This argument proves the required
capacity without asserting the old shifted_live statement.

## Consumer changes and gaps

* In ReaderConcretePopulation2752 keep the fields through d. Replace
  projBase through hfix by a field giving SignedRow.Room (directRows d hb)
  Q sites under the lifted member instance defined from fresh' and same'.
  Inline its parameters as in the d binder. Retain tagRow_fresh through
  complete. Remove the derived fresh-template colLaw and its axiom query.
  Keep the exact statement of room and project the new field. The
  construction back_phys_and_readout then continues to use a single
  fallback for both physical transfer and readout.
* In Uniform2752NonceInstalledWinner.InstalledRows replace live_fresh
  through hfix by that same field specialized to installedFresh and
  installedFresh_same. In installedPopulation pass it through. Instantiate
  the data field with O and use the preceding proof for this field.
* In Uniform2752NonceWinnerSpec.winnerSpec replace the hmask and hfix
  updates by the room proof. Apply winnerRoom_iff.mpr and rewrite
  orderedData S.d (offerInputs input f) by ordered. The goal is S.room.
  This supplies room on the actual winner. Recompute its fallback,
  Wins and reached catalog. No equality of the two fallbacks follows.

These are proposed interface changes. A concrete proof of the old
InstalledRows.preserved is not supplied. The route leaves the external
certificate statement unchanged. It requires the other Reader obligations
for this same pinned data and winner, in particular compatibility of the
reference predicates with release, the observation and tag counts,
visible desk feasibility, and completeness. Those are gaps. No equality
of arbitrary caches, no identification of Wins with a decoder and no
pointwise relationship between different choices of fallback is used.
