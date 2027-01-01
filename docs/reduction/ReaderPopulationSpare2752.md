# R.13.7 — one population, two choices of the charge and a spare

Definitions measured at a26965a5ae and 6da9a4a45. Constants are
exact from ReaderPopGate47_2752 and ReaderResidual2752. Paper
application conditional on the shared source evidence. Use the
normalized Calls arguments in #590 throughout.

## Preserve the sample space

Put N = Q - 6, Ω = S.P.space N and B = S.P.expanded N S.back.
This is the installed draw of S.rows. Use S.readout with this exact
back. installedPopulation_51 returns a choice for scanned rows. Its
existence does not identify that choice with S.back or S.readout.

There is a type mismatch in the local-pool application at the end
of ReaderInstalledSuffixBill2752. LocalPool E D N is E × Tables D
× Tp N. The expanded carrier also contains P.spare. Template.flatten
is an equivalence to LocalPool × P.spare, not definitional equality
with LocalPool. Even the association of the row components changes.
The direct application to S.B.usable and the proposed tuples in
hUsE and hcovL cannot be justified by reassociation alone.

## I and the charge

Use countedPopulation with S.rows, sites, S.back, trials and the
split, identity, shuffle, seed, cover, raw and secret of PoolReadout.
Use S.readout.index, destinationAt, secretAt, commonCoins, bank,
messages and directScan. Supply the upper basis and origin on that
index, directCache for the agreed supplier, its dependent RankEvidence,
IssuedEvidence on the same rows and S.count at lostMass. Put π equal
to the projection there and K equal to places π on the marked
clearIssue of runTrial.

If retaining K, take the first projection as hI_pop and use
WalkGates.drawCharge_at on the copies from runCopies at each ω.
On unusable ω each place count is at most 26 times 2^40, and
119808 times 26 = 3115008. On usable ω use the pointwise paidBound
before summing halves.

There is a shorter route since the requested Kc is rational and
the two inequalities are its consumers. Use both projections of
countedPopulation in PopGate47.ReaderAllowance.inputs with k the
total of K, mass = S.count, star = drawStars B, mid = drawMids B,
live = B.usable and I the trial indicator event. Choose Kc instead
as ReaderAllowance.count, namely

    (star + 119808 M + 3115008 * 2^40 * ind (¬live)) / 119808.

The second projection bounds the total of K by the total of this
new function after cancellation of 119808. Multiplying by the
nonnegative coefficient in the first projection proves hI_pop
for Kc. ReaderAllowance.row gives hKb with equality for each ω.
There is no inference from an aggregate bound to pointwise control
of the original K. Changing Kc is essential to this alternative.

## L on the actual grid

Replace the local-pool fields by those of PopGate47.hL_pop_of_template.
Fix e = (row, replacement table, spare) with eligible row and both
halves. The variable d ranges over Tp N before exchange. Evaluate
L on (S.P.flatten N).symm ((row,table,d),spare), exactly tapeEquiv.
Usability reduces to eligibility of the fixed row. The bound on N
follows from hi. Take L false on unusable exteriors.

For each i take the nonterminal exception at i. The sufficient
single_word input is a unique gate and a word fixed before the
read, with the update implication of ReadAfter. Use first_bound
at floorQ squared. For v < u take PairEv to be the union of the
double event and the three triple events. Use paired with the
first and second ReadAfter witnesses in temporal order. One factor
is the singleton rate, the other is card_target2_le or card_target3_le
after identifying the target. For triples allow either temporal
order. Reindex Words by BitVec.ofFin and toFin where needed.
Summing the four indicators bounds their union by

    card (Tp N) * floorQ² * (h2_2752 + 3 h3_2752).

This supplies the tape hypotheses given those local read tests
and their cover. hL_pop_of_template sums them with the spare held
fixed and then summed over, giving the required multiplier
card Ω times 2^128 times 2^128 times 6 N floorQ². No independence
of link events from the suffix is used.

Open are the installed cover and update implications, including
the unique gates and actual target identities, and any unsupplied
source, rank or issue evidence above. The carrier repair and charge
choice alone do not establish those facts.
