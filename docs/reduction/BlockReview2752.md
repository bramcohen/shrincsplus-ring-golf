# Review of the installed population inputs

Reviewed ReaderGateSuppliers2752 §§1,4,5 at dd42e9cdd and
NonceGridBlock2752 and NonceGridBounds2752 at b15134d40 and
5c2f51105. Population caller references use main 339386afd1.
Nonce source references use bramcohen/astra-w22-nonce b15134d40.
These are conditional applications on the **same** installed draw,
including its two key halves, horizon Q − 6 and actual placement.
They leave construction of the draw and the earlier estimates open.

## Hit counts, 4.7.3.1–3

On a usable exterior fix a column. For each of HitDQ, HitMid and
HitUp in ReaderGrid2752 take the sum over Fin N of the indicator
at that index. A witness i with i < N supplies a summand equal to
one. All other summands are nonnegative. In the absence of a
witness the left side is zero, so this also works at N = 0.
Set the three counts to zero off usability. This proves exactly the
three local inequalities in ReaderPopulationGates2752 lines 172–177,
also present in the block interface.

For the shared middle array one must check equality of counts.
Uniform2752NonceDrawCharge.drawMids uses middleCount with True
on the usable branch. Expand Uniform2752PlayerResidual.Mid and
Ask. The witnesses q, es, r, k, rel rearrange to q, k, es, rel, r
in HitMid. Both tests require the same run equality, cache miss,
decoder result and hidden hit. ReaderGridP2752.gridServiceP unfolds
to the service in that equality. The labels, tree, gate.M and
gate.hid come from this very draw. Erase True and identify the
summands in both directions. The off branch is zero on both sides.
Replacing the sum by one existential indicator could change two
hits into one. This audit does not supply the atom bounds of eM.

## Marker transfer, 4.7.3.7–8 and 4.7.5.1–3

Take the installed background b from the same population witness
as the source. In Uniform2752NoncePoolScope.unusableMass,
carrier_count applies to the auxiliary type including P.spare,
inhabited by P.hasSpare. The exact count of unusable exteriors
is lostMass times the cardinality of the expanded carrier. This
is hε with the same Us and ε. There is no key-half multiplier in
this equality.

Write A = 119808, C = 3115008 × 2^40 and H = 2^128. At every
column use ReaderAllowance.count from Uniform2752NonceAllowance.
After multiplication by A its value is star + A M + C ind(¬Us).
Summing over both halves gives the block equality row, including
C H² even at an unusable exterior. Summing the equality over
exteriors and substituting hε gives the aggregate right side
with C ε card(Ω₀) H². Thus a physical aggregate bound on A k
implies k ≤ the new total by cancellation of A. The multiplier
A floorQ is nonnegative, so weakening the launch bound preserves
its direction. This is the argument of Uniform2752NonceReaderInputs.inputs.
Conversely, summing the resulting block inequalities supplies hK
for the auxiliary count. The application in Uniform2752NonceReaderPopulation
takes the same b, drawStars, drawMids and runTrial.I throughout.
It assumes representation, room, trace readiness and supplier evidence.

ReaderPopulation2752 lines 227,274–289 allow this rational Kc
in both places. Line 146 instead fixes a marker representation
and uses extra pointwise premises. The proof gives no such
pointwise transport. For example with two usable exteriors and
M zero, let a single entry of the original marker on the first
exterior be 1 and a single star entry on the second be A. Take
all other entries zero. Aggregate equality holds but the first
block would require A ≤ 0 for the original marker.

## Link, 4.7.3.9

In SignLogInstalledGridCarrier2752, Template.flatten and link,
map ((r,h,s),d) to flatten.symm ((r,h,d),s). Inverting flatten
and exchanging the last two coordinates gives the inverse.
SignLogInstalledGridCount2752.ready depends only on the ticket
in r. On usable inputs link.symm now gives the member, h, s and
d in that order. Template.expanded uses d as suffix and computes
the gate from the member, halves, h and decoded s. The fallback
is immaterial here. Fixed exterior data therefore allow the full
tape count with the run recomputed for each d. Set L false on
unusable rows.

Apply ReaderPopSuppliers2752.hL_pop_of_preExchange with H as above.
The horizon bound N ≤ 2^127 and the cover, nonterminal and ordered
pair tape bounds are the premises from §5.9. In particular the pair
premise is for v < u and has coefficient floorQ² (h2_2752 + 3 h3_2752)
times the entire tape cardinality. Conditioning on later success
would change this premise. The conclusion has coefficient 6 N floorQ²
on card(Ω₀) H² as required. This checks the transfer only.

## Source selection, 4.7.5 and 4.7.5.4

On main the placement declarations at ReaderGridPPop2752:38
and ReaderPopulationGates2752:129 share a fully qualified name.
Likewise ReaderResidual2752:623 and ReaderPopulationGates2752:38
for the off-grid version. ReaderPopulation2752 lines 146,287,372
pass the count equality and block inequality. Select the block
declarations. A whole-word search for installed_population in src
finds its definition in Uniform2752ReaderPopulationPath, the two
calls in ReaderPopulationGates2752 and one comment in
Uniform2752ReaderPopulationGrid. Only ReaderPopulationGates2752
directly imports the path file. The two candidate omissions are
14319 and 8665 bytes, totaling 22984 gross. Neither is charged in
the frozen S size inventory. Incremental saving there is zero.
This is a source review with no integrated build claim.
