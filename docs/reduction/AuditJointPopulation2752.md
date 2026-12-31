# Common population audit

Conditional pass for ReaderJointAssembly2752 at 1f8852536 and
NonceJoint2752 at a2bd37aba **after the carrier correction below**. This checks the assembly given the
local laws, including the joint decoder, physical template,
focused source bound and the revised return and release arguments.
It does not certify those inputs.

## Carrier correction and gate construction

The instruction in NonceJoint to take the whole LocalPool as Ω₀
fails literally. LocalPool indexes the fallback. At a2bd37aba
ReaderInstalledCompiled2752.installedDraw unfolds through
ReaderInstalledExpanded2752.draw to Template.expanded. Write
P for plan (compiled rows Q) sites and n for Q−6. Use P.space n
for Ω₀ throughout. In SignLogInstalledGridCarrier2752 the map

    P.flatten n : P.space n ≃ LocalPool (Rows T a D R) D n × P.spare

shows the missing factor. Even a single local index with two spare
choices gives two points instead of one. More generally the sizes
differ for any nonempty local type and spare size greater than one.
The fallback is b (P.flatten n w).1, which is constant on each
spare fibre. The completed table can depend on the spare through
P.decode, so discarding it before comparing arbitrary tests is
unjustified. For tests independent of the spare, summing it out
multiplies numerator and denominator by its positive cardinality.

At a live w write (u,z,s,d) = (P.link n).symm w. By expansion
the common data are P.layer u, P.tree u, P.labels u and d.
For each i,j take

    fullGate (P.gate u i j) (swapCells z (P.decode i j u s).2).2.

The plan is GenuineSource.template in SignLogInstalledGridColumn2752.
It installs recordAt u on key i j. Its hd and hk proofs are
reflexivity. fullGate updates only the answer function and proof
of placement. Hence the same hd and hk prove both comparisons
on the actual usable subtype. They need no agreement of the two
completed tables. In particular they do not need ColumnLaw.

To supply the record use the transported member of section 4 and
the signed rows of section 5. ReaderInstalledCompiled2752.compiled
adds rootCells to keep and fixed, and sets the tree using coinAt
and packetKey before any column choice. ReaderInstalledExpanded2752
uses prepare and atHash at the member's ordinary table.
ReaderInstalledSource2752.source uses Menu.ordinary there.
ReaderInstalledOrdinary2752 constructs the four families including
the membership and uniqueness proofs, the live operand proof
and both shape proofs. Thus the inner comparison is conditional
on the actual signed row construction. In particular the revised
release rule must still supply a function on every history, even
those for which no read agreement is needed. This route bypasses
the snapshot Factory and its rebase field completely.

## The measure seen by both consumers

For a forward point x write p(x) for its probability, U for
the full external ticket set and c for a pair of key halves.
For any finite independent factors left outside the decoder,
hold their indices fixed initially and let U omit those factors.
The matching permutation and decoder multiplicity imply

    sum_e f(decode (π e), c) = card U * sum_x p(x) f(x,c).

Indeed partition by decoded x. The inverse permutation preserves
the cardinality of each decoder fibre, even if it changes the
eligibility of individual tickets. To restrict the sum to live
inputs multiply f by the decoded live indicator, since this is
exactly the original indicator at e. Sum over the held indices
and c afterwards. In particular an old live ticket need not
map to an old live ticket under π.

Applying the identity to the dead indicator eliminates starts,
ST and the selector by kernel normalization. Eliminating the
earlier decorations in reverse order gives the original key law.
Discarding zero atoms changes no sum. For a live joint atom,
retain the selector and the original leaf, even when two leaves
have the same key. Retain the starts and options until applying
ReaderSourceRows §3. With q = Q−2 the independent prefix length
is min 4 q. Its sum with Q−6 is q by cases on Q ≥ 6, so the tape
multiplicity is one even at Q = 5. The denominator in
[SuffixSource](SuffixSource2752.md) is the full exterior size
times the number of columns. Restricting to the live subtype
and then normalizing by its size would give the wrong answer.
For example one live atom among two equiprobable points has
mass one half, even if it is the sole live observation.

## The installed path arguments

At a2bd37aba, Uniform2752NonceReaderPopulation.readerPopulation
eliminates selectedPopulation once. Its witness b occurs in
both installedDraw and runTrial. Retaining b in that scope
also fixes the unusable mass and both allowance estimates.
The route with revised return evidence needs this same elimination.
There is no justification for matching b from two separate
existentials.

Uniform2752NonceDrawCharge defines drawMids by middleCount on
the usable branch. Uniform2752PlayerResidual counts Mid at
each index with True conjoined. Removing True and rewriting Mid
index by index proves equality for eM. A witness only suffices
for hM. Star has no cache miss test, while Mid does. Off the
usable branch both counts are zero. With all other charges zero
there, tag none gives fee zero and a false mark, so budget holds
there too. Keep the unusable term in hKb since the allowance
uses the full population. Its multiplier is 26 × 119808 = 3115008
before the factors for query count and columns.

In ReaderGridPPop2752.installedPath2752_place_pop the answer
and history occur together in so and signal. Apply
[ReleaseChoice](ReleaseChoice2752.md) to a fixed usable triple
with bad event gridIEP and Fail equal to I or L, then project
one chosen pair for both arguments. Agreement includes index N.
The remaining summand is literally the fee plus the indicator
of the mark for the same tagged service. This last identification
requires the joint observation count above. Neither a marginal
over options nor a separate successful verifier history suffices.

## Recheck

NonceJoint2752 at 40047e9e7 incorporates the correction. Its map
from the pre-exchange product first moves the suffix next to the
table and then applies the inverse of flatten. The opposite
map takes flatten and restores the spare next to the table.
The inverse identities follow by projection. In particular
the live inverse link returns the original suffix. Conditional
pass on that revision without further carrier changes.

## Replacing the global release premise

Conditional pass on NonceSplice2752 at ffa5d0298. The relevant
target is the last argument of the RunGrid constructor in
Uniform2752NonceRecipe.assembleGrid. It asks for LocalFacts.
The old argument book there has type Recorded and is used via
replayRow. One cannot simply instantiate that argument after
replacing the release rule.

In preOrigin the release equation supplies the rel projection
only. The packet proof uses values, bank membership, pulledEq,
coeff and pack. Likewise in upperTransport the only use of
origin.release is the final tuple. On chain cells the read uses
Presc on the chain branch and origin.packet. Deleting the
release component from both records thus preserves the operand
comparison. At the LocalFacts constructor use the old-release
auxiliary menu of NoncePriorRelease for the target observation,
retaining the middle restriction. In Uniform2752NonceClassify
both source and target range strictly below stop, as does write.
Only retain needs a comparison at other places independently of
that index. It compares kept status, and needs the two active
implications from the actual cache comparisons. The restricted
hit implication therefore suffices given those comparisons.
This does not construct equality of release functions.

With that RunGrid in runPopulation the activity proof at the
end of countedPopulation is unchanged. A first index at an
unusable row contradicts clear by trialOff. At a usable row
the rank witnesses yield the two inputs of fromCache. For its
last premise rewrite unkept first by trialKept, then by the
active equation of the supplied cache. This still requires
RankEvidence, the supply and the exceptional count. In
particular no assertion about a projected input constructs its
own rank witness.

## Arithmetic recheck

Pass on NonceArithmetic2752 at bb95979dd. The three factors of
Spare have sizes 2^7, c and 2^64. Thus atom = c / 2^185 and
fee = 2^(-128) gives atom / fee = c / 2^57. Using
131 c ≤ 2^64 + 130, the final comparison with 63/64 reduces
to 128 × 64 × 130 ≤ 61 × 2^64. The exponential estimate uses
the assumed moment and exp 1 between two and three. It does
not follow from singleton probabilities. Recomputing the
sector subtotals before multiplying by width and eight gives
640, 304 and 234 respectively. The maximum is 119808, agreeing
with Width.budget_le. I also obtain 107139301376 places,
15815577600 for the residual factor and 3115008 after the
26-fold allowance. The stride and address calculations retain
their common base hypotheses. The horizon bound follows from
antitonicity of truncated subtraction in the subtrahend.

## Sorted cache and inactive ranks

For the amended NonceSplice at 9a225f02b replace the stronger
rank premise above by InactiveRanks. The order matters. The last
lines of Uniform2752NonceInactiveCount.inactivePopulation first
derive inactivity by unkept and trialKept. The very same proof
is the extra argument to links and, after rewriting the active
equation, the missing input of fromCache. This argument requires
no evidence on active ranks. Reuse that tail after constructing
RunGrid directly. The claim remains conditional on the supplied
cache and comparisons for these particular sorted rows.
Construct the menu source directly and keep the rebuilt signing
field. The old returnRows definition invokes scanRows again,
so its use would require an additional equality of caches.

## Resource arithmetic for section 5

Pass on NonceResourcePlan2752 at f6b0ab195 as an accounting
scenario. Recounting git blob sizes at 16bdc0301 gives 211 nonce
files of 770413 bytes and 418 files of 1752102 bytes under the
second broad filter. The narrow group adds NonceCoverage,
ReaderReleaseRows, ReaderReleaseTrace and ReaderVerifierRelease
at 3349, 4694, 5071 and 8174 bytes respectively. Three of these
already occur in the broad second filter. The inventories are
alternative counts. The narrow excess over 524288 is 267413,
or 200728 after a 66685 byte saving. The timing proxy in seconds
is 69429 × 215 / 2100, giving an excess over 490 of
6618.207142857… before further additions. A fixed ordering of
groups assigns a shared path to its first incident group once.
This partitions source bytes but says nothing about the peak
resident set. The 4096 MiB residual requires the two slot bounds
and all remaining charges to hold simultaneously. No estimate
here supplies a final resource measurement.

## Presence in the installed history

Conditional pass on NoncePresent2752 at 12c869b3a. In
ReaderVerifierRelease2752 the present field is an implication
to equality at the salt and message of the very same decoded
object. The actual answer a supplies y = a.toFin. At the low
byte 3 message query, membership in D, attachment and Keeps
give H q = h q by ReaderInstalledMessage2752.message_eq. For a
restricted trial use the domain equality first. With pick
returning p, R9aPaymentPlace2752.read_pick identifies the
digest place. With held accepted p from the recovered HT0 issue
the table bind reduces to some y. If held is false the bind
instead returns none, even with the identical read. The
independent earlier activity witness matters here.

Use the terminal history as allEvents in ReaderGrantClosure2752.
The suffix relation follows by induction on later transitions.
A step either preserves the list or prepends an event. Apply
grant_mem at the actual strict table and this suffix. The
result uses the gathered set of the terminal history, and
requires neither uniqueness of digests nor a change of profile
or cap. In the Installed writer field instantiate the exact
steps from (rows actual).steps actual. Equality of the two
lists alone would leave the dependent steps unspecified. These
checks assume the recovered upper outputs, the local panel
comparison and the remaining rows and writer proofs.
