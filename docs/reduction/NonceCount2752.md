# Counting on the physical PM grid

Continuation of NonceRun2752, Counting the projected menu. All
counting measures below are unconditioned unless a specific
projection fibre is indicated.

## Exposure of a single comparison array

Take a fixed embedding of the array's finite input set I into
ring packets in D. On a completed destination z keep the base
and the destination table with just those packets zeroed. Write
A z for the restriction to those cells. Apply grid_pm with the
predicate that the kept data equal a specified t. This predicate
is stable under replacement at all the packets by function
extensionality, separating image and complement. With g equal
to a point indicator every restriction has the multiplicity of
the zero restriction. Regroup any sum of real weights by the
restriction to get the identical formula over the reals. This
derivation does not assume product structure after a success
test, nor does it replace the stored destination by an earlier
table in the exchange.

Consequently if a real-valued function has sum bounded by that
of another on each fresh array at every fixed t, their sums
over all copies satisfy the same inequality. It suffices that
for each nonempty fibre one may choose the two test functions
there, since empty fibres cost zero. In particular any event
included fibrewise in a test of fraction at most r has count
at most r times the population. This gives a common transfer
lemma for row moments, occupancy and clipped exposure.

## Conditional means on a full independent array

Enumerate the input set I by indices 0 through n−1. For F on
word arrays put R_i(z) equal to the average over an independent
array t of F applied to the prefix of z of length i and the
remaining suffix of t. R_0 is the constant average and R_n = F.
The expression changes with the prefix alone. Suppose changing
one coordinate j changes F by at most c_j. Couple adjacent prefix
lengths with the same t. The two arrays differ only at i. Thus
the absolute difference of the means is at most c_i by summing
the two signed inequalities.

For any weight g depending only on the prefix of length i,
sum g(z) R_(i+1)(z) over z. Exchange coordinate i between z
and t. This is an involution, preserves g and converts the
spliced input to the one for R_i. The double sum therefore
equals the sum of g(z) R_i(z). Take g(z) equal to the exponential
of scale times R_i(z) minus the scaled initial mean. Distribute
the difference and the constant scale to obtain the centered
identity of clippedTail. This uses no tail independence after
testing previous equalities. Use the existing clipChange bound
for the single-coordinate constants.

## Mean and clipping

Use the two-coordinate involution from NonceRun on any finite
index set, including the current row. In the equality count use
the sharper bound 63 fee / 64 on atom. For each i,j the weighted
test has expectation at most (63 fee / 64) u(i) w(j). When i=j
the test is zero, otherwise this follows by the two-coordinate
estimate and nonnegative weights. Sum and use that each weight
vector has total one.

To compare with the clipped statistic, multiply the two bucket
sums for each output y and interchange finite sums. For a fixed
pair i,j the inner sum over y has only the possible term y=g(i)
and that term occurs exactly for g(i)=g(j). Subtracting the
diagonal therefore gives offDiag. Clipping decreases each of
the two nonnegative bucket masses and keeps the subtraction
unchanged. Thus the clipped mean satisfies the same upper bound.
Combine with the prefix calculation to obtain the 2^(-4095)
exception fraction for the clipped test.

When each output bucket has size at most 2048 and both vectors
are light, each mass is at most 2048 times 2^20 fee, exactly cap.
Clipping is then the identity. For each fixed output y apply
bucketMoment with hit a := project a = y and p := atom. The
two bounds are the singleton atom estimate and n ≤ 2 times the
alphabet size combined with atomBounds. Apply occupancyTail.
Outside the per-output exceptions and the clipped exception the
unclipped offDiag is at most fee.

## Backward image counts

For a fixed target label start with its singleton. In reverse
application order take preimages through the rows of the prior
composition. After i steps denote the resulting set by S_i(z).
At each step require only that S_i depends on the projection
erasing that step's row and S_(i+1) is the full inverse image
of S_i under that decoded row. In particular this holds if the
rows are fixed mutually disjoint injections into ring packets:
the earlier rows of the backward calculation all survive each
later erasure. No independence of the two backward paths from
one another is needed.

Fix the erased projection at step i. On its fibre let s=S_i.
The number of words projecting into s is at most the word count
times |s| atom. Apply rowMoment with input alphabet size D to the
test project a in s. Its exponent D |s| atom (exp t − 1) is at
most (1+2^(-56))(exp t − 1)|s| for nonnegative t. This gives the
preimageTail step by the preceding real sum transport. With at
most fifteen rows, the fraction of copies with |S_k| above
2^20 is at most 2^(-4095). A zero-length path gives a singleton.

For a path followed by an injective embedding into the current
row index set, each resulting index has at most one prior target
label. If that label is y the word fraction on the index is at
most |S_k(y)| atom by the same word count. Thus outside the bad
preimages the distribution is Light. On each current-row fibre
both input distributions stay fixed. If either is not light,
define the clipped event to be empty. Otherwise its conditional
fraction is bounded by rowClip. Occupancy needs only row size.
Apply the common transport, then comparison, then rare. A test
index can depend on the site, degree and the two possible fixed
opposite inputs. These are union indices, not random restrictions
of the fresh rows.

## Ordered grids and all comparisons at once

Use MenuRisk.Width.Test and its sector lengths for the owner
count at p. An index contains the owner, the sector among two
halves and four quarters, an ordered pair of distinct ranks, and
the position in the chain. Define repeat by existence of Width.equal.
Apply Width.prior and MenuRisk.earliest to get an equality with
distinct input. This descent may go from a half to a quarter.
Width.tests and budget_le give at most 119808 such indices for
each place. There are at most 2^37 places, by multiplying the
four widths 512,992,512,412. Index exceptional arrays by place,
test and two opposite labels. Some indices need no array. Even
including them gives at most 2^37 times 119808 times the square
of the alphabet size, below 2^320. The event bad is existence
of a failing comparison at any assigned index. Apply rare using
Comparison.price per populated index and zero for an unused one.

For each first test the remaining deterministic identification
takes one of two forms. A quarter at position zero implies equal
projections of the two different entries. Otherwise fix an
arbitrary tuple v, before replacing the two differing entries.
Choose the array indexed by the two opposite labels computed from
v, which therefore does not depend on the replacement a,b.
The two inputs are the prior path maps applied separately to a
and b, followed by their injections into this array. They are
distinct and have equal row outputs when the first test holds.
The array size may depend on the opposite labels. Apply pairSum
inside the fixed-v sum before using fresh, so no common domain
for two different v is needed. Outside bad its offDiag is at
most fee by definition. This gives the bound for this first
test, hence goodMap by the ordered index count. Here the word
tuple itself is the physical PM tuple, and the lists must be
evaluated as functions of the retained projection and this tuple.

### Realizing the comparison in the destination table

Use a port, an injection of the alphabet into ring packets, for a
single varying operand. For any injection of a finite set of addresses
erase those addresses in the destination, retaining the base. gridFlat
gives Flat for the indexed answers. Equality of two saved tables
implies equality of their answers at every outside packet by ring_inj.
Store each path as a list of ports, last read first. Pairwise disjoint
ranges within this list therefore give Backward.apart. After i steps
Backward.run is the right fold on the first i ports, since the next
port is appended to that prefix and acts on the argument first.

For the current read enumerate the union of the two ranges once, using
its finite cardinal n. The two inclusions followed by enumeration give
entry, and inverse enumeration followed by inclusion gives the packet
at an index. This works also when opposite labels coincide or the
ranges intersect. The union bound gives n at most twice the alphabet
size. Erasing this union preserves all earlier reads by disjointness
of each current port from each earlier port. No disjointness between
the two histories is used. Thus unequal requested packets with equal
projected answers give Comparison.hit by evaluating at the two entries.

At a quarter use the project of the nonce as position zero and apply
the unary ports of degrees 6 through 7-d for position d. At a half,
choose a differing child coordinate of the two ranks by the square
inverse identity. Begin with the seven unary ports of that quarter,
then the pair packet with the other operand fixed, then d unary half
ports. A first equality at quarter zero is direct. In the other cases
split off the last port. The remaining length is at most 14. Different
rows separate quarter from half, and different degrees separate ports
in a row. Rank order gives distinct tuple coordinates for the chosen
quarter. The opposite child has a different site so both opposite
tips are unchanged by either replacement. At a pair the negation of
same rules out equality of both operands. At a unary port it rules
out equality of the preceding labels. These are precisely the packet
inequalities needed above. Position seven of the half may be included
as an auxiliary comparison. Only the actual variable slots are needed
for the implication from a repeated cache label.

### Returning to the retained PM projection and cache

For a retained triple take the table in the third component and
read ring packets through the bank inclusion. The erased addresses
are quarter pairs, all at row one and degree seven. Every stepPort
has degree at most six and joinPacket has row zero. Thus injectivity
of ringQuery and induction on the unary trail give exactly the full
ordered labels for **every** replacement tuple, including at the two
child tips of every half. Define rep by repeatsAt on these retained
lists and use the physical catalog for bad. This proves rare and
goodMap independently of the owner cache implementation.

For activity the precise additional physical facts are success at the
first issued place and the following rank extraction for its local
variable slots. For each list there is one owner, sector and position
and an injection of list indices into that sector's ranks whose
ordered labels widen to the corresponding entries. This also permits
empty lists and lists in a different order. With no repeated test at
the actual tuple, equal entries imply equal ranks, by testing the
smaller and larger rank if they differ. Injectivity gives equal
indices and hence Nodup. Success and Nodup give cache activity.
A clear first issue must be usable by trialOff, and trialKept and
Supplied identify this activity with kept, contradicting unkept.
This deduction needs no counting assumption on the cache. Extraction
and success are genuine signer facts, not consequences of Supplied.

### From retained fills to ordered ranks

For an answer a let m be bits 64 through 127 and let r be the
remainder of bits 128 through 191 modulo 131. MenuChain.unpack
stores the low 64 bits, then m modulo 2^57 plus (r modulo 128)
times 2^57, then r divided by 128. The middle addition has
disjoint summands by or57'. Since r < 131 the last limb is at
most one and extracting its low bit loses nothing. Concatenation
in Fill.label therefore gives exactly wireLabel (project a).
Apply node_top or node_next to identify a with the answer to
Fill.input at the same degree.

For a fill with its initial answer w and row and site fixed,
assume the answer at each unary input of degree e below seven
is the table answer at that row and site with operand Fill.label
at e+1. Then at position d up to seven, Fill.label at 7-d is
wireLabel of eval on the unary trail of length d from project w.
Induct on d. The base is node_top at the initial answer. The
successor uses the preceding label by the induction hypothesis
and the unary answer identity at 6-d. This argument depends only
on answers for the eight actual reads. In a quarter take w from
the tuple at its rank. In a half take w from the pair of the
two quarter endpoints at the ranks given by Width.coord. Hence a
list indexed injectively by those ranks satisfies Extracts when
its entries are those fills at the common degree. This separates
the packet address and rank facts from the decoding arithmetic.

### Address of a fill

For a 64-bit word u the natural value of u shifted left 62
is (u mod 4) times 2^62, and for shift 63 it is (u mod 2)
times 2^63. In either case bitwise or with a lower field of
value smaller than the shift factor is addition. Use these
identities on the eight words of MenuChain.packet. In word five
the contribution from y.hi is y.hi times 2^62 since y.hi < 2.
This leaves bit 63 free for x.lo. That bound is essential, since
a second bit of y.hi there could change the low bit of x.
No analogous assumption on x is needed.

Weighting words by successive powers of 2^64, words three through
five give y.lo plus 2^64 y.mid plus 2^128 y.hi, shifted by 254,
and words five through seven give the analogous value of x with
x.hi reduced modulo two, shifted by 383. This follows by grouping
each low remainder with its upper quotient. Word two vanishes,
word one gives serial times 2^64 and word zero is the header.
Thus the query equals ringQuery on these operands, provided header
and serial match. In a unary read y is zero. Substituting base
256 + site times 2^14 + row times 2^26, adding 256e for the
unary serial or 1792 plus nonce times 2^32 for the pair, gives
exactly Ring.serial. A half right input is a previous unpack, so
its high word is below two. The initial quarter right input
requires the corresponding bound on the loaded child.

### Square lookup in the submitted image

The byte lookup for half rank i and child b reads 0xffb400 +
2i + b.toNat. The sign image starts its data at 0xff6000, so
the table starts 84 blocks of size 256 into the data. Strip
those blocks by induction on the block count before reducing.
For i in Fin 25 and b in Bool check the byte at 2i + b.toNat
against Width.coord i b by kernel computation on that suffix.
This checks all 50 entries including the change of side at the
corner of each square. initialState_sign_getByte_data then gives
the equality on actual sign inputs, using the submitted log image
and its layout and size lemmas. It transfers through equality
of memory at the aligned doubleword of that byte. Consequently
a half birth whose two quarter lookups read the table pulls the
two ordered child ranks, without assuming uniqueness of labels.

To form each cache label list enumerate a finite set of visited
ranks in a given slot once. The map from a list index to the
rank is injective by nodup of the enumeration, independently
of any collisions among its images. Replaying fills at the
enumerated ranks proves the value equation for Extracts.

### Successful physical offer at an issued place

Use the predicate Offered sk h p saying there is a Paid record x
with x.sk = sk, x.h = h and x.p = p, a prefix from the actual
initial state for x.m to x.t, and a ReturnedOffer from that paid
record. Only the original sign path is relevant. The existence of
a payment alone would also allow a failed visit.

For a successful sign reply use from_result to get the actual
terminal buffer, arrival and halt. A missing top contradicts the
halt by outerMiss. For a returned top follow the banked scan by
induction on the remaining number of indices 2^25-i. At zero
the live bound is impossible. At a miss advance the index with
live_cut, retaining the prefix. On a payment name x at this
dispatch. In the failure arm of paidSplit extend the prefix by
the failure and the zero return, then apply live_cut and the
induction hypothesis. In the other arm the current prefix and
ReturnedOffer are exactly the desired witnesses. Apply from_offer
to the continuation to the terminal buffer, and selectedPlace to
its salt equality to identify the place. Substitution into
Trial.AtPlace gives Offered at the requested place. All replies
are evaluated on the trial hash. A supplied cache must use the
physical success of its place, since an arbitrary cache can set
success to false independently of this path.

### Constructing the pre-column snapshot from the ordinary table

Supplied by itself does not imply BeforeColumns. For example,
install any cache on a menu whose operand is constantly one.
Supplied holds by Cache.installed, yet upperOperand at the zero
query is zero. The construction must set the upper fields of the
input to install. We do so before any secret column is chosen.

Let x be the ordinary extended table, r the row's coefficient
table, and y = mix (rawRef r) x. In every class k below total
swap its distinguished address with tp k y. At a finite address
d retain x at the swapped address. All other addresses are
unchanged. Give this snapshot raw r. The private coin plays no
role in the packet selection. This is a witness for BeforeColumns,
with no claim about its law under a different sampling procedure.

The installed reference at classified addresses equals this
retained answer, since requests overwritten by install have no
class. In particular at d0 k the reference answer is x (tp k y).
Hence the normalized placed walk and y are both fed the sequence
k ↦ x (tp k y). For y use fixed at each query actually on its
list. For the placed walk use Chain.fed. Off the classes, each
visited address on that walk is a coefficient request by listed,
so placedAt supplies equality with y. Chain.same gives identical
query lists and thus identical tp functions. The address permutation
used by placement is therefore the very swap used to construct
the retained answers. Because the permutation preserves classes
and squares to the identity, every ordinary classified entry equals
the reference at its moved address, including when the true and
distinguished addresses coincide. This proves the table part even
away from true cells.

Set the operand and release functions and the snapshot packet map
in the menu on which the supplier installs its cache. The installed
menu preserves all three fields definitionally, as does the change
of point in SignedRow.menu. It suffices that the row's raw table
and release function agree with those of its base. No equality
between a pre-existing arbitrary menu and this menu is inferred.

### Connecting the gate to the PM tuple

Fix a usable trial, an issued place and its supplier block. The
actual offer follows by atPlaceOffer. The block reports success
for this reachable offer. For its retained fills use the zeros of
the gate, at locator. To read the PM grid use the destination
identity and trial hash definition, restricting to the bank at
each ring packet. For the tuple apply actualCells with the deep
computation at the base. The operand identity is Installed.zeros
at the attached expanded row, using lastKeeps and keyAt. Replacing
the computed zeros by siteZeros now identifies each nonce word
with the grid answer at the corresponding gate packet. Apply
Block.rankEvidence. The cache of a member is fixed even if there
are several columns projecting to that member. Only equality to
the particular block projection in the current trial is needed.

### Carrying all seed outputs

The old Computed alone cannot determine the result at row 45.
For example take both target registers x29 and x31 equal to 1,
j = 45 and i = 0. Every candidate tag for k up to 35 is larger
than 1 without wrap. The parent premise is false and no read
premise holds. The final buffer can therefore contain either zero
or one under that predicate. This is a counterexample to inference
from the predicate alone, not to correctness of execution.

Retain one extra implication in ColumnStart. When x31 is nonzero,
there is a port v with x4 equal to w (initial i j), whose words
4096, 4112, 16, 24 equal those at the column start. The output
register triple is exactly the readSeed result on the answer at
seed.res.toState v. Indeed take v immediately after enter. In
seedsTrace retain the defining equality of the left endpoint, by
reflexivity, before existential elimination. For the zero branch
the new implication is vacuous.

In Computed retain the same witness with conclusion that closing
this triple at radix 135 from n steps gives labelAt t j i.
Series.endValue, the old radix equality and saveRead prove this
without assuming a target. The prefix induction transports the
new column's four input words and header by Frame, and its guard
by guard. For older columns transport only the output by preserve.
This strengthens all Line.cells consumers without changing their
execution hypotheses or any step cost.

### All columns in the descent

Fix the initial metadata state a and a candidate family N j i of
machine triples. Assume the seed equation for all seed ports
framed from a, and the parentAt recurrence on rows 2 through 44,
with header Unpack.tag A and degree Forward.rowCap j. Prove from
DescentLog h (Forward.depth A) k s t, k ≤ 44, Params A s,
Frame a s and RowInput at k+1 that matching N at row k+2
(if k+2 ≤ 45) implies matching N at row 2. Matching quantifies
over every index strictly below the physical width.

For step k+2 use Line.cells. At 45 use fresh, composing frames
through the row turn whose entering memory is unchanged. Below
45 use parent with zero guard and Params.count. Each child index
(2i+b) mod 2049 fits the next width. It is below 2049 by reduction
and below twice the previous power bound because i was strictly
below that bound. Thus both child labels agree with N, even on
the wrap at 2049. Transport through unchanged exit memory.
Carry the frame, parameters and next row input as in RowRead.run.
At k = 0 use the incoming equality. At k = 44 there is no incoming
obligation. Finally copiedLabel transfers all indices below
8 times 2^d to the corresponding ordinaryNode, since d ≤ 6.

### Quarter reads and the population bound

For quarter index t ≥ 2 put e = t - 2 and c = 4o + e.
The machine computes 4o + 2(e/2) + e%2, exactly c. Its two
loads at 0x44000 + 64c and that address plus 32 are the row
copy destinations at 2c and 2c+1. Both indices fit the copy
because c < 4 owners and owners = 2^depth. Thus matching triples
N at row two suffice for Snapshot.Operands whenever the right
high limb is below two and projecting those two triples gives
the site zeros. This uses ordered positions, so repeated labels
need no special case.

For the source population specialize measuredPopulation to
sourceRows. The cache and hide are projections of the source.
Use profile and cap fixed by the base and require agreement with
the member on usable columns. Then MenuSource.supplied gives the
supply field. Retain the away agreement hypothesis at the source
projections. Use beforeSource on the two other base fields, and
ranksOfBlocks on the trial blocks. There are no other changes
to the two bounds or to the trial measure.

### Machine interpretation of the installed deep recursion

Use the canonical triple L(x) of a 129-bit label, splitting at
bits 64 and 128. The top limb is less than two. Projecting L(x)
returns x, and L of the projection of any triple with small top
limb returns the triple. Both are division with remainder twice.
For a HASH answer w and radix r in {131,135}, let d be bits
128 through 191 reduced mod r. The three limbs of Unary.decode
are w mod 2^64, bits 64 through 120 plus (d mod 128) times
2^57, and d / 128. The middle OR is a sum because the lower
part is below 2^57. This is exactly L of w mod 2^121 plus
d times 2^121. At the seed reader use L of w mod 2^128.

Take N j i = L(U(p,j,i,0)) for legal j and i, arbitrary outside.
With header 231 + 256p, base i times 2^14 + j times 2^26 + 256
and offset 256e the two machine words are exactly the header and
Bottom.serial. Neither wraps since p is a position, i < 2049,
j ≤ 45 and e < 36. The eight-limb packing calculation from
address applies unchanged with Bottom.packet, using smallness
for the right triple. By menuPair and menuUnary the pair and
unary calls therefore read deepQuery at their exact operands.

Fix S and h, using U S h. For e ≤ cap j with j < 45 or e ≤ 34
with j = 45, ordinary closing from e and L(U(p,j,i,e)) gives
N j i. Induct on e. In the successor case the next lower location
has unary form by the strict cap inequality. Its degree cannot
be 34 on row 45. Unfold U once, use the unary packet identity
and the radix 131 formula, then the induction hypothesis.
For rows below 45 the cap agrees with Forward.rowCap. At that
degree the form is pair, the two successor locations being the
wrapped children at degree zero. Apply the pair identity and
radix 131, then ordinary closing. At row 45 degree 35 the form
is seed. When the observed seed word is S at this location, the
reader gives L(U(p,45,i,35)). Degree 34 is unary and the special
radix 135 formula applies there. Finish by ordinary closing at 34.
In particular the right high limb stays small all the way down.

### Seed port at the actual offer

Let a be the ordinary metadata output at the front of the
retained search. At offsets 16 and 24 use, in reverse temporal
order, SeedPort.frame, Ordinary.outside, Front.ring.extra,
Paid.scan.carry.seed and StartupGuard.initial_inputs at key
indices 2 and 3. These give precisely limbs 128 and 192 of sk.
Together with zero they are L of floor(sk/2^128). Params and
the same frame give word 4112 zero and word 4096 the retained
tag. Retained.rowHeader gives its numeric value.

The seed block at instructions 94 through 113 loads those two
words, clears the third limb and adds 0x2300 to x4. The input
words are header, this new tag, three zeros, then lo shifted left
63, lo shifted right one OR mid shifted left 63, and mid shifted
right one. Thus this is Unary.query for the key triple at degree
35. Its address is deepQuery (seedCell sk l) by unaryAt. After
the call, instructions 114 through 118 read the two low reply
limbs and clear the third. Therefore seedClose applies with
S = sampled sk h. The AllRows proof now yields both copied
operands of every realized quarter, for the hash of that witness.
This conclusion does not assume equality with a different hash.

### Transfer to the trial and construction of MachineBlocks

Every deep packet at widen (packed p) is permitted for leaf p.
Use the canonical triples for its two arbitrary operands and the
serial of its location. By deepAddress this is exactly the menu
query, and Chain.allowed applies to the physical header. All such
queries belong to the bank regardless of whether their form is
active. For g and q with LocalReads D p g q, prove equality of
U (sampled sk g) g l and U (sampled sk q) q l for every l at
this position by induction on Installed.height. A seed uses
the deep packet with the key operand and out uses zero. Every
unary or pair dependency preserves the position and strictly
decreases height. Thus the generated operands agree, and the
hashes agree on the resulting query. This proves equality of
physicalZeros without requiring agreement at another position.

On the actual trial, seed_congr with readSeed and labels_eq
with readDeep identify physicalZeros with the attached gate's
siteZeros. For a successful physicalBlock unfold ofRetained.
The empty branch contradicts success. The chosen retained
snapshot gives operands at its witness hash by realOperands.
Transfer those zeros as above, apply readRank to membership
in the filtered live set and transport by AtRank.transfer.
The offer implication is Block.success_of_offered. Therefore
MachineBlocks needs only the cache equality to the projection
of the physical blocks with their valid pointer requests, plus
the ordinary bank inclusion. No equality between two selected
witnesses, or between their scan prefixes, enters this argument.

### Extract only at inactive places

The stronger physical cache specialization above is useful for
a fixed key. It should not be assumed for a presecret member.
For instance a single member with two usable columns cannot
equal both a cache with success false and a cache with success
true at p. This is a type-level obstruction to inferring whole
cache equality from supply. It asserts no such pair of actual
executions. The population proof uses ranks only after unkept
has given inactivity.

For an inactive p use the record in Physical menu §3.4 and
PlayerInputs2752. On the quarter cells with genuine site operands,
Q.Presc holds. Indeed the two operands are the ordinary U labels
by attachment, and the pnonce test is vacuous by fits_unique
and inactivity. For any ring at the same packed position with
row zero or degree less than seven, Q cannot decode by ring
injectivity. M cannot decode either, since either kind would
give an active place at that position. Thus the cell is in R by
ring_block. Require the ordinary recorded predicate there, as
specified by the inactive record. For both families use the
same gateAt argument as upperRead, now at index zero or two.
Gate disjointness excludes free deep cells and prescription
excludes free gate cells. Keeps and placement give the ordinary
word on the trial.

Let L p Z h be the vector of ordered labels at all ranks using
the ordinary ring answers and the tuple read with zeros Z.
Each unary step and half join has this same position and is
nonquarter. Induction on the trail and substitution at the join
show L is unchanged by the trial, using the quarter equality
for the initial tuple. Only this one place is compared.

Select a retained snapshot and witness hash before choosing any
column. Specifically take any realization with the same vector
L, allowing both the witness key and hash to vary. Use the empty
unsuccessful fallback if none exists. This is a function of the
vector alone, with no dependence on the later trial key. An
actual offer on an inactive trial is such a realization by
snapshotOfOffer and the vector equality. Conversely for any
retained realization, readRank and realOperands give every live
fill's label at its own hash. Equality of vectors transfers the
values at all ordered ranks, preserving duplicate multiplicities.
Thus the member cache can use the retained list of live ranks,
with a separate pointer choice. Its success and label fields
alone are needed here. The selected pointer, visit requests,
hide agreement and active-branch locality remain separate
obligations. No uniqueness of successful witness is used.

### Installing the vector before expansion

For each member compute L from its seed function and the ordinary
table. Give a request provider the lifted label lists lookup L,
so all request indices are intrinsically members. Install success
and labels from L, keeping the provider's chosen labels, unary
and binary requests and their read functions. Extend the recorded
predicate by precisely the ring queries at inactive positions
whose row is zero or whose degree is below seven. This changes
no active position by injectivity of widened packed positions.
The menu edits do not affect seed or ordinary table. Therefore
the vector recomputed on sourceRows is definitionally L, and
RecordsLeaf follows by the new disjunct. Combine ranksOfVector
with sourceBefore and inactivePopulation. The remaining SourceData
concerns the base fields and away agreement, not the implication
from issue to cache success or the injection of list positions.

### Agreement only from an active record

MenuMatch tests slotInfo only under activity on the left. Thus
the following strictly weaker input suffices for supplier locality.
For two usable columns with the same base agreeing away from p,
and a distinct r, require Supplier.Agrees at r only if the left
cache is active at r. Then active on the left implies active on
the right by Agrees.active. Apply the hypothesis to the reversed
pair of columns for the converse, reversing the base equality
and each answer equality. For the picked field apply Agrees.picked
to the forward instance, converting activity through Supplied.
All other fields use the previous point, profile, cap and upper
proofs. In particular no pointer or hide function of two inactive
records needs to coincide. This removes a genuinely extraneous
condition: two unsuccessful empty caches with different chosen
values are both inactive, all selected names are absent and
neither chosen value is observable, but Agrees.chosen fails.

### The active projection uses only visited ranks

An active record need not keep the full vector fixed. Take two
quarter ranks, visit rank zero only, keep its answer zero and
change rank one's unexamined answer from one to two. Its first
projected label changes. Therefore use the live rank sets
and the actual selected indices as the structural part of the
record, not equality of full vectors.

For a live quarter rank retain Q.examination at its actual
nonce and middle prescription at the seven successively named
unary packets of the ordinary walk. For a live half rank retain
these conditions on its two linked quarters, middle prescription
at the resulting pair packet and at the seven unary packets
above it. Here middle prescription includes the kind test and
membership of a matching candidate. Each of these conditions
is on the original table only. The middle decoder returns the
packet record by ring injectivity. Its family word is the
ordinary answer since paint keeps it on a match. Apply readFamily
at index one. Apply the same argument for the examined genuine
quarter at index zero, using the examination directly for pnonce.

Given the equality of the starting words, induct on the unary
length. Substitute the previous value into the new walk first.
The next packet now has its original name, so its retained
equality applies. For a half, perform this induction on both
linked quarters for seven steps, substitute both at the pair,
and start the last induction at the retained pair reply.
Thus a live rank's label agrees with the trial at every degree,
even if any other rank changes.

Across two trials at equal key agreeing away from p, every
other position z has identical physical zeros by localZeros.
All rings at z have identical answers by Atom.row and the bank.
Hence their trial vectors at z coincide. If two active records
have the same live index sets and selected ranks, and their
visits satisfy the prescription conditions above, map over the
same Finset.toList and substitute the common trial label for
each element. The selected option agrees by the same argument,
including none or a nonlive pointer. This leaves equality of
the discrete control data and hiddenness to the supplier.

## Producing visits from the live request lists

Fix the successful witness chosen at a position and install
`Vectors.reads.requests.cache`. To deduce `LiveVisits` it suffices
to include the genuine packets of all present quarter ranks in
the input's examined predicate. This predicate is an independent
field of Menu. Cache.install sets visits but leaves examined
unchanged. For example an empty examined set fails at the first
selected quarter, even if every unary list is populated.

For a sector t of owner o and step k use slot degree 7-k.
The row and site are (0,2o+t) for t below two, and (1,4o+t-2)
otherwise. Division and remainder recover o and the sector,
and subtraction from seven recovers k. The half row needs k
below seven. That suffices since we read its sources only at
k = 0 through 6. At each decoded slot, membership in the live
finset gives membership of the projected label in lookup by
the map defining values and projectedLabel. The unary packet
at step k has degree 6-k and nextSlot is exactly this slot.
The list of attached indices contains the source, whose value
is the operand by source_eq. Hence the singleton candidate
matches. Painting retains the source and therefore the match.

For a present half the link supplies present quarter children
at the two square coordinates. Their step-seven slots are the
ordered children of the half packet by the formula for child
sectors. The left and right operands of readFill are the two
child nodes at degree zero by readRank. Applying the quarter
chain evaluation in the realizing table at step seven expresses
both projections as the two tips of the realizing vector.
Substitute the vector equality, then tipValue in the ordinary
table. This gives exactly the two operands of pairRead, including
their order. Both child slots are valid and selected by chosenMem.
The same live half now witnesses linkedPair, so binary_iff gives
the pair in the filtered product, Cache.pair retains it and its
two-source candidate matches. Painting again keeps the match.
This proves RankVisits by the sector split, using the quarter
case twice for each half. No equality of unprojected replies
between a realizing hash and the ordinary hash is needed.

## Presecret installation of the quarter examination field

For each member keep its existing examinations and include the
packets of the present quarters of the chosen snapshot on active
leaves. Use the member's ordinary table and seed to compute these
packets. In Lean the added predicate on a ring is an existential
over p, activity, the success witness, owner, quarter sector and
present rank, with equality to the ordinary packet at that cell.
Only the examination field changes. In particular the ordinary
vector depends on the seed and table, so it is definitionally the
same before and after installation. Compilation preserves examinations
and middle lists. For each active member and live quarter apply the
new disjunct to its own indices and reflexivity. The preceding
argument then gives LiveVisits for the entire installed source.
This constructor makes no assertion that a separately supplied
menu has those examinations or that its other obligations survive
a change in the examination predicate. They must use the installed
source throughout.

## Hidden slots on the two owner rows

Use the opening-grant rule directly at the slot coordinates.
The deep location type starts at row two, so it cannot name
either owner row. For a member t let g be its ordinary extension.
At history es and slot x declare release if there exist a position
p with x.p = widen (packed p), a site i : Fin 2049 with
i.val = x.site and a round n such that

    Grant (profile p) (fun t : ↥(tickets point2752 g es p) => t.val)
      cap n x.row i x.degree.

Define hide to be the negation of this statement. The cache
separately checks validity. For a variable slot the site exists
since x.site < 256. It is unique by Fin.ext, and the matching
position is unique by position_inj. Thus at any slot of the given
position and site the test is exactly nonmembership at all rounds
for that position and site. No rescaling of the half degree occurs
since the slot already carries the physical degree.

For each usable trial and each salt and message, Attached and
lastKeeps give equality of the trial digest reply to the ordinary
reply by message_eq and msg_low. For two trials agreeing off one
leaf these replies are equal between trials as well. Each digest
packet belongs to D by message coverage and is away by frame_msg
and framedAway. Compose the three equalities and use extensionality
in the ticket definition, retaining the same history, message,
signature and position. Rewrite the entire ticket set before
forming the dependent ticket type of Grant. With equal profile
and cap at equal bases, the resulting hide predicates are equal
as functions of the history and slot. This proves even the
unrestricted equality needed to specialize TraceData.hidden.

Install this hide together with examinedInput before forming
the cache. The row seed and the examination predicate are unchanged,
so examinedVisits applies definitionally. TraceData.live and
liveSource now give SourceData from the four base fields and the
active control certificate. This comparison is for arbitrary
histories. It does not require deciding which signatures occurred
on either real run or equating the full ordinary tables.

## The actual completed column index

Let P be the compiled template, N = Q - 6 and Ω = P.space N.
Use the scope of the installed grid with extra domain equal to
the union of the bank, trialSites and the image of all salt and
message pairs under msg. Scope inclusion gives the three
coverages and scope_request gives all coefficient addresses.
No bound here relies on a particular cardinality of this extra set.

Take the column room inequality of P against originalAt, for
example from ColumnLaw.room. At each pair i,j the fillFallback
permutation π on LocalPool preserves the private tape and sends
the placed rows to original rows with the same before table.
Define back w i j as the original table of π w. As in
Template.realize, P.before_eq then identifies the before table
on every expanded point w with the installed table of
P.poolIndex N π w, including on the fallback branch. Private
tapes agree. Keep this equivalence instead of taking only
its pushforward probabilities.

Use Draw.free with P.fibres to get a second permutation ρ on Ω
with before (ρ w) = lastTable w and coins (ρ w) = coins w.
Thus e i j = ρ.trans (P.poolIndex N π) is an equivalence to

    Pool a D (Tickets T.p × R × Tables D × Tp N × P.spare).

For any draw with such e and these two readout identities, take
the grid base to consist of the two halves, the raw ticket,
the coin ticket and the entire residual factor of the pool.
The ordinary table coordinate is the only remaining coordinate.
Use L = Unit, W = Tab D, A b = Tab D, Aux b l = Unit, the
identity permutation, and the two trivial product splittings.
Send (w,i,j) to this base, unit and the ordinary table of e i j w.
To invert, put the unchanged three factors around the table in
pool order and apply (e i j).symm. Both inverse equations follow
from the corresponding equivalence laws at the recovered halves.
By reduction completed returns the ordinary table, so destination
is the last table on the nose. Projection of the base gives
the secret key. Equal bases give equal private tapes via the
coin ticket, without identifying the input w.

On a usable w, the raw ticket value is the actual member's raw
table. Indeed read the installed table at every coefficient
address and gather. On one side read_installed returns the raw
ticket. On the other, request_gen and lastKeeps reduce the last
reply to the expanded gate at this address. fullGate_genuine
drops the extra free words and Ordinary.installed_raw recovers the
member's table. Thus the first GrantData field is automatic
when the input uses the member raw table. Finally P.hasSpare
and Nonempty R give Nonempty P.aux. Under T.Represents keys
apply carrier_count to this auxiliary type. Usability reduces
to ready by definition, giving the exact size premise with
ε = lostMass F T independently of the fallback. No selection of
a fallback by this argument supplies the room inequality itself.

### Common fields in the completed experiment

Build the presecret input from a signed row, the member's raw
table, and rules for upper release, profile and cap indexed by
the raw table and private tape. These parameters allow constant
rules. The cache and hide fields of this intermediate input
are overwritten by grantSource, so use the actual vector reads
and grant predicate there as well. This is a construction for
specified common rules. It would be false that an arbitrary
existing release function must be a function of the base. For
example take two ordinary tables differing in one free bit and
let the function return that bit on every history.

At a usable point the private tape of the inverse member is
the draw tape definitionally by Template.link and flatten.
The base tape equals it by the equivalence above, and memberRaw
gives the other argument of all three rules. Substitution gives
GrantData.fields. GrantData.trace remains the active certificate
of the ordinary vector of the signed row. Use these data for
the chosen fallback and the completed index. Substituting
destinationAt, secretAt, commonCoins and unusableMass into
grantPopulation gives the two bounds with the actual lost mass.
The choice of rules and rows precedes taking room, scan success
and prior signing evidence for this construction.

## Replaying the presecret HT3 scan

An arbitrary signing pair does not satisfy scanAt. The pair
(0,1) is impossible even on one usable column since fullPass_agree
requires equality modulo 2^19 after reduction modulo 2^120.
Use an actual scan at the normalized member and prove the equality
of optional results before requiring success.

Let r be the member raw table, h its ordinary extension, H the
last extension and sk the column key. For X write Y(X) for
mix (rawRef r) X. At coefficient requests of sk, H returns
scatter r by gathering the installed table and inverting gather.
Here seed128 sk equals installationSeed sk by taking toNat.
Y(H) returns the same word at the corresponding zero-key request
since cls_prfL excludes this request from the chain classes and
rawAt reads it. By induction on seqM starting at any index with
index plus remaining length within grpCalls, all words agree
in order. Thus coefsM agrees for each group below nGrps 3.

At layer three, tree zero, Top.stepQuery equals stepL for c < 22.
For c below 13 the packet is plain. Otherwise put i = c-13,
which is below nine. The width is 43, hence the schedule depth
is 41-st, below 42. Apply Top.visits_eq. The Fold.table left
index is twice p below seven and 13+2(p-7) otherwise. Its padding
test p < 7 and 13 ≤ 2p+1 is equivalent to p = 6. Thus both
ordered operands coincide. For a step within width at a leaf
below 412 use cls_step. Y(H) at that packet returns H itself.
Induct on the remaining chain length with st+n below width.
Then induct on the remaining chains with c+k ≤ 22, appending
the identical last mark after each chain. Finally induct on
leaves with i+k ≤ 412. On a refresh, i/12 lies below nGrps 3.
Consequently the physical Top.leaves sk under H equals layerLeaves
0 3 0 under Y(H), as full lists of chains and marks.

Every query of layerLeaves 0 3 0 under Y(h) occurs on allTrees 0
under that same oracle, since this is the first tree of the first
layer. At a classified query there UpperWalk.fixed identifies
the actual packet in the member's menu. Apply upperRead at that
prescribed packet. At any other address Y(h) and Y(H) both
return rawRef r. Induction on the oracle program, specializing
the continuation at the common first answer, gives equality of
the two normalized leaf values.

Run Top.scanFull.run on the triples of the normalized leaves
under h. Add its query list to the member's keep and fixed sets.
Each query has circuit kind 1 or 2 at layer three by scan_queries.
Even if the packet classifier takes a public-key branch, its
treeKind holds and cls is none. Apply upperRead once per list
member and the same program induction. Substituting the common
leaves and scan result into Top.root shows that its column value
is the normalized optional pair. Install the normalized pair in
the signing row when present. The scan-success obligation is now
on a member before any choice of halves, with no claim that every
arbitrary normalized table succeeds. The added upper sets are
part of the template before taking any column room premise.

### An optional scan suffices on the full carrier

The previous sufficient hypothesis ScanSuccess asks too much of eligibility.
For any eligible ticket, replacing its ordinary table by any table leaves
the ticket eligible. In particular the option case `none` cannot be ruled
out by that test. At the interface, take a missing result and pair (0,0).
The equation `none = some (0,0)` is false, yet the compiled key uses
exactly that pair by KeygenTie.plan. This is a counterexample for the
option interface, without an assertion of realizability for a particular
physical hash table.

Use instead

    scanAt := (evalWithAnswerFn H (Top.root Top.scanFull sk)).getD (0,0)
                = r.signing.pair

and set the pair in scanInput to (memberScan t).getD (0,0).
Applying getD to scanOptional proves scanAt on every column without any
success premise. For generated, prove actualDefaultPacket, the statement
of actualPacket with the changed scan equation. Substitute the defaulted
pair. By Keygen.Local.run the root input is the optional narrow image
with default (0,0). This equals the narrow image of the defaulted pair by
the two option cases, since narrow preserves zero. Replay the same three
root cells as in actualPacket. Hence grid and runMatch still hold.

For advance let w be the actual trial, and extract a message from IsSign.
Active gives a successful signature at that message. The following
implication is independent of the installed row.

    activeTop (act : w.Active t) (sign : IsSign w.p w.tree w.x t)
      (eq : (evalWithAnswerFn w.h (Top.root Top.scanFull w.sk)).getD (0,0) = p) :
      evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some p

In the some case this follows by substitution. In the none case use
from_result physicalBootGoal on the successful signature. As in issuedOffer,
outerMiss gives a reached state with the missing result flag. CapIssue.miss
gives a path from there with impossible successful postcondition. Peel the
reached prefix from the successful run and apply halt_post to contradict
that postcondition. Thus Match.prior still receives genuine success.
Neither inactive columns nor failed signing paths require a boot witness.

### Use the returned salt at the prior node

Here is the issue with inferring Signing.Evidence from active cache
membership alone. In the abstract staged interface take two places with
distinct third addresses. Let owner return some unit at both, all
other stages pass except the third at the second place. A pick of the
first place can return. The second can have the very same successful
leaf data and distinct labels, but no choice of salt or word witnesses
a successful visit there. Indeed Stages.outcome returns inl third before
looking at the owner. This example concerns the interface. It does not
assert a particular table realizes the example in the physical image.

Keep the digest panel available as the default. Allow a signing record
to contain a selector, fixed before choosing secret halves or a completion,
of type Option (Message → Salt). For a selector some f the payload at m
looks up the row at (f m, (h (msg (f m) m)).toFin), then packs that row.
Here h is the original ordinary hash. This changes only the sign field
of the layer. In particular it makes no use of the secret halves, free
labels, completion or current view. The unselected panel keeps its earlier
proof under an explicit equation selector = none.

For a matched row r and an actual trial w, use the following implication
at a reached sign node with message m.

    ∀ z, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z →
      w.kept (w.place m z) →
      f m = Signer.IssueWire.wire.salt z ∧
        (r.rows (issuedKey w m z)).bind (fun row => row.pack (issuedKey w m z)) = some z

The second conjunct follows in particular from OutputRows, by from_result
physicalBootGoal and Visit.result at the terminal buffer. For the first
conjunct and the construction of the rows see below. Given the implication,
use Active at IsSign, then message_eq at the returned salt (ask is msg)
to identify the ordinary key with issuedKey. By grid.service, hd and
Attached.layer this gives the real reply on the current view. Apply
LogStep.sign_step and trialNext. There is no witness at a place other
than the actual return.

For a member fix its compiled input menu d before the payload override,
its seed S, salt array, top pair, ordinary hash and domain. Form the
relation of compatible returns at m using an actual trial w with the
right point and kept = d.active. Require an attached gate with those
data and arbitrary signing payload, Keeps, SaltAt, the message and salt
domain inclusions, the actual top and a retained successful sign return.
The relation ignores the choice of selector and ticket table. An actual
active run belongs by runMatch, activeTop and lastKeeps. This construction
avoids defining the selector by recursion on the service using it.

Choose a salt per message from the relation, default zero on the empty
fibre. Choose a TicketRow per issued key packing one compatible return,
or none if no such row exists. It suffices to prove

* any two compatible returns at one message have equal salt,
* any two compatible returns at one issued key have equal bytes, and
* each return admits a packing row at its key.

For the first two conclusions compare each choice with the given return.
For the last, one may use Visit.result with a local table for that return.
The table need not work for any other return. Conversely any common
selector and exact packing table satisfy the two equality tests and local
packability. Thus these are exact consistency tests for this construction.
They remain proof obligations until established on the physical supplier.

### Local packability directly from a physical return

No agreement lemma for saved slots is needed for a single return.
For a Paid x with ReturnedOffer x v t, a terminal state T reached
from x.entry with successful halt, and a path from x.entry to x.t,
let z be the output bytes of T. For every ticket q with q.1 equal
to the salt decoded from z there exists a row with row.pack q = some z.

Indeed the path to x.t followed by ReturnedOffer.arrived reaches t.
Apply from_offer to get the decoded salt x.r. Use ReturnedOffer.keptHead
to obtain r, the retained head, front, launch and held facts. The
missing root quotient hypothesis of KeptHead.buffer is Paid.rootWords.
This gives r.payload = some z. Form a row with profile profileIndex r.a,
siblings r.o and all fields copied from r.reads, restricting the saved
function to saved slots. TicketRow.Sources is reflexive apart from
q.1.val = r.reads.salt. That equation follows by the decoded salt and
Paid.salt_eq since collect takes the value of CapIssue.salt. Apply
Sources.result with reflexive saved equality and the buffer identity.

For arbitrary w,m,z with a successful signing evaluation and a successful
top pair, run from_result physicalBootGoal. Use topAgreement.returned and
arrivedBank. Follow the bankOffer induction with the goal replaced by
existence of a packing row at issuedKey w m z. The zero-fuel case
contradicts liveness. Skips and failed payments advance by live_cut
and zero_banked just as before. At a return the path to x.t is the
prefix extended by the dispatch step. The preceding lemma applies
with q.1 definitionally the salt of z. This proves Packable for every
compatible relation independently of the supplier consistency tests.
The existential row is local. Only the earlier choice theorem installs
one common table, after proving agreement.

### The earlier failed payment invariant

Fix a trial w, message m and pair b. Say Blocked v if some Paid x on
this trial and message with roots b, reached at x.t, has FailedAt x r t
and addrEq (failedStage r) v x.p. This includes exactly the evidence
needed below, including the physical failure and its model outcome.
Define Pick i using the actual answer at i and mark b.

Maintain two clauses at the banked scan with history fs and index i.

    ∀ v, excluded fs v → Blocked v
    ∀ k < i, ∀ v, Pick k = some v → Blocked v

Both are empty initially. A skipped index with a pick must have been
excluded, by the definition of selectPhys. On a payment failure the
new history head is (p,failedStage r). Every place excluded by this
head is blocked by the current payment. Old entries retain their
proofs. At index i the only possible pick is p, which shares its own
address at each of the four stages. This proves the second clause at
i+1. On return retain x, its reached path, the ReturnedOffer, i below
the limit, Pick i = some x.p, the earlier clause, and the decoded
salt and place from from_offer and selectedPlace. This is a simultaneous
induction on 2^25 - i with the same progress edges as bankPack.

For two compatible successful returns at m, pick streams coincide
through the physical limit. SaltAt gives the same base via starts_eq.
At bounded i use nonce_index on the loaded initial message to identify
the physical query with msg (starts s.salt m + i) m. Apply message_eq
and use the common top pair. The returned salt at i is that same
base plus i by the subtraction identities in remFuel.

It now suffices that a reached failure on one compatible trial cannot
block the retained returned place on another compatible trial at m.
Indeed if the right return is earlier, its pick appears in the left
earlier clause and hence is blocked, a contradiction. Exchange the
two runs for the opposite strict inequality. At equal indices the
salt formulas agree. No comparison of successful visits at unused
places, or of failures against other failures, enters the argument.

### Two physical outputs on one ticket

Keep a dependent record of the selected Paid x, ReturnedOffer x v i,
its retained data r, the head, front, launch and held facts, and
arrival at x.t. Call this record a Receipt. For a compatible return
at key q and bytes z choose such a receipt with

    x.sk = w.sk, x.h = w.h, x.m = m, x.roots = s.pair,
    x.p = w.place m z, x.r = q.1, x.a.toFin = q.2,
    r.payload = some z.

Use winnerOf for the index j and the payment. Rewrite x.r using its
index, hash, secret and message, then apply the winner salt equation.
For x.a use queryAt at j and substitute the same salt. For the payload
use from_result and rewrite its terminal arrival to start at x.entry
with x.h. Append ReturnedOffer.arrived to the reached prefix; apply
KeptHead.buffer with Paid.rootWords and rewrite the terminal buffer.

Given two receipts for q, the salt fields agree by Paid.salt_eq.
Equality of x.a.toFin implies equality of the 256 bit words by
BitVec.eq_of_toNat_eq and Fin.val. Retained.digest and subtype extensionality
identify both accepted packets. Consequently profileIndex agrees and
Retained.place gives equality of places. The two root pairs are both
s.pair. Thus Paid.across is identical by unfolding its conditional,
so the root quotient field agrees too. The comparison left on these
two actual retained heads consists of

* saved slots, left and right labels, the 21 bank values and ring nonce,
* the four leaf nonces and four leaf labels,
* equality of sibling values at every index.

Together with salt and root these fields give Reads.Agree. Apply
Agree.packed at the common profile with the second successful payload,
then rewrite both successful payloads to obtain byte equality. No
comparison at two different tickets is used. For saved slots one may
apply saved_pair on the two head trails, callback pairs and overlapping
low runs. The receipt retains the states and front needed for this.

### Single-place replay across compatible columns

In Blocked keep the restricted visit failure from paidSplit as well
as FailedAt. Both are available at the same step. This distinction
matters because FailedAt alone only states the unrestricted outcome.

For a single trial let p have an actual successful restricted witness
with a word picked at p. A blocker x at this trial of the same message
and pair cannot exclude p. To prove this instantiate planOfRetained
at x.top and x.returned with retention exactly equality to p and the
constant word and salt streams x.a and x.r. The sole live obligation
is our witness. At index zero, x.selected gives the pick at x.p and
the restricted failure gives plan.failed by planOfRetained_failed.
Plan.excludes at the shared address would force p not to be retained,
contradicting reflexivity.

For a compatible retained return take receiptOf. Its selected word
picks its place and ReturnedOffer.visitSuccess gives a successful
restricted visit, both at its actual payment. It suffices to transfer
this one visit to the other compatible trial for the same message,
word, salt and place. Use the first trial's mark, since both roots
are the same. Apply the singleton argument there. This proves
Exclusion under a single visit transfer, with no global witness choice
and no assumption about other successful places. In particular identical
secret and hash need no further hypothesis. For different trials this
transfer still has to be established.

### Normalize the selected successful visit to a paid first shot

Let the top evaluation on h return pair b. Fix the message m. If
two words both pick p under mark b, a successful visit for either
salt and word gives a successful visit for the other. Take the boot
from topAgreement at m and instantiate retainedIndexed with the
singleton p. The successful input is the sole witness. Use constant
streams for the target salt and word, activity True, and apply
Indexed.tested at index zero. This compares outcomes only.

For FirstTrial x sk m h b a p with pick (mark b) a = some p, prove

    (∃ L : Reading p, Shot x L) ↔
      evalWithAnswerFn h (visit sk m sa a p) = Sum.inr ()

for every sa. Apply shot_iff and hasOffer_iff at x.old. Rewrite
the key, message, hash, digest and place by the trial fields.
The restricted visit never asks a message query by visit_off. Thus
off_agree with firstHash_off removes the message overlay with x.r
held fixed. Apply the preceding salt comparison in both directions.

For a returned receipt at the source use its actual word and place.
Apply firstPaid separately to the two compatible trials at the same
message and word. The hit holds by the receipt's pick and shared top.
Normalize source success to a shot. A supplier transferring existence
of this shot to the other paid trial gives success there by the
reverse implication with the original salt. This supplies Transfers.
Only the two paid shots need comparison. The two secret keys may
differ, so a same-key change of a single unrelated leaf does not
by itself give this premise.

### Rowwise hKb from the population estimates

ReaderGridPPop2752.installedPath2752_place_pop uses the auxiliary
rational array Kc only in hI_pop and hKb. The first is a population
inequality. The second must hold at each exterior. The Kc in
PoolBounds counts marked places and comes with a population inequality.
Passing its second inequality directly to hKb would be invalid. For
example scores (2,0) and allowances (1,1) have equal sum, but fail
the first row comparison.

Take the auxiliary array for this consumer to be

    allowance o i j =
      (star o i j + 119808 * mid o i j + 3115008 * 2^40 * ind (¬ live o)) / 119808.

Then 119808 times its double sum is exactly the right hand side of
hKb, using the two factors of card Half for the constant term.
Summing the identities over o counts the unusable rows exactly by
unusableMass. The result is precisely the right hand side of the
second PoolBounds inequality. Divide the comparison by the positive
119808. Monotonicity with multiplier 119808 * floorQ yields hI_pop
for allowance from hI_pop for the original count. This also works
for an empty exterior type, and leaves star and mid unchanged. Use
the original count only in the internal proof. No rowwise inference
is drawn from a comparison of two sums with the old count fixed.

### Same reply at every offer, including failed callbacks

Use the following presecret menu choice. For a query q of one block
with low byte 4 or 0 and no chain class, set both recorded and fixed
to true, leaving keep unchanged. This extends only those two Boolean
tests in the original input. The raw table, prescribed chain rule,
quarter and middle tests, requests and active predicate are unchanged.
Room must hold for this choice. No assertion of that law follows from
the pointwise calculation.

For any Attached row with Keeps on a domain containing the one-block
book, each such q has H q = h q. If q is recorded, the family at 2
decodes q by membership and its prescription is recorded q. Apply
readFamily. If upper, the chain test is false and the prescription
is fixed q. Apply upperRead. In neither family, gate_none_low excludes
a decoded gate (the byte is not 231). The same Shape test as in low_bg
works because the low byte differs from 1, 2 and 231. Thus shape_disj
excludes deep and generation. By not_mem_N0 the cell is outside the
free mask. Use Keeps followed by Place.2.2 and the attached layer's
background. The proof applies whether or not this callback returns.

For low byte 4 of word zero, word_zero gives the corresponding full
packet congruence. Packets.classify_of and Packets.offer_class give
an offer, hence clsK is none. This applies to every one-block offer.
For OwnerOffer.query use OfferAt.tag in the word-zero calculation of
OfferAt.allowed, obtaining tag * 4096 + 4. Finally firstHash_off
preserves each answer since this word differs from 3. Consequently
all paired normalized trials and both actual runs agree there.
