# Coupling the signed reader to Pool

This addresses 4.2.3, 4.6 and 5.1.2.6. Use the installed interfaces
at 16bdc0301 and the normalized mask at 113930c70. I recommend
**pulling eligibility back along a row permutation**. Keep the
actual Pool table, coefficient ticket and private tape as the
physical coordinates of each member. The row test and the tag
projection must refer to the coupled preparation. No change to
the signer, the verifier or the loss allowance is needed.

## 1. The obstruction and the precise choice

Write a pre-expansion row as (t,r,h,c,s), separating the raw
ticket r, ordinary D-table h, private ticket c and spare s.
The present eligibility test uses only t. The installed reader
uses h in SignedRow.prepare, Installed.source, ordinaryVector,
memberScan and the signing digest, and uses the value of r in
GenuineSource.template. OriginalAt is a comparison function.

There are two distinct errors to avoid.

* Setting a ticket-prescribed bit equal to an independent Pool
  bit is false on two of the four equiprobable pairs.
* Relabelling only the **live** tickets while leaving h and the
  old eligibility test fixed need not work even in distribution.
  Take fair h and a fair independent old live bit. The desired
  record has a fair bit b, eligibility b = 1 and prescribed word
  b. Old live rows with h = 0 have mass 1/4. Desired live rows
  with that word have mass zero. Even the two unrestricted word
  marginals agree. This refutes the generic inference from
  unrestricted marginals. It does not prove impossibility for
  every particular reader.

The construction below samples a **new source tag on the same
carrier**. Its source marginal and observation law are the ones
used by source_counts. The old t is a counting coordinate. No
identity between the two tags is required. This is allowed by
[the source inequality](../../src/Uniform2752ReaderSource.lean),
which quantifies over tag and obs. Keep the original readiness
predicate on the outside of Template.flatten. Inside it, a row
is eligible precisely when its newly decoded source tag is usable.

## 2. Forward experiment and the ordinary background

Use the finite rational forward experiment of
[ReaderMixture §§2–3](ReaderMixture2752.md) and
[ReaderMeasureProof §§2–4](ReaderMeasureProof2752.md).
Keep all the choices, including discarded originals, on a finite
index X. Use ticket indices for private coins, even when different
indices give the same tape. For raw values with repeated tickets,
split each atom evenly among the tickets for the value. Thus the
pair b = (r,c) has the actual product ticket law. The conditional
probabilities below are at a fixed supported b.

Here h denotes a **full ordinary physical table before genuine
overwrites**. To form h, separately retain the words to be
installed as genuine raw, salt and deep seed values. Use independent
uniform dummy words at all candidate genuine addresses where the
ordinary service needs background. Place the nonseed deep, owner,
upper, frame and other physical blocks in h. The column chooses
the overwritten addresses later. A genuine deep seed answer is S,
and its ordinary dummy need not equal S. This matches the seed
branch of Installed.reply. A nonseed reads h at its computed packet.
Induction on Installed.height, using unfoldU, gives exactly the
forward labels. This argument requires the branch and packet
identities of the physical supplier, including the disjointness of
the genuine forms from the ordinary prescribed classes.

For clarity the conditional marginal needed here is

    ∑_{x : base x = b, background x = h} μ(x)
      = Pr[base = b] / M^d,    M = 2^256, d = card D.             (1)

Compute it before testing eligibility. At fixed r the upper chain
permutation is triangular. A successful cylinder prescribing k
words in a block of size m contributes M^(−k) times M^(k−m)
to any extension. Singleton branches give the same value. Use
each **distinct** cylinder once. Key requests are triangular in
their header classes. For each deep nonseed class the earlier
labels choose the address, and a projected mark with f lifts times
a uniform lift contributes (f/M)/f. The owner block conditional
on the deep bank is uniform by summing the status and recorded
branches, with the rebasing permutation applied to the complete
block, including the complement. Fixed half zeros are retained.
For a frame, first integrate the selector and options at fixed
preceding data by raw_ev on singleton indicators, using fresh
words on unusable draws. The remaining independent words include
the candidate-address backgrounds. Each full assignment therefore
has probability M^(−d) at b. The integration of the frame must
precede conditioning on a tag that contains its selector.

This uses the local record partition and projected replay, including
the issued-image premises recorded in 4.4 and 4.6. It is not an
inference from uniformity of a quarter tuple. If the implementation
places a genuine answer into h itself before forming ordinaryHash,
or fixes the frame selector in (1), this calculation does not apply.

The mask at_key of [ReaderMeasureMask2752](../../src/ReaderMeasureMask2752.lean)
uses only the normalized original y. Its four rows ignore the raw
and secret arguments. Given b, y remains uniform by the source
half of the forward calculation. Thus for L the actual usability bit

    Pr[L | b] = ∑_z T.p z · [usable (F (T.key z))] = u.          (2)

Equation (2) is only needed to preserve both tickets in the
permutation below. No conditional independence of h and L was used.

## 3. Decode the joint law at the actual Pool coordinates

For each b and h let K(b,h,x) be zero unless x projects to b,h,
and otherwise μ(x) M^d / Pr[base = b]. By (1) it sums to one.
Take a common positive multiple N of every denominator of K.
Enumerate X once. Partition Fin N into consecutive intervals of
length N K(b,h,x) in that order. Define dec b h s by the containing
interval. Empty intervals select nothing. Full support of the Pool
ticket product and (1) exclude an unfillable row. Reserve a separate
independent prefix-tape factor in R. Do not use the suffix or the
prefix to decode x.

Here are exact finite targets, with count expressed by a subtype
so that no choice of enumeration escapes the proof.

~~~lean
theorem decode_kernel {B H X : Type} [Fintype B] [Fintype H] [Fintype X]
    (K : B → H → X → ℚ)
    (nn : ∀ b h x, 0 ≤ K b h x) (one : ∀ b h, ∑ x, K b h x = 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ dec : B → H → Fin N → X,
      ∀ b h x, (Fintype.card {s // dec b h s = x} : ℚ) = N * K b h x

theorem match_rows {E B : Type} [Fintype E] (base : E → B)
    (old fresh : E → Bool)
    (same : ∀ b l, Fintype.card {e // base e = b ∧ old e = l} =
      Fintype.card {e // base e = b ∧ fresh e = l}) :
    ∃ π : Equiv.Perm E, ∀ e, base (π e) = base e ∧ fresh (π e) = old e
~~~

Use classical instances for the subtype counts. For decode_kernel
an equivalent interval implementation is an equivalence from
Fin N to the dependent sum over x of Fin (N K(b,h,x)), with
the lengths taken as naturals after clearing denominators.
Project to x. The fibre is equivalent to that one Fin by attaching
the index x and eliminating the equality of first projections.

The multiplicity of each x in the product is now the number of
unused t and prefix choices times N K(b,h,x) at its unique b,h.
Dividing by the total number of rows cancels the unused choices.
The result is exactly μ(x). In particular this proves the joint law
for *every* function of x, including a joint test of the tag, the
compiled payload, the actual H, the raw array and private coins.
For a decoded row, nonzero multiplicity forces the projections to
be the actual coordinates b,h. No second independent draw of the
ordinary table is made.

Define fresh e to be L(dec b h s) and old e the original ticket
eligibility. At each b the old fraction is u by the ticket count
and the fresh fraction is u by (2). Multiplication by the common
fibre size gives the equality in match_rows for true. Subtract
from the full size for false. For each pair (b,l) choose an
equivalence between the two finite subtypes by their cardinality.
Map e by the equivalence indexed by (base e,old e). Its inverse
uses (base e,fresh e) and the inverse equivalence. The two fibre
properties select the very same index, so both composites are
identity by subtype extensionality. Apply this argument **before**
adjoining the independent prefix, suffix and free table. Extend
π by identity on those factors.

## 4. Both counts and the inverse index

On the original carrier flatten as before and apply π to the
first component of LocalPool, leaving every auxiliary factor
unchanged. In the inverse use π.symm. The outer ready predicate
is unchanged. The inner member subtype now uses fresh. The two
equations of match_rows replace definitional readiness and coin
equalities in link and before_eq. The lookup member, its h and
the tag of its decoded x always use the **same** inverse index.
Do not apply π to the lookup alone. The raw and coin tickets
are preserved, and the new member reads h directly. In particular
memberRaw still follows by gather at the installed requests.
The unused comparison law of originalAt is unchanged by reindexing
a uniform finite product.

For source_counts take the tag and starts/options from x. On a
usable row the forward joint mass of a tag and starts/options is
its T.w times their atom law. This follows by summing the
preparation probabilities before combining selector and options
into a full message word. Section 3 preserves the joint mass
exactly, even though these coordinates may now be computed by
posterior sampling at fixed h. Join the independent prefix and
suffix by splitTape. Multiplying by both column sizes yields the
required count with equality. For unusable rows take none, zero
fee and false marker. The suffix service still needs the R6
pointwise field and replay equalities.

For Room use the opposite summation order. Take the prescription
and free mask from x at a fixed column. Before conditioning on
unused originals or on h as a whole, group by the **reduced**
record fixing eligibility, mask, private ticket and nonfree
answers. The required local cylinder law says that on each such
record the remaining physical words on the free set A are uniform.
This is the physical premise in 4.6.1.2. It must hold also for
the enlarged recorded sets in 5.1.2.6. When extra addresses are
chosen from a known record and their revealed values, reveal them
successively. Each specified new word cuts the remaining extension
count by M, repeats by one. Selecting a subset by inspecting
unrevealed values would invalidate this reasoning.

At output (c,y) each eligible row contributes its coin and
compatibility indicator times M^(−card A). The independent
LocalPool fill gives precisely this count. Summing the reduced
records restores the eligible part of the forward installed law.
Adding the unusable part only increases the count. The complete
installed law at the column has the originalAt marginal by (1)
with the genuine raw entries overwritten, salt restored from
high bits and starts, and seed words used **jointly** with their
downstream deep packets. For the last assertion, condition on
the seed words first and use the same triangular count for the
other classes. Uniform ordinary h by itself would not justify
installing arbitrary functions of h as seeds. Equivalently take
the unfiltered sample given by the same overlay on both statuses,
extending the reduced record to singleton full assignments on
unusable rows. Then the normalized equality gives ColumnLaw.law
and the eligible definition gives live_eq. Multiplying by the
row count and M^d gives the prescribed cylinder inequality.

## 5. Costs and decision

Both choices below concern finite proof data only. The changes
to the submitted image, execution and booked loss are **0 bytes,
0 cycles and 0 µG**. These figures assume no extra public query,
no rejection in the actual game and no truncation of a rational
kernel. N and the cardinality of the population have no runtime
role. A compiler cost bound for the Lean proofs is still open.

* **Pull back eligibility.** Parameterize the member subtype and
  template by a common permutation or by the resulting live test
  and a proof of the transport equations. Keep the original
  carrier, old ready, pool and the body of each physical read.
  The new mathematical proofs are the two finite lemmas, the
  conditional mass calculation and the two transported counts.
  At 16bdc0301 six source files mention the literal expression
  eligible F T a D R. A wider binder migration may touch the
  42 files mentioning it or Member F T a D R. These are search
  counts, not build results. In particular link, before_eq and
  the uses of rfl on the transported readiness require attention.
* **Change the producer.** Keep the old member and eligibility
  and evaluate the same decoded record at π e inside every read.
  Replace the ordinary table projection by (π e).table throughout,
  including the scan, compiled key, active cache, releases, message
  answers, deep replies and lookup. Preserve the raw and coin
  projections using match_rows. This takes the same probability
  proof. At 16bdc0301 a literal search for val.2.2.1 finds 29 lines
  in 15 ReaderInstalled and Uniform2752Nonce files, plus a
  ReaderPhysical file. The actual change extends to users of
  ordinaryHash and to the exposed-record interfaces. Patching
  only Installed.source leaves the digest and cache inconsistent.

I recommend the first choice. It keeps the raw, table and coin
reads of the physical suppliers unchanged and uses one transport
boundary. If binder migration proves expensive, the second choice
is mathematically equivalent given the same π. Neither option
licenses a new independence hypothesis. The outstanding application
checks are the actual marked-cylinder partition, all enlarged
prescriptions and the dependence of the fixed catalog on exposed
data only. A schedule or a catalog inspecting the discarded free
fill would defeat the reduced-record argument in §4.

## 6. A joint lift for the middle probe

For 4.4.4.5.3, lift_coordinate below is a proposed identity.
The Lean consumer is ReaderMenuMarginal2752.lean line 15 on
bramcohen/astra-w23-menu at fea73fa26. The refinement assumes
the stated conditional box masses for all destination indices.

Row 4.4.4.5.3.1 concerns the law premise of request_eM at
fea73fa26. Fix one step, so M and Z there are **one-step**
values. The law quantifies over every function of the destination
grid point. A projected hit probability alone would be inadequate.

For each projected class c let X be the subtype of its allowed
label box and w(x) the box weight used by request_eM. Put Y equal
to the full grid of row and two key coordinates. Suppose the
contribution to the counting measure on Y from c and x is

    a(c) w(x) K(x,y),

where K(x,·) is a probability on Y supported on compatible lifts.
This factorization follows by dividing the mass of each lift
by its own box sum, provided the projected total is a(c) w(x).
Drop zero-scale classes. If a zero-weight label has no lift, this
procedure cannot supply the val and event hypotheses at that
label. In the intended box every allowed label has positive mass
by the nonempty projection fibres. For an inactive point with
no middle observer use a singleton class with empty variable
type and constant none in partial_eM. For request_eM use the
Unit dummy of ReaderMiddleProbe2752 instead.

Refine c by a function g choosing one supported lift **for every**
x. Its scale is a(c) times the product over x of K(x,g(x)).
Keep E, w and the projected probe unchanged. Use g(x) as dst on
the box and any fixed grid point elsewhere. The grid is nonempty.
For each fixed x the following identity proves the required sum.

~~~lean
theorem lift_coordinate {X Y : Type} [Fintype X] [Fintype Y]
    (K : X → Y → ℚ) (one : ∀ j, ∑ y, K j y = 1)
    (x : X) (f : Y → ℚ) :
    (∑ g : X → Y, (∏ j, K j (g j)) * f (g x)) =
      ∑ y, K x y * f y
~~~

Use classical decidable equality. In the product replace the factor
at j = x by K j y times f y. Each product acquires exactly the
factor f (g x), by splitting off x. Distribute the finite product
of sums over the function space. Every coordinate except x sums
to one. The remaining coordinate is the claimed right side.
Discard functions containing a zero factor before applying the
pointwise premises. Multiply by a(c) w(x), interchange the two
finite sums, then sum over c. This gives law even for an indicator
of a single grid point. Unequal sizes of lift fibres are harmless.

A necessary check on this refinement is the prefix comparison.
The projected request must either work for every supported lift
or comparison must hold for all pairs of independently chosen
lifts at adjacent x. For example two fair label values and two
fair lifts can have a probe equal to the lift bit. Holding that
bit fixed works, whereas the choice g(0)=0, g(1)=1 changes the
probe. To handle a visible nuisance variable, include it in c
and prove the same box total conditional on that variable.
For unequal finite conditional kernels one can also share a
uniform interval index from §3 across x, using the same s to
select each lift. This last refinement requires comparison only
for the chosen pairs. In either case first project away the
discarded copies of free words. Keep every already visible reply
in the common record. The obligation for this reader is the
marked-cylinder total with the projected local laws, including
grants and saved fields. The calculation here supplies no
independence of a public payload from an examined label.

## 7. Exact post-transport CM and FF counts

Use the definitions of SignLogInstalledGridCarrier2752 at 16bdc0301.
Let E be the product Rows before expansion. Write old and fresh for
the two predicates from §3 and let P be a template on fresh. Keep
π independent of both key halves. Write L for the number of fresh
rows, L₀ for card E, Z for Tables D, n for Q−6, Tₙ for Tp n, and
W for P.spare. The outside space has cardinality

    L₀ · card Z · card W · M^n.

Its reindexed flattening is a bijection to E × Z × W × Tₙ
up to swapping the order of the last two factors. Send the first
factor e through π and leave the others unchanged. Membership in
the live subtype is old e on the domain and fresh (π e) on the
codomain. For a particular member u and suffix d, the fibre has
cardinality card Z times card W. Its preimages have first row
π.symm u, last entry d and arbitrary remaining factors. This
counts each old ticket, even if its decoded projection coincides
with that of another ticket.

Attach all pairs of key halves, without restricting the rows.
At fixed exterior (u,d), any fixed pair therefore has exactly
card Z times card W copies. Summing over pairs gives 2^256 times
this count. If the exterior is coarsened by a function of u,d,
sum those identical counts over its fibre. Thus CM holds with
exactly the same live predicate. The number of dead outer rows
before attaching the keys is

    (L₀−L) · card Z · card W · M^n.

By §3 this is lostMass times the outer cardinality, without any
assumption that the physical table is independent of usability.

For the field equalities, take any two columns at this same u,d.
Their member is the first projection of the same inverse link.
SignedRow.compiled uses the raw ordinary projection, pair, tree
and coin of that member only. Its keep and fixed extensions use
rootCells at those values. The seed, salt, menu, lookup table,
carrier tree and payload are all evaluated at that same member.
In particular the later execution of the suffix does not choose
the ticket table. In GenuineSource.template the common layer is
recordAt u projected to Δ, and the key is exactly key i j.
These statements hold by projection even for a noncanonical
function of u. The separate requirement that the rule respect
the permitted observation is stronger and remains in 4.5.4.

For FF fix one pair of halves and let F(u) be its actual free
set, which may extend outside D. Put m(u) = M^(card F(u)).
The width W₀ of W is the product of m over **all** members and
columns. It is positive, with each m(u) dividing it. Split W at
this particular member and column as

    Fin (W₀ / m(u)) × WordMap (F(u)).

Write a for the local table in Z and b for this word map.
On D intersect F(u) exchange a and b pointwise. Leave all other
coordinates fixed. This is swapCells and its inverse is itself.
Write a',b' for the outputs. At q in the intersection the actual
physical reply is a(q) = b'(q). At q in F(u) outside D it is
b(q) = b'(q). At all other q the unfilled gate gives the answer.
The assignment is therefore b' on the **entire** free set.

Use (u,a',residual index) as the fine index, with the pair of
halves fixed. Its remaining coordinates are b' and d. For any
fine-index predicate with constant free set A, the count at one
specified word assignment and suffix is exactly the number of
selected fine indices. The total count is that number multiplied
by M^(card A+n). The inverse applies swapCells, the inverse of
the split of W, and the inverse reindexed flattening. This also
proves the formula on empty classes, empty free sets and n = 0.
In the notation of Template.fibres the following counting target
is independent of the concrete reindexing.

~~~lean
theorem count_product {E W T : Type} [Fintype E] [Fintype W] [Fintype T]
    (P : E → Prop) (w : W) (d : T) :
    Fintype.card {x : E × W × T // P x.1 ∧ x.2 = (w,d)} =
      Fintype.card {e // P e}
~~~

Project to the first coordinate. Its inverse appends w,d and
the equality in the subtype proves the first composite.

The schedule class is allowed to retain the entire function on
possible suffixes. Evaluate it on an arbitrary common proposed
suffix. Both copies have exactly the same Δ, service, labels,
tree, key and N0 computed from the same gate families. The
scheduler receives neither b' nor the realized d in these
arguments. Substitution gives equality as functions. Private
coins come from u, so both are valid fine-index projections.
This proves FF for that coarse class by the sum above. **CM
may retain d, FF cannot retain d** in its conditioning when
the tape has more than one possible value.

## 8. Stability of the additional upper prescriptions

Use the physical mask test in NonceCylinder2752 at 7a6489a3d.
Here h,g denote ordinary hashes at the same raw r. Let
A(h) be the final set where the installed column can be refilled.
On D assume an agreement on the prescribed ordinary addresses on
the h side. Changes of genuine words require the separate
genuine-address treatment in §2. The following tests use only
nongenuine addresses. The relevant programs are in
Uniform2752NonceUpperMix, Uniform2752NonceTopTrace and
Uniform2752NonceTopOptional at 16bdc0301.

~~~lean
theorem upper_trace_fixed {r : RawTable} {h g : Hash}
    (same : ∀ q ∈ queryList (mixed r h) (allTrees 0),
      ∀ k, cls q = some k → h q = g q) :
    queryList (mixed r h) (allTrees 0) =
      queryList (mixed r g) (allTrees 0) ∧
    UpperWalk.packet 0 (mixed r h) = UpperWalk.packet 0 (mixed r g)

theorem extra_scan_fixed {r : RawTable} {h g : Hash}
    (same : ∀ q ∈ queryList (mixed r h) (allTrees 0),
      ∀ k, cls q = some k → h q = g q)
    (held : ∀ q, keptScan r h q → h q = g q) :
    normalized r h = normalized r g ∧ keptScan r h = keptScan r g
~~~

For the first apply UpperWalk.onList to allTrees. At cls none,
mix selects rawRef r on both sides. Otherwise use same.
For packet extensionality split on cls. At none the result is q.
At some expand allSched_tp and kth and substitute the equal
lists. To justify same in the physical application, undoPlaced
and recover identify the chain packet function on h with the
one in the display. UpperWalk.fixed makes each classified
request of the h list its own packet. It is in D by bank and
step and is prescribed by the chain branch of UData.Presc.
No claim is needed about unscheduled chain packets.

For the second, firstTree gives membership of each reference
HT3 leaf request in the master list. As above the mixed answers
agree there. TopReplay.evalList gives the same leaf array,
so the two scan programs coincide before comparing their traces.
Use onList on this common program with held, then evalList for
its result. Apply Option.map to obtain normalized equality, and
function and propositional extensionality to get keptScan equality.
Here held is justified on the h side by the keep and fixed
extensions of scanInput and the nonchain classification in
scanRead. This includes an unsuccessful scan.

Set p = (normalized r h).getD (0,0). The two columns just
compared give the same p. Put q₀ = merge (KeygenTie.narrow p),
q₁ = repeatQ 0 (h q₀), and q₂ = repeatQ 1 (h q₁).
Each is held by compiled through rootCells. The three cases of
rootRead show tree kind and cls none, so the nonchain prescription
applies. At q₀ both programs start with the same p, then equal
answers at q₀ give the same q₁, and equal answers there give
the same q₂. The final answers agree as well. The sets rootCells
and the resulting packetKey are identical. This proves stability
of these extra upper records under a one-sided agreement test.
The unchanged baseline keep/fixed inputs and owner prescriptions
are separate premises. The proof does not treat a re-decoded
arbitrary new ticket as the same reduced record.

## 9. The unfiltered column count on the transported rows

Use the namespace and opens of SignLogInstalledGridColumn2752.
Here E is the fresh carrier of §3. Pull back by π for the old
carrier. Define physical i j e on **every** row, including dead
ones, from the forward draw as follows. Start with its ordinary
D-table h. Install raw at the requests for σ = installationSeed
(key i j), the message salt words at candidate α = (key i j)
modulo 2^128, and S at exactly the seedCell locations of form
seed for this key. Neither an address with nonzero second operand
nor an arbitrary coefficient-shaped query outside the request
range receives an extra overwrite.

Here is a finite counting lemma using the section variables E,
live, D, P, coins, original of SignLogInstalledGridColumn2752.

~~~lean
def liveCount (physical : Half → Half → E → Tables D)
    (i j : Half) (c : Coins) (A : D → Prop) (y : Tables D) : ℕ :=
  Fintype.card {u : {e // live e} //
    coins u.val = c ∧ P.mask i j D u = A ∧ physical i j u.val = y}

theorem columnOfCounts (physical : Half → Half → E → Tables D)
    (fixed : ∀ i j (u : {e // live e}) q, ¬ P.mask i j D u q →
      physical i j u.val q = P.fixedTable i j D u q)
    (allRows : ∀ i j c (y : Tables D),
      Fintype.card {e : E // (coins e, physical i j e) = (c,y)} =
      Fintype.card {e : E // (coins e, original e i j) = (c,y)})
    (stable : ∀ i j c A y z, liveCount P coins physical i j c A y ≤
      liveCount P coins physical i j c A (overlay A y z)) :
    Nonempty (ColumnLaw P coins original)
~~~

Use classical instances. On live rows let sample return the overlay
of physical with z on the actual mask. Else return physical itself.
The first premise gives live_eq by extensionality, splitting at each
q. For law fix i,j,c and output y. Each dead row with that coin
and physical table y contributes card (Tables D), the others zero.
Group live rows at c by A and old table h'. The contribution for A is

    ∑ h' z, liveCount P coins physical i j c A h' · [overlay A h' z = y].

Swap (h',z) by the involution of NonceCylinder2752 at 7a6489a3d,
using stable in each direction. This is exactly the same count as
without replacement, namely card (Tables D) times the liveCount
at y for that A. Summing and adjoining the dead count gives allRows
times card (Tables D). This proof uses natural numbers throughout.
The masks are finite predicates on D, with extensional equality.
Reindexing the e-coordinate by π preserves coins. On the original
side count over the whole carrier, where change of variable by π
requires no pointwise invariance of originalAt.

### The genuine forms and the fixed premise

Use GenuineSource.template at a fresh live u, with Ordinary O from
Installed.source and O.Δ.bg restricted to D equal to h by agree.
Set g = P.gate u i j. The mask is membership in freeP, hence no
Gen address belongs to it. On a genuine q use Ordinary.installed_read
and split Ordinary.answers exactly as follows.

* Salt has low word 2 and value below 2^448. With candA = α its
  value is uniquely 2 + α·2^64 + m·2^192, m = saltPayload q.
  Therefore q = saltQuery (key i j) m by salt_value and equality
  of block counts. Apply installed_salt. There are 2^92 starts and
  2^164 high words. For a prescribed word v the unique choices are
  v modulo 2^92 and floor(v/2^92), by SaltWire.start. For k distinct
  retained messages there are 2^(92k) start tuples and 2^(164k)
  high tuples, one pair for each prescribed vector. Repeated reads
  of the same message reuse the same pair.
* Coef has low byte 1. It is neither Salt nor deep by deep_low.
  Ordinary.table is precisely raw installation in h. Apply
  installed_request on the request range, Ordinary.off elsewhere.
* Bottom has low byte 231. If decoded by deepAt as c, genuine_kind
  gives seed, and deepAt_some gives the packet. Its x operand equals
  σ from candS and Bottom.test_layout (divide by 2^383). Split on
  c.2.2.val = 0. With zero this is seedCell (key i j) c.1 and
  installed_seed gives S c.1. With nonzero Ordinary.answers gives
  h q. With no decoding it gives Ordinary.table, hence h q by
  request_low. Conversely every targeted seedCell decodes by
  Installed.decode and is genuine by seed_gen, as in readSeed.
  The nonseed case is excluded even if the operands coincide.

On a nongenuine q outside the mask use the proof of place_fill_iff.
With a deep hit c, failure of FreeDeep forces nonseed and c.2 equal
to gen. Thus the value in g.T is O.deep's right hand side by
g.place.1 and equals h q by O.deep. With a deep miss and a gate
hit, failure of FreeGate forces Presc, so g.place.2.1 and O.gates
give the same equality. With two misses use g.place.2.2.
None of the three target overwrites occurs here. This proves fixed
on every D cell, including malformed packets. On free cells the
overlay reads z by definition. In particular one never requires
g.T to be h on the unused free branches of placeT.

### Exact unfiltered marginal needed for allRows

Condition on the raw and coin **tickets**, not the tag. Write d
for card D, r₀ for the number of raw requests, s₀ for the number
of seed locations and m₀ for the number of salt messages. Assume
the bank covers the three sets. Each map is injective by request
injectivity, decode with the location projection, and saltPayload
respectively. The low bytes 1,231,2 separate the sets. Let
b = d − r₀ − s₀ − m₀. What is required of §2 is the **joint**
law of the ordinary complement, seed values and salt values.
For each tuple the product is

    M^(−b) · M^(−s₀) · 2^(−92m₀) · 2^(−164m₀) = M^(r₀−d).

To obtain this calculation fix the full seed and salt vectors in
the generation order as they are drawn, integrating downstream
choices in reverse order. It suffices that the conditional ordinary
table is uniform given these vectors, or that its restriction to
the b sites is. This is stronger than equation (1) in isolation.
For example if one uniform seed bit is copied to a different
ordinary bit, the latter has fair marginal but the pair never
takes (0,1). The upper, deep, owner and frame conditional checks
must respect this distinction. In particular no eligibility or
selector is fixed when averaging the options.

At that raw ticket a prescribed y with wrong raw entries has
probability zero. Otherwise the display is the probability of y.
The exact same value follows for originalAt by leaving r₀ dummy
words arbitrary in the independent uniform table. Thus changing
the target column needs no permutation theorem about a fixed
decoded ticket. Repeating the count at either column only changes
the raw subvector tested, not the exponent. Sum over the raw
tickets, then the coin tickets representing c. Under the common
decoder multiplicities of §§3–4 multiply by card E to obtain
allRows. This gives the conditional reduction of 4.6.1. The
conditional block laws and the live-mask stability for the actual
selector remain distinct obligations.

## 10. Realizing the stronger joint law by sampling complete blocks

For §9 choose the forward atoms at the level of full blocks, and
include deterministic decorations by graph restriction. This avoids
conditioning the ordinary table on the projection the proof still
needs to price. It also separates the law needed for allRows from
the assertion that a reduced record suffices for the reader.

The elementary finite statement, with classical instances, is

~~~lean
theorem graph_mass {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℚ) (f : A → B) (g : A → ℚ) :
    (∑ a, ∑ b, if b = f a then p a * g a else 0) =
    ∑ a, p a * g a

theorem prior_reindex {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℚ) (e : A → B ≃ B) (g : A → B → ℚ) :
    (∑ a, p a * ∑ b, g a (e a b)) =
    ∑ a, p a * ∑ b, g a b
~~~

For the first sum retain just b = f a. For the second use
Equiv.sum_comp at each a before summing over a. Both also
hold if a includes the complete history of a finite chronological
construction. In particular the second is not a claim about a
permutation depending on the word being permuted.

Fix the raw and private tickets and source secret. Start with a
uniform table y on D with independent originals at every site.
Adjoin independent dummy full words for substitutions below.
Use the source extraction in ReaderMixture2752 §2. Compute the
complete physical ordinary background, in this order.

1. In each chain class move the distinguished coordinate to the
   current true packet and move the ordered complement by rank.
   The true packet is a function of raw and earlier chain replies.
   Thus the inverse reads the full reply at the current true packet,
   puts it at the distinguished coordinate, and restores every
   other word by inverse rank. The same earlier replies define
   the next destination in the inverse. This is a permutation on
   the full class product. The inactive or unused classes can
   retain identity when no true packet is selected. Outside chain
   classes keep the full upper block. For physical key requests
   use identity. For normalized key requests apply the same
   distinguished-to-true permutation separately in merge, repeat
   zero, repeat one order. The top pair or its default specifies
   merge. Its full reply determines repeat zero, whose full reply
   determines repeat one. Each inverse therefore knows the next
   location. Keep identity on the scan block. Evaluate the desired
   records from those answers.
   A record, singleton or failure flag added this way sums out by
   graph_mass. No uniqueness of a signature witness is required
   for this **marginal**. The reader needs its own comparison of
   the projected observations.
2. For a seed location take S from y at the source secret's
   seedCell and replace that ordinary position with its fresh
   independent dummy. The inverse reads S into y at that location
   and takes the dummy from h there. Distinct locations decode
   separately. If the normalized source uses a designated seed
   position instead, use the same split at that position. This
   is the product bijection between original plus dummy and S
   plus ordinary class. For other deep classes use the full
   original table. Evaluate the physical operands in descending
   row and degree order. For a normalized distinguished position
   use the same rank permutation as in step 1. The location fixes
   the class regardless of label. Earlier answers determine the
   two operands. The projection of the resulting distinguished
   word to a label with r preimages has weight r/M. Given that
   label the distinguished word is uniform in its fibre. Fill
   the other representative slots by independent conditional
   draws. They sum out to one. This produces exactly the joint
   label and lift law, including at the separated seed answers.
3. For each owner at given bank use the permutation of physical
   coordinates sending normalized genuine operand pairs to the
   actual ones, extended on each finite complement by increasing
   rank. Here the designated pairs must be distinct with the
   same identifications in both lists. Equivalently take the
   existing change of base from ReaderMixture §2. It depends on
   the bank before reading this block. Apply prior_reindex.
   Compute every status and record from the full normalized
   block, also in a failure branch. Their total conditional
   decoration mass is one, so graph_mass, or summation over a
   normalized conditional law, leaves the whole block uniform.
   This argument does not show those records are insensitive
   to refilling free words. That separate requirement is stable.
4. For the other classes keep y or substitute independent uniform
   words. If a noninstalled extension uses a fresh word, the old
   word is retained as an unused original. For each assignment
   summing out that original multiplies M^(−2) by M. For private
   genuine coefficient entries the physical overwrite is deferred
   to §9. All candidate backgrounds remain in this count.

The operations up to here give, conditional on the three fixed
inputs, a product of a full uniform nonframe ordinary array and
uniform S. There is one dummy for each separated seed word even
when its physical location will be overwritten. In particular
this product holds before any owner or upper status is fixed.
Additional random decorations conditional on a block can always
be retained as part of the atom by multiplying by their conditional
mass. Summing over them for this calculation must follow integration
of all later kernels that depend on them.

### Message and salt coordinates

Attach independent uniform high words of 164 bits per message.
At fixed preceding data let dec be the actual decoder for this
preparation. On usable keys take selector fib from SF dec, then
independent starts of 92 bits per message and H from ST dec.
Use combined fib H at the frame addresses. At a fixed start
array the two relevant draws are still precisely Fresh.joined dec
in Uniform2754TransportBottomDriverOuterRawLaw.lean. Take f the
indicator of any one full assignment in raw_ev. The inner uniform
mean has one nonzero term, hence mass M^(−N), where
N = card Message times 2^92 by the frame address equivalence.
The same mass holds for an unusable key by drawing the frame
array independently and ignoring the selector. In both cases
the joint mass with a specified start array is therefore
2^(−92 · card Message) M^(−N). It is independent of the entire
preceding preparation, including the source table and highs.
Use the same independent dummy background at each candidate salt
site in both cases. Join the starts and highs as in §9.

The fixed source secret now disappears on summing, since the
product is identical at every secret. Discarding the three
overwritten subarrays of h has exactly M^(r₀+s₀+m₀) preimages
per complement. This proves the stronger law of §9 for this
choice of forward experiment. To compare two target keys, apply
this count separately at each key. Neither statement conditions
on the candidate backgrounds being absent from a decoded tag.
A tag retaining an unused original may well distinguish a swap.
Changing the prescribed locations after conditioning on that
tag would require a stronger assertion.

This construction fixes the full law used for the decoder.
It leaves the physical realization of the record and comparisons
with the service to the corresponding release, support and mask
steps. In particular a deterministic projection may preserve the
full-table marginal while still failing the single-site test
for the live mask.

## 11. One-sided refills and the changed support selector

This addresses §4.6.5.3 using ReaderPhysicalAssembly2752 at
a8a7db619 and the nonce sources at faa71a361. It is important that
the second ordinary assignment need not yet be a usable trial.

### A completion of the first gate

Fix one live member, a key K, ordinary H, raw r and separated
seed vector S. Let G be its attached gate before free filling.
Let A = D ∩ freeP G.fams G.Δ G.sk. Let H' agree with H off A
and leave all decorations fixed except those deterministically
recomputed below. Define a hash T **using the old gate** by

    T q = if q ∈ D ∧ q ∉ A then G.T q else H' q.

Thus Keeps G D T follows by reduction on the two tests. No
attachment on H' is needed. For every nongenuine q one has
T q = H' q. In the only nontrivial branch use the fixed result
of §9 on H followed by agreement outside A. Conversely genuine
queries never belong to A. This construction makes no claim
that G.T at a free cell is the ordinary word.

By readDeep with Keeps at T, for every nonseed in-domain
location the answer at packet (U S H) l equals H there.
That packet is nongenuine by the nonseed argument in §9.
Consequently H' agrees there too. Apply labels_eq to obtain
U S H = U S H'. Apply actualZeros at G,T and rewrite by
the attachment's quarter field. This gives for every p

    physicalZeros K T p = ordinaryZeros S H p = ordinaryZeros S H' p.

Every ringQuery is nongenuine by ring_shape in Uniform2752CoupledDisj,
since Salt and Coef have different low bytes and Bottom has row
45. Hence T = H' on every ring packet, even the unused ones.
Unfold vectorAt and substitute both function equalities to obtain

    A(K,T) p = vectorAt p (ordinaryZeros S H' p) H'.

Here A(K,T) denotes the physical vector of ReaderPhysicalAssembly,
distinct from the address set A. The equality is on the full
vector. It does not say that the **old** vector agrees in full.

### Equality of E before selecting anything at H'

Apply DirectGate.read with the same Keeps proof to all PublicAt
queries. They are nongenuine by the 4 or 0 low byte, so H' and H
agree there. For the classified calls of the allTrees list of H,
use the chain prescription of §8 and upperRead at T. They are
nongenuine by upper shape. Thus H and H' agree at those calls.
Apply upper_trace_fixed. Both lists coincide, so Scheduled at
any fixed witness hash is equivalent in both environments, by
substitution of the list and equality of the classified answers.
The raw projection in CoeffAt is unchanged. Combine with the
full U equality and the PublicAt equality. Applying propext and
funext gives the same Eligible predicate on Paid at every place.
The argument uses only original prescriptions. It works in
particular if the eligible hash has a different secret key than K.

### A common endpoint for every qualifying reading

At p write L for the old vector and M for the new. Let R(V)
be the set of readings satisfying OnSupport E V. If the old
place is active let B be the selected reading, with witness x.
Apply rankMembers and examinedVector as in ReaderPhysicalFitted
§1 at G with Keeps for T. They give L = A(K,T) = M on **all
degrees** at each rank present in B. Thus B belongs to R(M).

We need equality of the two sets, stronger than equality of the
controls of the two selected readings. Use the following
single-environment consequence of ReaderPhysicalAssembly.
For V equal to either L or M and any C in R(V), B and C have
the same presence predicate. To see this fix one right launch,
cut and model seek for x. For V = L take the preceding construction
of T with H' = H. For V = M use T as constructed above. In
either case take this single T as the suffix hash g. It agrees
on the public inputs with H and has the original deep labels by
readSeed, seed_congr and readDeep. Its vector equals V, hence
agrees with B and C on their respective supports. For C take its
own eligible witness and its own cut. Apply eligibleCut against
the fixed right launch. Its resulting carry equality concerns
Payment.result, so it applies to the fixed right cut too.
Use the one-reference argument of ReaderPhysicalAssembly twice
with these support equations. It uses the shot and support of
each reading but does not require selection of C by the old
cache. Use typedUnique from the common right seek at T and
Vectors.controlOfReturn. This gives SameControl, in particular
the required presence equality. The right model prefix before
the seek need not run with T.

Here is the finite set lemma for this argument, for arbitrary
types of readings R, coordinates I and labels Y. The support
predicate can include the degree as a redundant coordinate.

```lean
theorem support_sets {R I Y : Type} (e : R → Prop)
    (s : R → I → Prop) (v : R → I → Y) (l m : I → Y)
    (b : R)
    (same : ∀ i, s b i → l i = m i)
    (ctrl : ∀ f, f = l ∨ f = m → ∀ c, e c →
      (∀ i, s c i → v c i = f i) → ∀ i, s c i → s b i) :
    (fun c => e c ∧ ∀ i, s c i → v c i = l i) =
    (fun c => e c ∧ ∀ i, s c i → v c i = m i)
```

Apply funext, propext and both implications. Preserve e.
Transport each stored equality along same at the membership
given by ctrl, using f = l forward and f = m in reverse.
In particular the argument never asks a mixed traversal to
compare two arbitrary trials just from equality on the intersection
of their supports. It provides a concrete full vector V for each
of the two comparisons.

Use one fixed choice on the predicate R(V), as in NonceCylinder2752.
The predicate equality gives the identical selected reading, by
congruence and proof irrelevance. Its matched values on present
ranks agree by the first comparison. Consequently the lists
filtered by presence, rank indices, picks and duplicate tests agree.
For a selected half use presentBranch for both children, including
any previously completed child. No selector is allowed to inspect
the unfiltered array as an independent tie breaker.

### Inactive places

With off for the old menu use inactiveVector at G,T with
RecordsLeaf. The old retained low ring cells give LeafStable and
the old genuine quarter tuple agrees by inactiveQuarter. Thus
L = A(K,T) = M everywhere. Because E agrees as well, every
successful witness, the chosen reading if any, and all duplicate
tests are unchanged. This includes a failed active decision after
a successful search. No target inactivity assumption occurs in
this argument.

It follows that extraRecorded is unchanged, as are the visits
computed solely from active, present ranks, selected links and
the prescribed operands. For the latter use equal zero tuples and
equal labels on the respective present ranks. The additional
scan and root sets are handled in §8. This calculation requires
the original direct, active and inactive retention conditions,
and the conditional mixed traversal and eligibleCut. The live
decision on other source decorations and any baseline sets not
computed by these rules must still be checked in the coarse
cylinder of NonceCylinder2752.

## 12. Coarse record and the actual readback test

Use the conditional source construction of ReaderMixture2752
§§2–4. Fix one column for the Room calculation. Fix the source
key, raw array, private coin, normalized branch of the four
searches and the conditional record **before** drawing unused
completions. Keep the lifted prescribed replies, genuine
substitutions, selected records, nonce and release determinants.
When there are repeated copies, use the actual branch weight
and leave in the sum every permitted copy. This is done in
the forward experiment after summing out the posterior decoder.
Do not condition on the full preparation tag containing originals.

Here is a coordinate statement in the notation of
SignLogInstalledGridCapacity2752, with I,V finite and all four
arrays of type I → V.

```lean
theorem overlay_compose (A B : I → Prop) (sub : ∀ i, A i → B i)
    (fixed h z : I → V) :
    overlay A (overlay B fixed h) z = overlay B fixed (overlay A h z)
```

Apply funext. If A i, both sides give z i by sub. Otherwise
both give h i when B i and fixed i when ¬ B i. This is also
the partial preimage rule when retaining extra probes. In
particular in the Template route the test at q : D is precisely
P.mask i j D u q. If true use the unique word at q in the
physical filler by Template.overlay_eq. Otherwise use
P.fixedTable i j D u q by the same equation. Neither branch
asserts that Factory.forward matches a query outside its domain.
The earlier chain_send sufficient condition is unnecessary here.

Take B to be the following free positions in the normalized
construction, mapped by the definite packet placement. For the
step classes exclude the distinguished step, carrying the ordered
complement by rank. For the three key classes do the same at
merge and the two repeats. For a successful upper projection
exclude the recorded calls, merging repetitions. For a disabled
or singleton upper block exclude the whole block. These latter
blocks must be entirely prescribed in the upper rule. For deep
nonseed exclude the genuine operand pair at each location. In
a seed class keep the independent ordinary complement after
removing genuine substitutions. For owner R exclude the examined
records at active places and all R at inactive places. For Q
exclude the prescribed pair at every examined nonce if active,
at all five nonces otherwise. For M exclude precisely the
distinct matched packets of the active candidates. Use the
normalized owner permutation after the row-two zeros are set.
Apply the Gen exclusion everywhere. Outside all these domains
use fixed readback. This list is the baseline mask of
ReaderMixture §4 with the installed decodes. In particular a
nonce ≥ 5 is not a Ring, and a query with a different block
count is not identified by its data words alone.

To check every input, first split Gen as in §9. Then split
deepAt. For a hit, FreeDeep means seed or unequal operands,
and its negation reads back the nonseed genuine answer. On a
miss split gateAt. For a hit use the unique decoding family.
Q.Presc tests both zeros and pnonce, M.Presc tests existence of
a matching candidate, R tests its recorded predicate, and U
uses whole-packet equality on a chain and the fixed test
elsewhere. Each negative test in a decoded family is free,
subject to the Gen exclusion. A malformed encoding can miss
one family and decode another, for example a rejected Q shape
in a recorded owner block. Use recordedCell with both decodes
none, never a test of the owner header alone for Q. With no
gate, use the background, including the nondeep Form branch.
These are exhaustive option splits. A normalized coordinate
used at a moved free packet is recovered by its inverse
permutation. At a prescribed packet the readback is its placed
reply, not an independent word from the complement. There is
no obligation to read an unused dummy as a physical input.

## 13. Stability and Room

The probability of any filling of B conditional on this
reduced record is M^(−|B|). Indeed use the complement count
at each successful upper cylinder, the independent step and
key complements, and the singletons at all other upper blocks.
At deep and owner coordinates use the independent complement
counts of ReaderMixture §2, with equalities of repeated packets
already merged. A Gen overwrite or a fixed read outside the
domain removes one independent filler or no filler, respectively.
In the former case integrate the unused word to one. The
normalized decisions and their enablement are constant on the
coarse cylinder by the successful projection and singleton
partition. In particular the owner status is that of the
normalized zero-base invocation, with the same capture decisions
by the control replay. The source failure sets are exactly
these four status arrays, including disabled entries with their
fixed defaults. Their four cardinal tests for usable do not
depend on any unused completion. Thus a live branch stays live.
Any private decoration affecting this conclusion must be part
of the reduced record, not recovered later by testing a fresh
completion.

Now remove the additional direct, upper-scan, root and owner
prescriptions, writing A for the final free set. At fixed h on
this branch change arbitrary words only on A(h). By §12 and
overlay_compose this stays on the same B cylinder. The removal
of direct nonchain tag cells depends just on their addresses.
The initial upper calls and replies in the coarse record are
fixed. Apply §8 to the additional scan and root computations,
using their own old prescribed reads. Apply §11 at each place
to recover E, the support selector, inactive tuple and the
examined and selected indices using the old attachment. Thus
each extra recorded predicate is the same, hence A(h') = A(h).
The layer's grant predicates, the lookup result and the suffix
tape do not occur in FreeDeep or FreeGate. In particular proving
this equality needs no invariance of a future issued history.
This argument uses the physical implementation whose baseline
mask is §12 and whose further removals are exactly these
functions. Adding a live test on unused words would invalidate it.

Sum the equal-mass contribution of this branch over reduced
records. This gives (1) of NonceCylinder2752 at each coin.
For clarity, if several branches give h with this final mask,
each still gives h' at the same mass with this mask. Extra
branches at h' can only increase its mass. Apply resample_one_mask
and §9 with the ineligible part restored, or discard that part
for the one-sided Template.prescribed bound. With
Template.room_of_prescribed the result holds at every tape
length. This is conditional on the physical projection partition
and the single-realization supplier hypotheses used in §11.
No comparison between two arbitrary posterior witnesses has
been assumed.
