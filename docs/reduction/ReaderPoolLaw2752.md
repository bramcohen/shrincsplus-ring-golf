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
