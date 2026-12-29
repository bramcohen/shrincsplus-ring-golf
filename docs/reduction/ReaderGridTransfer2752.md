# R8 at 2,752 bytes — one uniform population for the installed trial and the path

At e8f580973 the transfer premise in
[ReaderLogAssembly](../../src/Uniform2752ReaderLogAssembly.lean) is

    logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean X).

It holds with zero extra µG for the construction below, conditional on
completeness, coverage and the physical preparation identities specified
below. There is no implication from [GridBounds](../../src/Uniform2752ReaderGrid.lean)
alone. Replacing X by zero preserves its upper bound for nonnegative X
and leaves count and source unchanged. Use the transfer as an additional
premise as written. This argument concerns SignerLog.sub. Applying it to
another submission requires its own identification with the trial.

## 1. The test on a whole draw

Fix D throughout, including the honest footprints, installation sites
and the reader domain. Write H = 2^128, M = H², j = (a,s) in
J = Fin H × Fin H. The secret k(j) is [key a s](../../src/Uniform2752PlayerPathReal.lean).
Its inverse takes remainder and quotient by H of the unsigned value.
The quotient fits since the value is below H². Use key_lo, key_hi and
div_mod to prove both inverses. Thus summing uniformly over j gives
the trial's uniform secret.

For a table g on D and padded private coins c define R(j,g,c) to be
the rational indicator of the following two tests together.

1. [failed](../../src/Uniform2752ReaderRetained.lean) is false for
   SignerLog.sub, D, k(j), g.
2. On extend D ∅ g the counted continuation after the secret choice,
   from count zero with coins c, returns true with count at most Q.

Use a common [coin bound](../../src/Alias29ColumnCoins.lean) by taking
the maximum over the finite inputs and branches. Use the finite rational tape
law TS at that bound, including every supported arity at each index.
By withCoins its execution has exactly the fixed-oracle law. Summing
the win indicator therefore gives reward, including the zero branch
on failure. Keep the actual c
when constructing the path. A coin-averaged reward need not be bounded
by the indicator on a particular path.

Write I(j,ρ,z) for install at σ(k(j)) using sites k(j), raw table ρ
and ordinary assignment z. Write ν for the installed raw law. For each
layout in the image it gives equal total mass and divides that mass
equally among its nonempty raw fibre. By trialStep_mean and
[idealEqTrial](../../src/Uniform2752MachineTransfer.lean), then the
uniform secret average, installed is castQ of

    (1/M) ∑ j ∑ ρ ν(ρ) E_z E_c R(j,I(j,ρ,z),c).                 (1)

Here z is uniform on D → BitVec 256 (domain the subtype of D).
Include the unused originals under the installed cells. There is no
uniformity assertion on the set of distinct installed outputs.
Move castQ through finite sums and positive denominators using
nonnegativity of the indicators and weights.

## 2. The two checks on the physical preparation

Use the draw of [ReaderGuards §2](ReaderGuards2752.md#2-a-common-exterior)
after cancelling source conditioning. Write p(e) for the law of its
common exterior and κ(e,j,l) for the conditional weight of the remaining
completion l at pair j. Use positive support only. The following are
the precise inputs needed from the physical construction.

* The law before selecting l is p(e)/M at (e,j). Usability U(e), the
  service parameters, tree, labels and original tape are common to all
  j on this row. To check the factorization, first multiply the source
  mass λ(K) by the conditional tag weight in [ReaderExchange §1](ReaderExchange2752.md).
  On the matching tag the λ cancels. Sum out unused tags and use the
  unconditional physical branch on unusable rows. In this order draw
  indexed coefficients, prescribed replies, normalized records, labels
  and lifts before placing seed queries. Compute the mask from these
  records. The positions may depend on j. The record selection, mask,
  carry and decoder kernels must use only the common data. Include c
  and the original service tape in e. Each kernel through e then has
  the same weight for every j, proving the factorization by multiplication.
  Conditional on a full source key this reasoning would fail.
* At fixed j let T be the physical table before the exchange. Its joint
  law with c, restricted to D, must be the law of (I(j,ρ,z),c) in (1).
  To check this at fixed ρ,j,c, restore each block given its predecessors.
  A prescribed h-word cylinder of an m-word block contributes
  M^(−h) M^(−(m−h)) per matching assignment for a partition. For overlapping
  records sum their actual mixture weights per assignment first.
  A projection fibre of size v contributes (v/M)/v per word. At fixed
  earlier data the complement reorderings and owner rebase are permutations.
  For the message slots average selector and options together given the
  decoder by raw_ev, obtaining uniform words. Combine independent high
  and low salt parts, of widths 164 and 92, for mass 1/M. On the other
  branch draw the physical words directly. Multiply these conditional
  identities, summing dependent records in reverse order. Marginalize
  unused originals only after installation. This check averages both
  branches together. Uniformity conditional on usability is unnecessary.

## 3. Exchange before copying

For usable outcomes take g to be [gridDest](../../src/ReaderGrid2752.lean)
restricted to D, using exactly the gate, service suffix and placement
of the selected pair. Else take g = T restricted to D. For each j,

    ∑ e p(e) ∑ l κ(e,j,l) R(j,g,c) = ∑ ρ ν(ρ) E_z E_c R(j,I(j,ρ,z),c).   (2)

To prove this, regroup the left side on usable outcomes into the
fibres P of [ReaderExchange §§2–3](ReaderExchange2752.md). This is a
different grouping from fixing e. Keep c, j, the placements, mask,
fixed replies, prefix of four words and schedule function. Omit old
free words, their source copies and the service suffix. The needed
local condition is that at P the free words w and suffix d have
uniform product law. This follows for a free completion of a record
when its weight and all later selection weights are invariant under
every such completion. Retain genuine exceptions outside the free
set. With the set fixed, restricting to a smaller set just fixes the
other independent words. Splitting off the prefix is an index
bijection and leaves the suffix uniform.

Use sum_transfer on (w,d) with test w' ↦ R(j,fill_P(w')|D,c).
At each scheduled index the exchange places the tape word and saves
the old word. Recover each next address from the recovered strict
tape prefix and read the input word there, restoring the old word
from the spare tape. Distinct addresses make this inverse valid.
Unused steps copy the tape word. Thus summing over the spare tape
gives the original mean on w. The table is gridDest by destFull_restrict
on free cells and dest_same elsewhere. On unusable outcomes the
identity suffices. Sum over P and apply the second check of §2.
Failure and the win test are part of the function being integrated.
Conditioning the exchange on either test would require another proof.

## 4. A copy construction without a product over completions

Choose A a positive common denominator of p, and B a positive common
denominator of all κ(e,j,l) over the finite dependent sum of indices.
Products of rational denominators suffice. Put m(e)=A p(e) and
n(e,j,l)=B κ(e,j,l), as naturals. Summing gives ∑ m=A and for each
e,j separately ∑ l n=B. Use

    Ω = (Σ e, Fin (m(e))) × Fin B.

For each e,j take a cardinality equivalence
Fin B ≃ (Σ l, Fin (n(e,j,l))). Project its result on t to l(e,j,t).
The same t can be reused across j. No independence across columns
is needed. Common service data depend on e alone. If an additional
lemma needs independent residual completions, the product construction
of ReaderGuards also works. For any rational single-column test f,

    gridMean (fun ((e,i),t) a s => f e (a,s) (l(e,(a,s),t)))
      = (1/M) ∑ j ∑ e p(e) ∑ l κ(e,j,l) f e j l.                (3)

Commute the sums to put j first. Sum over i to get m(e), reindex t
by the equivalence, and sum the last Fin to get n(e,j,l). Divide
by A B M since |Ω|=AB. This proves (3) even for a test inspecting
both source and destination, the coins and the original service tape.

Set Us((e,i),t)=U(e). Set X on each selected leaf to R(j,g,c).
By (3), (2) and (1), castQ (gridMean X) = installed. Substitute in
Log.retained_transfer to finish. For installedPath2752_gates take
Keep on usable copies to be this very retained event. Then x1 is
the indicator bound and hX is equality. If Keep is weakened, prove
the event inclusion on that same copy. Run the path comparison with
the original suffix, never the spare. Equation (3) also transports
the source test fee + ind η on these copies. Counting unusable
copies gives B ∑_{¬U(e)} m(e), hence count once the source marginal
identifies the lost mass. No discard or renormalization occurs.

## 5. Transcription boundary

Budget roughly 250–450 Lean lines for the abstract copying lemma,
secret reindexing, cast and trial bridge and application of the
exchange sum given its fibre hypotheses. Use Fintype.card_sigma,
Fintype.equivOfCardEq and equivalence sum reindexing with symbolic A,
B and H. No enumeration. This estimate excludes construction of
the physical records, their mixture, mask invariance, free fibres,
coverage, completeness and the path estimates. Those are separate
obligations. In particular an averaged source law alone supplies
neither common usability nor the conditional free law of §3.

## 6. Exact physical hypotheses and suppliers at f83141861

Take one finite rational probability mass μ on full pre-exchange
leaves b. All projections below are on this **one** space. Write
[b satisfies E] for a zero-one indicator. All fibre identities are
unnormalized, so empty fibres need no conditional choice.

**CM (common mask and exterior).** There are projections e(b), j(b)
and a probability vector p such that for every e,j

    ∑ b μ(b) [e(b)=e, j(b)=j] = p(e)/M.

On support, usable(F(K(b))) = U(e(b)). The private coins, service
tape, and, on U, Δ, suffix tree and labeling are functions of e.
The gate at b uses this Δ and secret key(j(b)). Here key(j)
means the two-half encoding. With p(e)>0 use the matching leaves
as completions of e,j with κ=M μ(b)/p(e). This supplies exactly
the normalized kernels in §4.

[ReaderGuards §2](ReaderGuards2752.md) supplies the intended common
data and [ReaderMixture §3](ReaderMixture2752.md) the conditioning
order. Both depend on actual record and row invariance. The parameters
hΔ and hk of installedPath2752_gates cover only the gate equalities.
I find no concrete Lean supplier of CM for the physical draw.

**PM (physical mixture).** For every j, assignment g on D and coin
prefix c₀ in the finite tape support, with τ the TS mass,

    M ∑ b μ(b) [j(b)=j, T(b)|D=g, c(b)=c₀]
      = τ(c₀) ∑ ρ ν(ρ) ∑ z [I(j,ρ,z)=g] / M^|D|.

This includes unusable leaves. It is enough to sum this identity
against R. A uniform normalized source marginal by itself does
not specify the physical T. [ReaderMixture §§2–3](ReaderMixture2752.md)
and [ReaderExchange §1](ReaderExchange2752.md) give the block
argument. It depends on the record kernels of UpperLaw and the
restoration identities listed in §2 above. raw_ev supplies the message
substep only. I find no assembled physical PM theorem on main.

**FF (free fibres).** Partition supported usable leaves by P as in
§3, fixing j,c,N, the complement replies and the schedule as a
function. Let w(b) be T(b) restricted to N and d(b) the suffix.
For every class P, assignment w and suffix d of length Q−6 require

    ∑ b∈P μ(b) [w(b)=w, d(b)=d]
      = (∑ b∈P μ(b)) / M^(|N| + (Q−6)).

On every such leaf T=fill_P(w(b)), and gridDest restricted to D
is fill_P(dest A_P w(b) d(b)) restricted to D. Establish the last
identity by §3. [ReaderMixture §§4–5](ReaderMixture2752.md) supplies
the proposed partition and count assuming free-completion invariance.
[ReaderPlaceFill2752](../../src/ReaderPlaceFill2752.lean) supplies
placement reindexing and [CoupledExchange](../../src/Uniform2752CoupledExchange.lean)
the exchange algebra. Neither states this mass identity for μ.
I find no concrete Lean supplier of FF. In particular P and e
need not refine one another. Fixing e inside FF fixes d and would
usually make FF false.
