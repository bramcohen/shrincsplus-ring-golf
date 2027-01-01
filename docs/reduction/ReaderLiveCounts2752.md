# R10 — live counts on the selected copy

Use [R8 §§4 and 6](ReaderGridTransfer2752.md) with N=Q−6.
Work on Ω₀ there, including every unusable copy. For a selected
leaf b and i<N use the actual suffix snapshot Run at i, after
removing the four prefix reads. Use the original tape. The following
gives the inputs hD0 through budget of
[installedPath2752_gates](../../src/ReaderGrid2752.lean), conditional
on the physical laws below. The other residual inequalities are
separate. No change in µG.

## 1. Functions on the grid

Off usability set all the following counts and charges to zero.
On usability put D₀, M, A equal to the **sums** over i<N of the
indicators of HitDQ, HitMid and HitUp respectively, with exactly
the selected gate's fields. An existential indicator is at most its
sum by retaining a witness term. This gives hD0, hM and hA. At each
i assign one optional LiveKind as follows. Use the disjoint packet
domains of the physical rule. Tests inspect the pre-answer snapshot.

* At the padding query j of ReaderService use suffix even on repeats.
  At First use seed. This is exactly an uncached Salt, Coef or Bottom
  form. For the remaining kinds require an uncached ask.
* For deepAt use miss. If present, classify the missing location as
  deep, guard or low according to its projection law C, W or uniform
  low half. A seed has no miss. At a decoded quarter use the left
  unavailable zero if present, otherwise the right unavailable zero.
  These ordinary zeros cost the deep rate. Use QData.Hit without
  a nonce test. Use the unary operand even with a nonzero spare.
* For a decoded middle unary select selU when present and hidden.
  For a half take the first Elig in false,true order. Use middle
  exactly when selected. Kind none gives no selection.
* In U.cells on a chain with uavail false use upperS at a start,
  upperI at an interior input. Use neither phys nor operand equality
  to select the location.
* Otherwise take none. There is no observer on a halted step.

Take H₀, Z, Hu and star to be liveH0, liveZ, liveHu and liveStar
of this sequence. Set Jx on the exterior to J of its suffix states.
This is well defined by CM and equals liveJ by First, even though
the selected gate may depend on the column. This gives hJ. All counts
are nonnegative by their definitions.

Put T equal to the sum of actual suffix fees from the source policy
(or use a larger paid T). For every index prove

    stepCharge (kind i) ≤ actualFee i.

For none use fee nonnegativity. For some use equality of the active
fee with the entry in rows 6,2,8,7,1,9,10,6 respectively for seed,
deep, guard, low, middle, upperI, upperS, suffix, then charge_le_row.
This requires the R6 classifier to include all the above observer
domains. Sum using stepCharge_split and the first equality in
[budget_of_kinds](../../src/ReaderLiveFees2752.lean). This proves
budget. The last step needs care if inactive fees are zeroed as in
[ReaderService §4](ReaderService2752.md). The full rowFee may exceed
T then. Alternatively assign a dummy zero-fee row 0 to every none
for the purpose of budget_of_kinds alone, retaining the true rows
of active kinds. The dummy row changes no served action or mark.

## 2. A weighted partition lemma

By (3) of R8 it suffices to prove the three mean inequalities on
the underlying weighted law μ. The common positive grid denominator
cancels on both sides. For each index separately first sum out
unused completions and restore the unconditional preparation order.
Never fix a source key, retained win, past observer outcomes, full
service history or selected physical destination.

For a possible test location v partition the leaves where v is
selected into disjoint classes C. Suppose within C the guessed
operand is a fixed y and the hidden value has weights
w(C,x)=∑_{b∈C, value=x} μ(b). It suffices that

    w(C,y) ≤ r(C) ∑ x w(C,x).

Indeed sum over C then v. Deterministic selection gives disjoint
unions, so the result is the expected rate times the live indicator
at this index. Sum over indices. In Lean one can use a dependent
sum over v and the image of a class key on the selected subtype,
group by value with finite sum over fibres, and apply sum_le_sum
twice. Equivalently extend every class by zero mass outside it.
No common product equivalence of the whole adaptive run is required.

Here is the closure test that justifies use of the original law in
a selected class. Start at one selected leaf. Replace its hidden
coordinate by any allowed value, preserving the frozen data described
below. At time zero the public tree and state agree. Suppose the
visible prefix through time h<i agrees. The next request then agrees.
Repeats read the same cache. A fresh request that would require a
still hidden operand skips the corresponding prescription regardless
of equality. The fallback reads the same tape index. Other available
prescriptions use unchanged data. A processed issue has the same
released entries, since revealing the selected coordinate before i
would contradict its unavailability at i by monotonicity. Consequently
the visible reply, next tree, cache and releases agree. Here equality
is required of visible data only, never the hidden storage. At i the
selection rule and guessed operand agree. This proves inclusion of
the whole allowed set from a single witness. Conversely class
membership imposes its frozen constraints by definition. This avoids
conditioning a fresh variable on the event that it was selected.

## 3. Classes and atom bounds

**D₀.** At a possible missing location fix the other independent
projections, all conditional lift functions (one entry per possible
projection), normalized owner records, background, coins and service
choices. Derive physical packet positions anew. By
[DeepRead §§2.2,4.1](Uniform2754WorkerThreeDeepRead.md) this leaves
the single projected law. In particular the record uses normalized
owner coordinates, so changing the bank moves a placement without
changing the record. Earlier unavailable uses skip even when a
candidate coincides. The miss and quarter priority rules inspect
availability only. Thus §2 applies. The atom bounds are m, rateV
and floorQ respectively. Extension of a low half by zero is
injective, and guesses outside the image have mass zero. Each
HitDQ implies the chosen equality, hence eD after summing.

**M.** Use the active record of
[PhysicalMenu §§3–4](Uniform2754WorkerThreePhysicalMenu.md), with
the other selected variables and all lift functions fixed. For
variable v its excluded set E_v consists of the other examined
indices' labels at the same site and degree. The record freezes
these and every other exclusion set. The conditional weight is
proportional to ν(x) [x outside E_v]. In particular eligibility
of an earlier side cannot change as x varies. The skip is per
candidate containing a hidden source, so every unskipped match
uses only unchanged operands. Apply §2. The denominator is
1−ν(E_v) ≥ 1−24m > 0 and the numerator is at most m. Thus each
live selected variable costs at most readerGamma. On inactive
records require no hidden selection. HitMid uses precisely this
priority order, giving eM with Z. The larger readerGamma' is
used only in budget.

**A.** Use B of [UpperLaw §§1,5.1,6.2](Uniform2754WorkerThreeUpperLaw.md).
For an interior input freeze every other hidden coordinate. Its
preceding uniform word projects with atom at most m ≤ rateC.
The final word is a separate coordinate. The service must skip on
unavailability before checking physical equality. Hence moving
the physical packet leaves previous replies unchanged by §2.

For a start first sum out raw representatives, keeping their layout
weights. Fix the other groups and interior words. Partition by the
ordered list of distinct points previously opened in this group
and their values, in addition to B. A class selected at i fixes
t ≤ 2g points because a leaf uses the same screened word on every
opening and has at most two zero cuts. The tested point is new.
For **every** polynomial agreeing at those t points the induction
in §2 preserves the prefix. At each earlier opening its requested
point is fixed by the previous prefix and its value is one of the
frozen evaluations. Hence the list, including its order, is the
same. There is no restriction from comparisons while unavailable.
The class therefore contains exactly the evaluation fibre. Over
a field of size F with 2g+1 uniform coefficients there are
F^(2g+1−t) solutions and F^(2g−t) after specifying the candidate.
Indeed interpolate on the t distinct points and add the product
of their linear factors times an arbitrary polynomial of degree
below 2g+1−t. Repeat with the new point, allowing the zero-dimensional
space. A valid candidate costs 1/F = rateP0. An invalid one costs
zero. Summing both cases of HitUp gives eA.

## 4. What the reduction uses

This proof needs the local product identities cited in §3, unchanged
usability under each variation, the indicated release and skip
semantics, and the active fee match of §1 on the **same** physical
preparation. The grid copying identity transports the resulting
inequalities even if the copy indices themselves lack product structure.
CM, PM and FF alone do not supply the local identities. In particular
a constant guessed operand chosen after seeing the tested value is
not covered. For transcription separate the weighted sum lemma, three
prefix invariance proofs and the stepCharge sum. The physical kernels
and the R6 packet classification remain inputs.

## 5. Index and rate checks for R6 and R10

A live unary at output degree e uses the **input** degree e+1.
In [DeepRead §2.2](Uniform2754WorkerThreeDeepRead.md), at j=45
degree 35 retains the low 128 bits and degree 34 retains W.
Therefore (45,34) tests the low half, paying floorQ in row 7.
Its output mark uses W. At (45,33) the input is W, paying rateV
in row 8, and the output uses C. The degree-35 call itself is a
seed. Every other missing deep input uses C, including a child
zero at a pair. A quarter also uses degree-zero C. This exhausts
the input cases and proves agreement with liveH0.

At one owner the menu index i is below 616, 274 or 211 by height.
In [LowerInputs §3.1](Uniform2754WorkerThreeLowerInputs.md) both
components of P(i) are at most floor(sqrt i). Since 616≤25²,
274≤17² and 211≤15², there are at most 25,17,15 possible indices
at a fixed half. Applying P again at an index below 25 gives
at most five possible nonces at a fixed quarter. The larger
root and upper capacities of the log image leave these tip caps
unchanged. At each variable v the selected index is itself
examined. Delete it before taking the image of the other examined
indices at this same site and degree. Hence |E_v|≤24 at a half
and ≤4 at a quarter. Repeated labels can only reduce these bounds.

With the definitions at [ReaderPath lines 56–59](../../src/ReaderPath2752.lean),

    m = floor((2^64+130)/131) / 2^185
    readerGamma = m / (1−24m)
    readerGamma' = (1+2^−60) readerGamma.

The numerator of m is at most 2^64, so 24m ≤ 24/2^121 < 1.
Thus the excluded mass is at most 24m and the remaining mass
is positive. The conditional atom bound uses readerGamma. The
row-1 fee uses readerGamma', covering the residual multiplier
since 3115008·2^−128 ≤ 2^−60.
