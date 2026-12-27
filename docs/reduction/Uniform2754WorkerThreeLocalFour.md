# Price the same four layers with two row bounds

**Paper proof on [the original sources](https://github.com/bramcohen/shrincsplus-ring-golf/tree/d2d52014889e49143e53996e69412118947a7edf/src).**
The original `IdleBound` [fails](Uniform2754WorkerThreeWarm.md#the-exact-obstruction-to-idlebound).
Keep every installed definition, including `pairRate`. Change the
proof of the physical row estimate only for an owner outside both
assignment images. The physical draw at that owner stays the same.

For any ready library W, any positive unit U and any E satisfying
`Due guide E`, put Y = `fun _ q d => Temperature.joint W q d`.
Then, in µG,

```text
∑ i : Fin 26, retainedAt i ≤ Adjusted.directPrice U Y + dutyPrice E + 123/1000.     (1)
```

With W = `sharedRaw.expand`, U = 2⁵⁰⁰ and E the natural deck,
the [two numerical estimates](Uniform2754WorkerThreePhysicalFour.md#2-bound-r-before-changing-revisions)
would give **1,062.751088447 µG**, or **1,064.133591209 µG** with the
paid low loads. The direct and terminal calculations are separate
obligations. Equation (1) gives the physical input to
[the receipt](Uniform2754WorkerThreePhysicalFour.md#3-use-the-physical-inequality-on-57fda330).
It leaves the cost of the old posted table open.

## 1. Two ways to bound a row

A [row](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBill.lean#L18-L39) fixes the width index k, load n,
position d, mask m, states g, choices r and last runs b. Take
3 ≤ n ≤ 28, H = Fin n and u = `Event.width k`. Write X for the
sum of `averaged` over the final product of sets in that row and
N for the vector of final masses. Write P = ∏ j, N j.
An `AveragedRowBound` for a cost c says X ≤ P·c for **every** set of
histories and intermediates in the definition. P ≥ 0 follows from
`Paired.totalHistory` for each final history.

Let C₀ = [netComputed guide](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickGuide.lean#L23-L44). Define C₁ by the same
formula, with the same selection `guide k n d m g r b` and the same
outer maximum with zero. Change the two boards as follows.

* Fix the root and score of the board, charts A and Z, and a named
  assignment y. Say j is **idle** if `(picks A Z).Nonempty`,
  `(y.1 i).val ≠ j` for every i, and `back r b y t ≠ j` for every t.
  The first embedding includes the distinguished owners as well as
  the early chart. The second includes both kinds of late owners.
* For a nonlive label j write v = [status g r b j](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimOwners.lean#L17-L18).
  Define F(y,j) to be `Warm.basicWeight v 1` on idle labels and the
  original [unitFee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickUnitFee.lean#L34-L39) otherwise. Keep all other
  arguments of `unitFee`, including the root and score.
* Use F in [numericFee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickNetTable.lean#L40-L59). For each y take
  the minimum over its permutations of the nonlive labels, then sum
  these minima over y. Denote the result by best₁. The identity
  permutation exists even on the empty type. As in
  [bestIff](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBestOrder.lean#L35-L58), a choice of one permutation per y
  with sum at most v₀ proves best₁ ≤ v₀, and taking minimizers attains
  best₁. Use best₁ at both the plain and the shifted root and score.

Finally set **C = min C₀ C₁ pointwise on entire rows**. Both costs
are nonnegative. Each board sums over assignments using one order per
assignment and the full signed `mix`. We never compare signed mixes by decreasing
one of their inputs. Below we prove

```text
X ≤ P · min C₀ 1,      X ≤ P · C₁.
```

Their conjunction gives X ≤ P·min C 1 by associativity of minimum
and distribution of multiplication by P ≥ 0 over minimum. This is exactly the bound with
[limitedRow C](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryOmit.lean#L34-L35). The first inequality already follows from
`netComputedLedger`, [netChecks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickNetLedger.lean#L33-L54) and
[fromBoards](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickFundedBoard.lean#L38-L63). Sections 2 and 3 prove the second.

## 2. Change a bound without changing the draw

Fix the physical histories from the row. Form a = `BatchData` as in
[fromBoards](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickFundedBoard.lean#L41-L47). The two mass equations in the row give
[a.Funded](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickFunding.lean#L31-L43). Use any initial vector q₀, for instance the
zero vector of [netChecks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickNetLedger.lean#L46-L51). Fix either board, a named assignment y
and an order σ of the nonlive labels. Start with
[a.batchRow](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickMarketRow.lean#L34-L53) for y and σ.

For each index k of this family let j = a.labels (σ k). Keep the
original row if j is outside the idle case of §1. Otherwise form
a [BidRow](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePoolBids.lean#L19-L29) with the following fields.

| Field | Value at an idle j |
|---|---|
| choices, pay, low, pool | Copy the original fields. |
| status | Constant `pending`. |
| cost | Constant in the bid, with flag function `Warm.basicWeight v (N j)`. |
| mass | Constant N j. |
| away, major | Pending is nonlive. The false-flag cost equals N j. |

**Access for every bid.** This field quantifies over every t and
every bid i, even those outside `choices`. By
[localRow](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickRows.lean#L34-L52), [owner](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePoolOwnerBill.lean#L49-L76)
and [ofBox](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePoolBids.lean#L43-L58), its pool is a
[filtered subset](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Alias29PinWideCombo.lean#L13-L17) of the owner's root set.
The inclusion `poolSmaller` supplied by `a.batchRow` puts that set
inside a.Z j. This inclusion does not use a ticket or a pick.

For each t take w′ = `target (futureTargets w q₀) t`.
Use [smaller](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Alias29PinWideEnroll.lean#L23-L26) to restrict `a.next j` to the copied pool for i.
Then [priorHistory](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePoolPrior.lean#L21-L36) at 9 transports that history to w′ with
the same v and N j. The site at zero is unchanged by `targetSite`.
The label is nonlive by `a.noncenter`. Hence
[LocalFour.basicLaw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/50697a70ae8dbdfc9251d09de3b35132f6c15c20/src/Uniform2752LocalFourLaw.lean#L50-L67) gives precisely
`Law p w′ (pool i) (Warm.basicWeight v (N j))`, which is
[Qualified](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbeSignedLast.lean#L18-L21) at pending.
The same module proves [narrow and freshAge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/50697a70ae8dbdfc9251d09de3b35132f6c15c20/src/Uniform2752LocalFourLaw.lean#L20-L48)
directly. The [access field of idleRepriced](https://github.com/bramcohen/shrincsplus-ring-golf/blob/50697a70ae8dbdfc9251d09de3b35132f6c15c20/src/Uniform2752LocalFourReprice.lean#L30-L51)
uses this restricted history in exactly that order. No equality
of pair rates is required.

**Same draw.** Call the new family a′. The
[domain and fee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbeOwnerPlane.lean#L17-L23) of each draw use just choices,
pool and pay. Therefore the sums in
[PhysicalSum.direct](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbeOwnerExpansion.lean#L20-L26) for a′ and the original family
agree term by term. In particular `a.realized` still bounds the
same packet by the direct sum for a′. One can unfold the three
definitions and rewrite the projections, splitting the idle
condition per index. No comparison of orders or distributions is
needed.

**Two scaling equalities.** The [mass and tail](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePoolBids.lean#L39-L41) of each
new row obey

```text
(a′ k).M = N j · F(y,j) false,       (a′ k).b = N j · F(y,j) true.
```

Outside the idle case these are [massRatio and tailRatio](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickUnitFee.lean#L41-L53).
Inside, [offBoth](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimUnit.lean#L33-L42) excludes the early ticket image.
The late ticket image is excluded by definition. Apply `pairNE` to
the picks, then [visitsNone and rectangle](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimRoles.lean#L19-L56).
The palette is the singleton {(none, none)}, with pay 1.
The equalities follow from [normalScale](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmCore.lean#L57-L65).
When the picks are empty every row stayed unchanged.

## 3. Pay the actual averaged row

Apply [everyFlat](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBare.lean#L77-L94) to a′ with the uniform rank. Its two
update identities hold because that rank is constant, and
[rankTotal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickGrouped.lean#L35-L42) gives total one. The live and nonlive
cardinalities sum to n ≤ 28 ≤ 78 by a.indexing.
Apply [netCost](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickUnitList.lean#L23-L32) with first = true and the two
scaling equalities. The product of nonlive masses is independent
of σ by permutation. Multiplying by the product of center masses
gives P by `invoiceFactor`. This is the computation in
[cancelAll](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickUnitInvoice.lean#L35-L55) with F and a′. For each y we have proved

```text
packet(y) ≤ P · numericFee₁(y, σ).
```

Take a minimizing order for each y and sum. This proves the
packet sum ≤ P·best₁ for each eligible pair of charts. Both board
types are covered, since the argument allowed arbitrary root and
score. The original [Accepted.itemized](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickAccepted.lean#L50-L58)
specifies the original `batchRow`, so use this packet inequality
directly at the two calls to `a.earned` in
[amountBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickCertificate.lean#L57-L73). In detail, `menusBound` with that
inequality for each eligible pair gives the two menu comparisons.
Apply `scoreMono` to each, add and average over the last row x.
This bounds the physical amount by `figure` with both new boards
scaled by P. By [figureScale](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickUnitScale.lean#L71-L80) the result is P times
their unscaled figure, hence at most P·C₁.

Finally apply [PhysicalSum.physical as in certified](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickCertified.lean#L35-L48)
to all of the final product set. The before condition, both model
conditions and nonempty final sets are in the hypotheses on X.
Use Q = n, z = `Ordinary2754.cap n` and the limits from
`Ordinary2754.forecast n` at 3 ≤ n ≤ 28. The inclusion of the
product set is reflexive. Rewriting by
[meanSum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickMeanPacket.lean#L28-L35) identifies the left side with X.
This proves X ≤ P·C₁ without a well-formed-state hypothesis.

## 4. Direct bands use the second bound

For j.val < 3 prove [Offset.PlainChecks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimOffsetMatrix.lean#L86-L94)
for C at Y. Its hypotheses supply `Well 7 g`, a plain word-seven
run p in the available set and a word-eight run b in the next
available set with positive fee product. Here r = `Choice.plain ∘ p`.
Use [PackedRow.Adjusted.toTerminal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimOffsetTerminal.lean#L80-L89) to obtain
`Prices (clearLast hb) d` and its equality at width parameter 2.
In particular we have `Clear`.

### Seat the new fees

The following is the version of
[Temperature.placed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmBoard.lean#L51-L82) for F. Take its hypotheses
except `IdleBound`, including nonempty picks. Fix B and x and put
y = `Assignment.pack B x`. Apply [assign](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimAssign.lean#L39-L56) with
the same lists, shared set, support, charges and dormant costs.
In the three parts of its quote requirement use the following facts.

| Label in the subtype of nonlive labels | Why the quote holds |
|---|---|
| In `rest` | It misses both images, hence is idle. Use [quotedAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmPay.lean#L18-L30) on p. |
| In the early image only | Its preimage i witnesses `(y.1 i).val = j.val`. F is the original fee. Use [earlyQuote](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimEarly.lean#L53-L62). |
| In the late image, including shared labels | Its preimage witnesses `back r b y t = j.val`. Use [lateQuote](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimLate.lean#L40-L54) at the first and subsequent rates exactly as before. |

The image tests are on the underlying values because the embeddings
`pool h` and `later h y` just provide the subtype witnesses.
For the early image equality of subtype elements follows by
`Subtype.ext`, and the early image of the packed assignment is x.1.
This discharges every use of the fee in `assign`.

### From one seat to a board

Keep the original [Calculated](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmBoard.lean#L202-L217) and all its
scalar inequalities. We claim its conclusion with best₁ in place of
`best` in [checked](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmBoard.lean#L228-L249). If picks are empty, F is
unchanged on all y and the old [noMenu](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimNone.lean#L37-L45) gives zero.
Otherwise take P′ and the lists supplied by `Calculated`.

1. In [localQuote](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmBoard.lean#L132-L174), replace the label
   function in `LocalPlan` by F. For each x use the seat just
   proved. The shared count is still t by `earlyCount`. The two
   padded menu lists are unchanged by consistency and `freshPack`.
   Append the same permutation of dormant fees from `priced` and
   apply `exchange`. The scalar `cell` inequality is exactly the
   supplied one.
2. Apply [allPanels](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimPlans.lean#L16-L37) to these plans with
   J = `darkLabels g r b` and c the number of live labels. It
   supplies a **single order per y** across the feasible panels.
   The vector at that order is F evaluated at the corresponding
   labels. This is the indexing used in
   [feesAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickAdjTerminal.lean#L39-L42).
3. Apply [terminal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimPanel.lean#L104-L117) to the resulting vector and
   P′. Its length is |J| ≤ n, and c + |J| = n ≤ 28.
   It bounds the sum over y of the ordered mixes by the four
   `postedPart` terms. The final inequality of `Calculated`
   pays their sum. Taking minima as in §1 proves the claim.

### From the boards to PlainChecks

Apply the claim to the two instances of `canonicalLift` in
[onePair](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmPure.lean#L71-L106). They use the original `plainPrice` and
`shiftPrice` for their early menus and
[directSlot](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimRelease.lean#L75-L83) for the late estimate.
The two boards built from best₁ are thus bounded by the same two
`finalPrice` values. Apply `fineBound` inside `stackBound`, then
`scores` to both halves of the contest as in
[realized](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmPure.lean#L123-L150). The slot condition follows from
`lowerSlot` on each eligible pair. For every x this bounds `atRow`
of the new boards by the original `Temperature.run` at
v = `maskOf 8 (Choice.plain ∘ b) x`.

Write f(v) for the `profile` of the `lookup` on the right of
`PlainChecks`. The numerical calculation in
[jointValid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmLibrary.lean#L60-L87) gives `run ≤ max 0 (f v)`
unchanged. Explicitly, substitute the terminal equality above.
The live count plus activations at each of 7 and 8 is the
cardinality of the corresponding nondark set by `onCard`, hence
at most n. Apply [jointCell](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmLibrary.lean#L20-L49) to both counts
with W ready, keeping both used and spent arguments at each word.
Use `nextMarks` with the nonzero word-seven transition to rewrite
the step, then the inequality f(v) ≤ max 0 (f v).
This uses the cell calculation of `jointValid` only.

Average over x. By [History2754.reduce as used in tariffRow](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBandsTariffs.lean#L36-L46),
the average on the right is
`∑ v, coeff 8 (Choice.plain ∘ b) v · max 0 (f v)`. It is
nonnegative by `coeffNN`, so it also bounds the maximum of
zero and the averaged contest, namely C₁. Now
`limitedRow C ≤ C ≤ C₁` proves `PlainChecks`. Applying
[matrixBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimOffsetMatrix.lean#L169-L179) gives

```text
tableCost (bill C 26 j) ≤ tableCost (Offset.directEstimate j Y).
```

## 5. Loss bands keep the first bound

For **each** band j the map C ↦ `tableCost (bill C 26 j)` is
monotone in pointwise row cost. The sign of a mask expansion in
an accelerated evaluator is immaterial. Use the defining sums.

1. `limitedRow` is monotone. In [last](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBandsMask.lean#L20-L25)
   the tag test is fixed. Each weight in
   [plainKeep](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryArrivalPlain.lean#L33-L35) is nonnegative by
   [Paired.costPos](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBandsMono.lean#L46-L51). Thus `last` is monotone.
2. In [mask](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBandsMask.lean#L41-L54), `afterCost` multiplies by a
   nonnegative average. The activation test in `kept` is fixed.
   The three sums in [jointSum as expanded in collectJoint](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBands.lean#L40-L55)
   multiply by nonnegative products of paired costs. Division by
   the nonnegative radix power preserves the inequality.
3. For [run](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBandsRun.lean#L17-L53) induct on the remaining word count,
   generalizing the activation maximum, both flags and the state.
   At zero take sums of the mask inequalities, maximum with zero
   and the average in `exit`. At a successor use the induction
   hypothesis at the updated arguments in `quoteWord`, multiply
   by the nonnegative average and apply the same kept and joint
   sum argument to `step`. Average over the stencil.
4. The weights in [numerator](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Alias29ContactsPairOwner.lean#L33-L34) are
   nonnegative natural powers and the denominator of
   [normalized](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Alias29ContactsPairCombine.lean#L12-L13) is nonnegative.
   This proves monotonicity of the root. Apply `Load.capPos`
   in [bill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBandsFinal.lean#L26-L28), then `tableMono`.

For 3 ≤ j.val use C ≤ C₀ and apply
[lossBill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimLoss.lean#L91-L103) with
[splitLoss due j](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimLedger.lean#L34-L44) **at C₀**. This gives

```text
tableCost (bill C 26 j) ≤ tableCost (lossRate (restricted j E)).
```

No new proof of `Due` is required. In particular no invocation of
the warm quote is made on a nonplain loss history.

## 6. Sum once

Apply [collectBill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBandsFinal.lean#L30-L45) to C and sum §§4–5.
In the notation of [Adjusted.amount](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmSweep.lean#L111-L116),

```text
10⁶ · tableCost (posted C 26) ≤ ∑ j, amount (fun _ => Y) E j.
```

For each load 3–28 and each position apply
[averagedCostReplay](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickBill.lean#L41-L49) to `limitedRow C`.
Its hypotheses are `limitedLow` and §1 with §§2–3. Apply
[omitRaw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryOmitRaw.lean#L24-L28) at cut 26 and z = 1664. Sum
as in [fourLedger](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickFundedLedger.lean#L29-L56), using the proved
averaged row bound in place of its call to `fromBoards`.
Loads 1 and 2 have zero actual price. The other loads contribute
four surcharges per width. The full surcharge is bounded by
[error26](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryOmitCharge.lean#L33-L35), giving

```text
10⁶ · tableCost actualFour ≤ 10⁶ · tableCost (posted C 26) + 123/1000.
```

Now [retained_exact](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754FinalLoads21.lean#L13-L25) identifies the left side of
(1). The sum of the amounts plus 123/1000 is
`Adjusted.retainedPrice (fun _ => Y) E`, bounded by the right side
of (1) by [combinedPrice](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmSweep.lean#L136-L147). This counts the
surcharge once.

For the indicated instance use [sharedReady](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRimWarmMasks.lean#L68-L72)
and [naturalChecked](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainRadiusProofJointShiftDeck.lean#L45-L53).
The direct calculation needs only the 26 numerical witnesses.
Given their prices pᵢ with p₀ = p₁ = 0, apply
[Tight.glue](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754ChainWarmProofRows.lean#L28-L48), `covers`, `planLimit`
and `total` to get direct price ≤ ∑ pᵢ. The
[proof with signed differences](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2752ChainWarmFour.lean#L72-L97)
does not use its `now` or `due` binders. This numerical step can
therefore be proved independently of the row comparison.

## Finite checks

Run [the companion script](scripts/Uniform2754WorkerThreeLocalFour.py)
with `python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeLocalFour.py`.

* It tests the 165 nonlive cases obtained by keeping an allowed
  word-eight entry on a dark run or taking a new marked release.
  The original quote fails in 34. All 165 pass with the new fee.
  These are local cases, without a claim that every one is reached.
* It enumerates 17,811 pairs of injections with distinguished
  prefixes on up to four labels and two choices per ticket slot.
  The image test agrees with the singleton test after excluding
  distinguished owners. The cases include 3,314 idle and
  42,856 shared label occurrences.
* For 11,111 ordered inputs of length zero through four, it compares
  coefficients of every terminal value in the
  [physical receipt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePoolReceipt.lean#L19-L25) with the mass product
  times the [normalized expansion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/d2d52014889e49143e53996e69412118947a7edf/src/Uniform2754OrdinaryHistoryProbePickUnitList.lean#L16-L22). This includes
  a zero pair for an empty palette and a pair for which padding
  changes the first coordinate.

The checks exercise the local identities. They do not evaluate
a physical row, prove a Lean theorem or certify either numerical sum.
