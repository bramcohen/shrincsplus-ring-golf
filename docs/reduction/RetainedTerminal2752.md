# Retained terminal charge at 2,752 bytes

**Paper comparison for 2.1.2, awaiting independent review.** The new
part is the comparison of the two terminal menus on the support of
the ticket sum. For the numerical conclusion I use the tagged walk
estimates of [LastWalk](Uniform2754WorkerThreeLastWalk.md) with all
their paper hypotheses, including the identifications of the program,
rank tables and books in [Walk §1](Uniform2754WorkerThreeWalk.md).
The warm direct price is a separate obligation.

## 1. Result and interfaces

Write N for `Radius.naturalDeck gridUnit`, C for
[`Radius.chargedDeck`](../../src/Uniform2754ChainRadiusProofTenBudget.lean)
and R for `gridUnit` = 10⁶ · 2³²⁰. For each i in Fin 28 with
q = i.val+1 in 3,…,28 the claim is

    rowCharge i ≤ measured i ≤ joined i ≤ U(q) / 10⁹.              (1)

U is the integer upper sum in the four walk tables of §6.
The first inequality is proved below on paper. The second is
[joinedBound](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean).
The third uses the numerical paper inputs. In particular

    Σ_{3≤q≤28} rowCharge (q−1) ≤ 103.713903664 µG
                               ≤ 117.578906 µG.

The balance is **13.865002336 µG**. By `zeroCharge` and `charges`
the left side is `dutyPrice C`. Equivalently give `allocation`
the vector U/10⁹ extended by zero at q=1,2.

The decks are different bounds on the same guide.
[TenBudget.retain](../../src/Uniform2754ChainRadiusProofTenBudget.lean)
and [four_at_charged](../../src/Uniform2754ChainBandsPostedGuide.lean)
use C. The 2,752 [four_at_natural and four_total_at](../../src/Uniform2752ChainWarmFour.lean)
use N. Both applications are available. The latter has its own
proof at the level of the retained term. In
[JointShiftDeck](../../src/Uniform2754ChainRadiusProofJointShiftDeck.lean),
`naturalChecked` proves Due for N and `naturalRetain` applies
`exactPrice hu (naturalChecked (by decide))`. Thus for unit > 0

    Σ_i retainedAt i ≤ directPrice unit (fun _ q d => directWord q d)
                         + dutyPrice N + 123/1000.

[measuredBound](../../src/Uniform2754ChainRadiusProofJointShiftJoined.lean)
bounds this terminal part by Σ measured. That route does not require
the new comparison. Neither application changes the guide or assumes
equality of the decks.

## 2. The gate on a ticket with positive weight

Fix a width u = Event.width i₀, q as above, position d and both
input flags. Write k = w.k for a window w, E,L for the two entrants,
c = E+L, and P = k+c. Take any address in
[tenMenus](../../src/Uniform2754ChainRadiusProofTenInvoice.lean).
Its decoded frequency h satisfies
[Possible](../../src/Uniform2754ChainRadiusProofTenCaps.lean).
In particular b = mass h (fun _ => 1) satisfies b+P = q. If there
is no address the menu is zero and the comparison is immediate.

Let m be a [selected mask](../../src/Uniform2754SmallDueTerminal.lean),
l = Partial.due incoming d m, f = |l|. For a stay count s that
contributes to [endTicket](../../src/Uniform2754SmallDueTicket.lean),
we have

    s + f ≤ P.                                                     (2)

To see this, expand each ticketPrice by
[ticketEq](../../src/Alias29ContactsPairPanel.lean) as an average
of [normalizedPrice](../../src/Alias29ContactsPairCollapse.lean).
The [factory](../../src/Alias29ContactsPairFactory.lean) is a disjoint
sum of sizes k,E,L. In every summand of
[sumRaw](../../src/Alias29ContactsPairLinearize.lean) there is an
injection from l × Bool into these P labels and a choice from
[offers](../../src/Alias29ContactsPairRoles.lean) at each label.
At the f distinct images of (j,true) a nonempty offer must be an
outer [reserved choice](../../src/Alias29ContactsPairChoice.lean).
Both choices are muted. Their counting shape is a visit, which
is never live at slot 3, as in the muted case of
[mutedRelease](../../src/Uniform2754ChainRadiusProofJointPrune.lean).
Thus these f labels are disjoint from those counted by
[stays](../../src/Alias29ContactsPairWindow.lean). This is the
argument of `muteMin` on the factory itself. It holds for every
summand, even when a particular factory choice cannot be realized in
the original walk. If the injection or choices do not exist the sum
is empty.

We will compare quotes only for s satisfying (2). This suffices even
though [resolve](../../src/Alias29ContactsPairLinearize.lean)
contains a subtraction. For nonempty l the coefficients of the two
tickets are both 1/8. For empty l the result on a continuation K is

    T_true(K₀) + (T_false(K₁) − T_true(K₁))/2.

Here T is ticketPrice for the indicated Boolean. By `rawThin`, at
fixed evidence the true raw product either equals the false product
or is zero. All other factors in the two normalized sums for K₁ are
identical and nonnegative apart from K₁ itself. Hence the difference
is a positive linear functional of K₁. This also proves monotonicity
when the continuation depends on the second index of resolve.

## 3. The surplus indices in compactQuote

Put h′ = upperProfile q d w E L (flags h). The decoding in §2 is
zero off the ten codes by inspection. Apply `decodeEq` to h itself,
using its actual tier sizes and flags. Thus the decoding hypothesis
of [liftTariff](../../src/Uniform2754ChainRadiusProofJointOwnerBook.lean)
holds, even if the originally chosen address had redundant fields.
[envelopeSizes](../../src/Uniform2754ChainRadiusProofJointOwnerLift22.lean)
preserves b and the young count A = mass h (fun x => x.2.2.2).
[allowBillFlag](../../src/Uniform2754ChainRadiusProofJointOwnerBookMenu.lean)
puts flags h in the family menu.

Fix s satisfying (2). The left quote is compactQuote at h. The right
quote is bookQuote for oneBook R at h′. If the left gate fails the
comparison follows from nonnegativity of the right quote.
Otherwise

    s+b+f ≤ q,      2f ≤ c < 26+2f,      f ≤ μ ≤ 2f ≤ c ≤ q−b,     (3)

where μ = f+j for any 0 ≤ j ≤ f in compactQuote. The first inequality
uses (2). By [oneQuote](../../src/Uniform2754ChainRadiusProofJointShiftLite.lean)
the right gate succeeds and the right value is exactly

    tariffPrice h′ s R F,     F = chosenFees R q d m f.

The value does not depend on μ. The right gate may allow fewer
indices j. In particular (3) does **not** imply s+b+μ ≤ q.
Invoking `bookOK` for every left index would leave a gap.

We prove histTotal q u d m h s μ ≤ tariffPrice h s R F for every
left index. If f = 0 then μ = 0 and s+b+μ ≤ q holds. Use
[onePaid](../../src/Uniform2754ChainRadiusProofJointShiftLite.lean)
at the selected mask, then
[tariffHist](../../src/Uniform2754ChainRadiusProofJointOwnerFamily.lean).

If f > 0, specialize the proof of tariffHist to this b and A as
follows.

1. The identity [shareTable](../../src/Uniform2754ChainRadiusProofJointShare.lean)
   with tableDefault requires only s+b ≤ q. It expresses histTotal
   as lookup of the shared table. Also b ≤ q ≤ 28 and A ≤ b by
   `sizes` and A = tierSize h 1.
2. For p ≤ b, t ≤ p, either bit, D ≤ b−p and each required index
   of the channel, apply
   [oneDirectG](../../src/Uniform2754ChainRadiusProofJointShiftGroupPaid.lean)
   with the same tableDefault. Its hypotheses on μ are positivity,
   f ≤ μ ≤ 2f and μ ≤ q−b. Its separate size hypothesis is s+b ≤ q.
   These all follow from (3). As in `groupPositive`, use
   [topDivEnough](../../src/Uniform2754ChainRadiusProofJointOwnerUnmuted.lean)
   at the positive common denominator and R. This bounds each such
   shared entry by the corresponding entry of groupWords f divided
   by R. For positive f this is exactly F/R.
3. These are the fixed b,A inequalities passed to
   [reachableLookup](../../src/Uniform2754ChainRadiusProofJointHotSpan.lean)
   in tariffHist. Apply it, include the maximum with zero, and use
   [ownerPriceBound](../../src/Uniform2754ChainRadiusProofJointOwner22.lean)
   with channel F b s A divided by R. This gives the claimed
   tariffPrice bound. The stronger size hypothesis in tariffHist
   served to instantiate TariffCheck at b. Step 2 supplies its
   conclusion directly.

Now liftTariff increases the bound to tariffPrice h′ s R F. It is
nonnegative and uniform over j, so it pays the maximum with zero
and the supremum in compactQuote. By §2 this comparison passes
through endTicket, then through the sum over selected masks in
[billEnd](../../src/Uniform2754SmallDueTotal.lean). The same flags h
work for every mask of this invoice. The family maximum contains
that bill and zero. Taking the maximum over addresses proves

    tenMenus i₀ q d incoming first w E L
      ≤ familyMenus R (oneBook R) i₀ q d incoming first w E L.     (4)

## 4. Comparing the decks

For any marked state x and block a ≤ 7 we obtain

    0 ≤ C i₀ q d a x ≤ N i₀ q d a x.                              (5)

Here q is still in 3,…,28. No reachability hypothesis is needed on
x. In [refinedTable](../../src/Uniform2754ChainRadiusProofTable.lean)
the gate on entrants is common, the maximum with zero preserves
order and [row](../../src/Alias29ContactsPairTab.lean) has nonnegative
coefficients. This proves the comparison for onLast and for the
continuation in [deck](../../src/Uniform2754ChainRadiusProofDeck.lean)
using (4).

For earlier blocks, [sharedTag](../../src/Uniform2754ChainRadiusProofShare.lean)
is order preserving in its continuation by the resolve argument of
§2 applied at the indicated block. The input state fullStep depends
on the stay count and the tag, with the same state in both terms of
the difference at tag 1. Thus [tariff, charge, roll and early](../../src/Uniform2754ChainRadiusProofRoll.lean)
preserve order, by induction on the remaining steps. The maximum in
tariff also makes the early charge nonnegative. This proves (5) with
the family deck on the right. To identify it with N, use exactly the
equalities in the proof of naturalChecked. At a=7 use rowPriceEq.
At a<7 use continuationEq and Numeric.earlyEq for u in {16,32,64}.
These are equalities of evaluations before applying Due.

## 5. Passing to rowCharge without a sign assumption

Here it matters that the forward rate already accounts for the sum
over secondary bands. We give the precise change to
[singleUpper](../../src/Uniform2754ChainRadiusProofJointShiftPass.lean).
Fix u,q,d, abbreviate the two corresponding terms by C and N, and
take the same Accounts hypothesis with lanes shelf at unit 2^500
as in [singleRateBound](../../src/Uniform2754ChainRadiusProofJointShiftRate.lean).
For every Sound state x, band set J and p ≤ 7,

    Σ_{j∈J} lossRoll u 26 q (selectTerm j C) p x
      ≤ singleCost u q A N p x,                                   (6)

where A is that lane family. Indeed, for a ≤ 7,

    Σ_{j∈J} selectTerm j C a x ≤ N a x

since at most the single index dueAt a contributes, and (5) holds.
For p=0 each left term is the maximum of zero and its selected
charge at 7. These charges are nonnegative, so the displayed bound
at a=7 proves the base. In the step from p to p+1 put a=7−(p+1).
The left side of the recurrence uses the same traces as singleUpper.
Each selected charge is nonnegative by (5), and pairPositive gives
nonnegativity of the tagged estimate. Remove the outer maximum and
split the sum. Bound the selected charges by N at a as above.
Apply pairMany to the traces using the same safe and stop clauses
of Accounts. Its two continuation requirements are lossNN for
each left trace and the induction hypothesis at the state supplied
by Sound.advance. They yield the pairedStep with the singleCost
continuation for N. Adding N at a gives (6). This argument avoids
any separate monotonicity assumption on signed rank coefficients.

At fixed i, expand [lossRate](../../src/Uniform2754ChainRimLoss.lean)
on each restricted charged deck. Interchange the finite sums over
bands and d and factor out unitCap. Use rootMany on the initial
states just as in singleRateBound. For initial count h ≤ q the
state with h lit and all other counts and marks zero is Sound.
Use (6) at p=7 and J=secondaryBands, with the same ledger instance
as singleRateBound. This gives, at each width,

    Σ_{j∈secondaryBands} lossRate (restricted j C) i₀ i
      ≤ singleRate (2^500) N i₀ i.

Multiply by the nonnegative commonPrice i₀ i, sum over widths and
multiply by 10⁶. The left side is rowCharge i by exchange of sums.
On the right [forwardEq](../../src/Uniform2754ChainRadiusProofJointShiftJoined.lean)
gives measured i. This proves the first part of (1) before summing
over loads.

## 6. Exact replay and dependencies

Use the full tagged walk. [RetainTMajorant](RetainTMajorant.md)
takes a maximum over tags for the natural deck. Its partial table
already costs about 90.43 µG at q=6,…,16. That is a different upper
bound and is unnecessary for (1). No extrapolation in q is used.

| Loads | Walk input | Billionths of a µG |
|---|---|---:|
| 3–9 | [Walk](Uniform2754WorkerThreeWalk.md) | 36,608,571 |
| 10–12 | [Spill](Uniform2754WorkerThreeSpill.md) | 833,798,375 |
| 13–19 | [HighWalk](Uniform2754WorkerThreeHighWalk.md) | 29,230,677,762 |
| 20–28 | [LastWalk](Uniform2754WorkerThreeLastWalk.md) | 73,612,818,956 |
| Total | 26 loads × 3 widths × 8 stages | 103,713,903,664 |

Through q=19 the input is a bound on the eight subtotals in joined.
From q=20 onward joined is measured by definition. The latter
rows use the Check and Ready arguments of LastWalk §1 as well as
the numerical walk. The paper hypotheses there and in Walk §1
remain necessary. Neither a table addition nor a walk transcript
certifies the identification of a generated Lean input with the
mathematical function used by the replay.

From the repository root, run the [comparison script](scripts/RetainedTerminal2752.py)
with Python 3.11 or later and assertions enabled.

```sh
python3 -IB docs/reduction/scripts/RetainedTerminal2752.py
python3 -IB docs/reduction/scripts/RetainedTerminal2752.py --full
```

Both commands check the mask sizes and scalar implications of
(2)–(3), read the target from TenBudget, and add the four published
tables using [WalkSum](scripts/Uniform2754WorkerThreeWalkSum.py).
The mask loop includes both input flags and all selected masks.
After projecting to f it enumerates q,b,c,s,f,j with the left gate
and (2), including every split E+L=c through its common sum.
There are 113 selected mask tuples and 579,135 scalar tuples.
Of these, **43,937** have s+b+μ > q. These counts concern the
enlarged arithmetic domain, without a claim of reachability.

The second command additionally runs
[Walk.py](scripts/Uniform2754WorkerThreeWalk.py) for q=3,…,12 and
[HighWalk.py](scripts/Uniform2754WorkerThreeHighWalk.py) for q=13,…,28
and checks all 624 stage entries for nonnegativity, final zero and
agreement of their width sums with the tables. It needs a C++20
compiler with unsigned 128-bit integers and can take hours. For a
split run, pass all the raw transcript paths as positional arguments
instead of `--full`. Each load must occur exactly once. Both routes
give the balance 13,865,002,336 in billionths of a µG.
