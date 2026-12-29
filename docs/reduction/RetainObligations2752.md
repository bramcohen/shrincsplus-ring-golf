# Inputs to the installed retain bound at 2,752

## Statement

At `744e4ee9d0`, put H = 2^500, W = sharedRaw.expand,
X = (fun _ q d => W.shifted q d), Z = (fun _ q d => Temperature.joint W q d)
and P = Adjusted.directPrice H. Use the width ceilings U(q,i) from
[WalkSum](scripts/Uniform2754WorkerThreeWalkSum.py), with i indexing
16, 32, 64 in that order. Write U(q) for their sum. In µG assume

1. **Installed price** (missing). Adjusted.directPrice H X ≤ 1072498194/10⁶.
2. **Natural Walk** (missing). For every t : Fin 28 with 3 ≤ t.val+1,
   Radius.Reuse.Later.joined t ≤ U(t.val+1)/10⁹.

Then Σ retainedAt ≤ 1176.212097664 + 0.123, as in
[RetainDelta](RetainDelta2752.md). Take F = 1176.213 for
[packed](BandPacked2752.md) or [Fold](BandRebalance2752.md).
Neither Tight.Witness nor Temperature.Current is needed.

**Proof.** By [RetainCost §2](RetainCost2752.md), use Library.offsetValid
with sharedReady, then Adjusted.retained and combinedPrice with
naturalChecked. The result is bounded by P(X) + dutyPrice (naturalDeck
gridUnit) + 0.123. In the following, J abbreviates the module prefix
Uniform2754ChainRadiusProofJointShift. JJoined.measuredBound bounds
this dutyPrice by the sum of measured t over Fin 28. The first two
terms vanish by forwardRate. For the remaining terms use
JLightJoined.joinedBound followed by assumption 2, giving 103713903664
billionths by summing U. Adding assumption 1 proves the claim.

### Backup only

Restrict assumption 2 to q = 6,…,28 and use these direct bounds on
measured in place of the first three Walk inequalities.

| q | Module suffix and theorem | Billionths allowed | U(q) |
|---|---|---:|---:|
| 3 | LightPriceThree.paidThree | 350957700 | 20 |
| 4 | LightFourOnce.paidFourOnce | 54626071 | 630 |
| 5 | LightFiveTotal.paidFive | 976935797 | 16156 |

Replacing the first three entries adds 1382502762 billionths,
giving 105096406426. Adding assumption 1 gives F = 1177.594600426.
This saves 72 stage comparisons. The existing small-load declarations alone
do not imply those three Walk entries.

## Declarations and import gaps

Let R abbreviate Uniform2754ChainRim. Counts are distinct missing
modules in the transitive local import closure of each entry point,
stopping at the first absent module on a path. All are listed by
tools/build.py as excluded tables. Counts overlap.

| Module | Source available | Missing imports |
|---|---|---:|
| ROffsetLibrary | Library.offsetValid for the shifted guide | 363 |
| RWarmMasks | MenuDP.sharedReady | 401 |
| RWarmSweep | Adjusted.retained, directPrice and combinedPrice | 401 |
| JDeck | naturalChecked for any positive R argument | 413 |
| JJoined | measuredBound | 421 |
| JLightTop, JLightTotal, JLightJoined | flightUpper, entire, joinedBound | 428 each |
| JLightPriceThree, JLightFourOnce, JLightFiveTotal | backup only | 431, 429, 431 |
| WarmDirect2752 | conditional price of Z | 401 |

The union for the first six rows is 428 excluded and zero unlisted
modules. For example the tree lacks Alias29ColumnSplit. The local
checkout alone cannot certify these declarations. An isolated build
needs the omitted sources or their replacements. This dependency
count says nothing about the size of the final proof.

The shifted guide uses PackedRow.Library.offsetValid W
PackedRow.MenuDP.sharedReady. Its conclusion unfolds to
Adjusted.Direct guide (fun _ => X). The second argument of retained
is Radius.naturalChecked at positive gridUnit. The module
Uniform2752LocalFourRetained offers retainedFour with FourDirect
as a premise, but the ordinary retained already applies here.
Neither structural bound supplies assumption 1.

## Warm inventory

The [direct aggregation theorem](../../src/WarmDirect2752.lean)
Direct2752.direct_of_loads already proves P(Z) ≤ 958.914184783
given a witness at each q = 3,…,28. Its precise missing premises are

    ∃ K : Local, localCharge H t K ≤ Direct2752.price t,    t = q−1

for q = 5 and 8,…,28. The price vector is in the same module.
For module names use Wp = Uniform2754ChainWarmProof and
B = Wp followed by TraceLagHorner. Here “present” means a declaration
in the source tree with the required numerical ceiling.

| q | Endpoint on main |
|---|---|
| 3 | WpQ3.loadThree present |
| 4 | WpFourPrice.loadFour present |
| 5 | WpFiveTightStart.billQ5 present, WpFiveTightPrice missing |
| 6 | WpSixPrice.loadSix present |
| 7 | WpSevenPackedPrice.loadSeven present |
| 8 | BMenuQ8Total.loadEightVia conditional, BMenuQ8Load missing |
| 9–28 | BAnySmall.loadVia conditional, BAnyQqLoad missing for each decimal q |

[WarmInputs](WarmInputs2752.md) indexes a different snapshot.
In particular the grouped sum neither supplies its local policies
nor prices X. To use this route for assumption 1's role, **replace**
assumption 1 with the witnesses and P(X) − P(Z) ≤ 154.315223.
Addition then gives P(X) ≤ 1113.229407783 and the larger of the two
F values becomes 1218.325814209. The numerical comparison in
RetainDelta still needs a proof for either choice.

## Walk inventory and sufficient missing certificates

For t = q−1, JLightJoined uses flight3 through flight19 and
JLightTotal.entire at settings3 through settings19. Thus for these
loads joined t already unfolds to the sum of eight subtotals.
For q ≥ 20 it unfolds to **measured t**. A price check on subtotals
alone cannot cover this latter range.

For each q = 20,…,28 choose thresholds S at t as in
[WarmStages](WarmStages2752.md), with u = Event.width i and
w = 10⁶ Load.commonPrice i t · Load.unitCap i positive.

    S i t = (⌈10000 u^q / w⌉, ⌈10000 · 2^192 / w⌉)

Supply Reuse.Check grid S t and Reuse.ready grid S t. Explicitly,
for each i : Fin 3 and j : Fin 6 set
v = binding grid u q (S i t).1 (S i t).2. Prove v.test j.val = true
and HasLight v j.val. These 162 pairs suffice by the list-all test
in JReplayTotal and the definition in JLightTop. Apply flightUpper
grid validated S t and then entire. This proves joined t ≤
Σ p < 8, subtotal grid S t p. The generic late check constructor
in Uniform2754LightFlight needs its rows. The parametric
terminal_of_flights_at in Uniform2752LightComputedFlights still
requires late checks and a computed receipt bound.

For every remaining load (6–28 or 3–28), using S = settingsQ through
19 and the above S thereafter, supply three width inequalities

    10⁹ w · Σ p < 8, Σ d : Fin 4,
      finalTicket grid gridUnit i q (S i t).1 (S i t).2 d p ≤ U(q,i).

These suffice by commuting the finite sums and unfolding subtotal.
One integer certificate per width uses w = W₀/D with positive D.
For b = 1,…,7 take A_b to be the sum over d of the natural numerators
in [finalTicket](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean)
at p = 7−b. Prove L_b = 2^192 deckUnit gridUnit i q b positive and

    Σ b = 1,…,7, ⌈10⁹ W₀ A_b / (D L_b)⌉ ≤ U(q,i).

Each ceiling bounds its rational summand. Prove p = 7 zero separately
by the two mask tests of WarmStages. Its denominator has a different
form. This leaves 483 potentially nonzero terms for the shorter
route, 546 for the full one. The width comparisons and late
flight inputs remain open on this route.

## Reproduction

Run `python3 -I -B docs/reduction/scripts/RetainObligations2752.py`.
It compares the indexed endpoints with the price vector, reads
the small-load amounts, checks the flight references, sums both
budgets and walks local imports. The checked entry points have
363–431 transitive imports listed as excluded tables, including
Alias29ColumnSplit. This distinguishes source presence from an
isolated build. The inventory checks neither kernel acceptance
nor the numerical Walk inequalities.
