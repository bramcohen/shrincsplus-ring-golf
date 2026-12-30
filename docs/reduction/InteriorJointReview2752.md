# Interior joint review at 4b949e11e

**Verdict.** The tick addition and single scaling in
[the handoff](InteriorHandoff2752.md) pass. The physical comparison
in [joint closure](InteriorJointClosure2752.md) §3.4 Step E remains
open. The examples below concern intermediate claims. They do not
disprove the joint inequality.

## What the matching sum needs

Fix the external choices in Step E. For each monomial and physical
label assignment one needs a bound by a **sum over edge choices**,
followed by a bound on the total assigned to each configuration and
label vector. The target at that point is exactly
`Model.Assignment.amount` in Uniform2752InteriorBandMatching.
`Assignment.compare` bounds this amount from above. It never proves
the physical input is below it.

* A matched head pays only δ/2048 outside the label sum and has
  conditional label weight one on its predecessor. Step E assigns
  every consecutive root-to-next pair to this case while invoking an
  upper bound containing an additive exit term. Even numerically
  2/2048 ≤ (1+1)/2048 does not imply 2/2048 ≤ 1/2048.
  More directly, take a direct site at date 8 and a direct site at
  date 19. After 11 fair turns, 2048 distinct destinations have
  positive probability, yet **every** excess is zero by
  Uniform2752InteriorBandEdges. For instance from point 0 to point
  0 the all-zero word contributes 1/2048. These are sites in the
  abstract interface. A restriction to realized sites would need
  its own proof. `BandSites.rate_bound` merely compares two deterministic
  excess prices.
* The needed identity before summation is distributivity of
  ∏ᵧ (bᵧ + eᵧ) into the sum over subsets T of heads of
  (∏ᵧ∈T eᵧ)(∏ᵧ∉T bᵧ). Here b must include the unmatched transition
  and exit allowances, e only the eligible excess with prescribed
  label. First prove a product majorant on each fixed trajectory
  history. Then prove that the summation over histories mapping to
  the same configuration and labels respects the remaining weights.
  Conditioning on the entire trajectory and subsequently using
  unconditional hit probabilities is invalid. A fair bit conditioned
  on its being zero has success probability one for that event.
  The history sum or a sequential exposure argument is essential.

## Ordering and exclusions

1. `Model.ok` in Uniform2752InteriorFoldRootElim checks root order.
   An unrooted head passes `allowed` for every root. For a singleton
   direct root at 8, with a single arrival at 1 in Y, pointing the
   direct site to that arrival passes the combinatorial tests.
   The excess is zero. Nevertheless `Assignment.valid` quantifies
   over **all** ok configurations. Use zero label weights in the
   zero-excess case, retaining the prescribed charges and bijection.
   For positive excess the lag lower bound is from the **root**.
   A first site of root 8 with age 8 at point 0 and an arrival at
   18 at point 0 satisfy Eligible with lag one (dates 17,18),
   excess 1023. `RootDeduct.order_of_lags` assumes t+10 ≤ s and
   concludes t < v from s ≤ v+9. It proves no lower bound on
   site-to-site lag. For positive edges use chronological order
   within each group and the root threshold across groups. An
   A-root cannot point to an earlier group. A first-root edge
   to an arrival must end after the first block starts. A D-root
   cannot point back to the first root or to an earlier block
   of arrivals. Guard heads can go last.
2. `Ordinary.excludes` needs a ≤ s ≤ a+10. With t=11, s=11,
   the post-block a=12 violates the first inequality. A marker
   of t=11 at s=20 with entering a=8 violates the second.
   These are allowed date windows. The proposed blanket
   application in E.3 fails. Use separate witnesses for the
   post-block labels already centered and for later arrivals,
   including `ending_exclusion`'s same-date inequality and
   `Framed` hypotheses. For an earlier block show the actual
   restricted window or use survivors and recheck the deduction.
   `first_exclusion` also requires fresh labels and a bound on
   the exit set. A rank bijection alone gives neither.
3. `Labels.Order.Valid` quantifies over every nonzero prefix.
   The indicated order puts A sites before earlier arrivals and
   first markers before arrivals in their block. A prefix of
   labels need not specify the center sets or exits used for
   deductions. A sufficient invariant is that every live prefix
   admits a physical completion for the fixed external data and
   the excluded set is computable from that prefix and those
   data, or at least common to all its completions. For example,
   two completions excluding respectively {0} and {1} give no
   common one-label deduction. Pruning impossible extensions is
   safe only with a proof that every contributing assignment survives.
4. In Uniform2752InteriorBandRates, `basic 16 4 6 = (0,1)`
   since 16·64 = 1024. Thus the proposed L ≥ q from date 6−k
   is false. At date 7 the same arguments give (8192,1920),
   so even half the resulting rational is below 4. At date 12
   the numerator of the hit count is ceil(65536/2049) −
   floor(4096/2049) = 31, whereas the asserted one-start count
   ceil(4096/2049) is only 2. Count the union over possible
   starts, subtracting the target start. Keep the independent
   arrival bit outside the label bound as in `Arrival.divisor`.
   The zero regime needs a separate geometric impossibility proof.
   `Layout.Bill.fits` also requires deduct ≤ basic on all sites.
5. The compulsory arrival is already a first marker with its
   arriving bit charged in the mixture. Step E includes it again
   in Y. In `Layout.model` a root site cannot belong to Y. Making
   a second copy at the same date with the same label contradicts
   the claimed strict date order. Use only extras in the arrival
   product, as in `Arrival.compulsory`, and identify the forced
   center update separately.

The landed Uniform2752InteriorJoint files give description and
cover infrastructure. `Family.mass` sums weights of choices mapping
to a description on E. A concrete population and the upper bound
on this mass are still required. `Desc.nearCase` is Fin 11, versus
Fin 8 in §2.1 and the separate Fin 13 change code. Specify the
encoding, deriving compulsory age from the date field of the arrival.
A change confined to the first block has carried code zero.
Hence the trace alone cannot determine the free slot or compulsory
bit in E.2. Sum over local alternatives **inside** that block
before forgetting the code. `Program.trace_pay` handles marks
only after its full product inequality has been supplied.

## One scaling and the exact arithmetic

Use [load bound](InteriorLoadBound2752.md) §§1,5. Fix the endpoint
choice before matching, or certify every integer rate. At fixed h
sum i, types and columns 7a+z with a ≥ f before taking maxima over
h and samples. Do not assume monotonicity of the adaptive choice.
For D=65535 and K ≤ 256 nonempty additive pieces with sum ≤ H,
the sum of ceilings of D times their shares is strictly below D+K,
hence ≤ D+255. The gap to 257/256 is 255/(256D).
This covers 105 additional units if H ≥ 2^183 since
105·256D < 255·2^183. Require zero contributions for H=0.
This proves the rounding implication conditional on the local
checks and envelope. It does not certify the underlying shard data.

`FirstTerms.exact_mix` is nonnegative linear after casting the
numerators. In `PhysicalDate.first` divide rate and outgoing weight
by λ=257/256. Keep the individual steps unchanged. Require the cap
for **all** d, extending rates by zero where needed. At b=j/4
use only first or inactive rows. The identical mark and guard
and the unique occurrence of b in pathW give charge' = charge/λ,
including on zero paths. Thus `BandProof.pay` holds for price/λ
conditional on the unscaled physical inequality. Apply
`BandProof.bound`, multiply back by λ and use the path comparison
with the original price. `sound_of_programs` directly with price/λ
would require avg mass ≤ avg mass/λ, false at mass one.
Carry the scaled inequality through the nonnegative pair weights.
Use `images2752_low_bill` with J=4271/2. The stronger
`images2752_low_bill_of_ticks` requires 2224520771.

I summed the 25 rows of §4.4 excluding the totals row and compared
all 75 spill entries to Uniform2752InteriorFoldSpill.spillTab.

| u | pair ceilings | spill |
|---|---:|---:|
|16|1632531462|1605252|
|32|560484232|2075920|
|64|27752549|71356|
|sum|2220768243|3752528|

257·2220768243 = 256·2229443118 + 243. Adding spill after rounding
gives 2233195647. Scaling everything gives
257·2224520771 = 256·2233210305 + 67, hence 2233210306 ticks.
The cap is 4271·2^19 = 2239234048, leaving 6023742 ticks.
This checks the totals from the stated pair ceilings independently
of the unproved physical comparison and per-pair evaluation.

## Smaller state and a necessary terminal correction

The proposed raw address fails `physical_program.terminal` even at
a state with change=1, flag=0, count=0 and zero guard. The premise
requires change=0 for every state. Define the terminal predicate T
by change=0, flag in {0,4}, count ≤ 12 and exceeded=false. Use

    a b s = if b = 11 ∧ ¬ T s then ⟨0,0,0⟩ else raw s

and guard zero off T. Assuming 0 ≤ physGuard 0 0 (a sum of
nonnegative terms), the terminal inequality off T follows by
nonnegativity. On T it is equality. Require every component step
entering boundary 11 to vanish off T. Then the change to the
address preserves `PhysicalStep.link` on its nonzero support and
every `sideCost` by rewriting as a sum of indicators and splitting
on zero weight. No entry address changes.

Drop layer entirely. Take X = Fin 13 × Fin 8 × Fin 29 × Bool,
6032 states instead of 72384. Each trace position already specifies
the layer. For a formal reindexing, write i_b x = (b,x). Restrict
init to i_0, guard to i_11, each mark and weight at b to
(i_b s,i_(b+1) x), and project the trace pointwise. For a fixed
projected trace there is exactly one correctly layered lift.
All description traces are correctly layered, hence the fibers
over the lift and projection agree. Products and marks agree
termwise. Initial mass at count c comes from the single state
(0,0,c,false) if c ≤ q, and otherwise from no states since
choose q c = 0. Successor sums lose only zeros provided each
component weight vanishes outside layer b+1. This removes a
factor 12 from each state sum and 12^12 from the ambient trace
cardinality. These are cardinalities, not kernel timing claims.

Finally the local-mode remark in §3.4 item 1 reverses the change
direction. Read `ChangeSource` with `PhysicalDate.ordinary.addr`
and `PhysicalStep.link`. In forward time plain takes 0 to 0,
old takes d to d, localOp takes d to 0. At the first block
the incoming code is zero and each alternative emits its own
continuation code (zero for a local operation). Use the stored
flags lookup for old codes, requiring uniqueness. This agrees
with item 2's carried interval and permits a nonzero code after
the first block.
