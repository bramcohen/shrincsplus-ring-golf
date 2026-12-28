# Row-zero coefficient upper bound after marked resize

**Historical calculation.** The marker factors shared through `three_grid_upper.lanes` use 1/1024 for grade zero. [The actual grade-zero charge](ThreeGridPooled.md) is 1/512. The old script is retained to reproduce these tables. Do not use their totals as upper certificates. The [slot pilot](ThreeGridSlots.md) uses the corrected factor.

**Paper calculation.** Use [the revised marked account](ThreeGridResize.md), leaving all original lane options and all other accounts unchanged. The result is an upper bound for each **head-averaged** grid cell at any supplied nonnegative, head-independent continuation, with a common table per cut. It includes the row weight, label factor, unit cap, grant and census factorials. It needs an upper table for the actual chosen Menu to yield a certificate. Neither an admissible Menu nor a numerical upper table is constructed here.

Run `python3 -I -B docs/reduction/scripts/three_grid_upper.py`. It emits positive rational coefficients as j,k,K,A,B,C,D,numerator,denominator. There are 14,238 entries over 72 cells. Run with one argument, a CSV of unscaled continuation values b,K,A,B,C,D,numerator,denominator (optional header starting with b), to obtain j,k,old ticks,new ticks,increase. Required zeros must be explicit. The script rounds each cell up in units of 2⁻³² μG, keeps the larger of this and its booking, and reports the added ticks beyond the shared reserve and debits. A numerical table without outward error control gives only an estimate.

## 1. A forced ordinary path

Write t=j+1, b=4⌈t/4⌉, f=max(0,b−8), lag=b−t, w=16·2^k. Orient the target turn at j to zero. There are three prescribed markers and exactly one other original label. The inserted label does not enter the original tests. The far and middle generations are [j-shape ≠ 0] and 1, and near has generation g=[shape ≠ 1]. At time t+a a marker of generation a and index v must lie at

    2^(a+1) − 1 − 1024 − v

relative to the target at t transported a steps. Use v=0,1,2^g for far, middle, near.

On dates f through j−1 no marker can even supply one child of the required pair. Indeed a visit, send or child contact at r requires twice the helper difference at r+1 to be in [−3,3] modulo 2049. Enumerate the seven residues, 1≤j−r≤7 and the even target suffix to t. No suffix of j−r+a turns from this site reaches the marker. The function geometry checks these cases directly.

Thus the ordinary label alone must visit or send on every one of these dates. Covering both children by itself forces a visit by invertibility of doubling. In a direct test, an unaligned helper has 2Δ=σ, where Δ is the difference before the turn and σ=1−2·targetBit. Either choice then leaves difference σ or 2σ, so it cannot pass on the next date. A centered departure has the same obstruction. There are at least three required dates. The label therefore aligns at f and matches until the last of them. At j−1 it may visit or send.

* A visit leaves difference ±1. At j allow either helper turn. The difference at t is in {−2,−1,2,3}. The helper cannot return to a direct test or center in the remaining at most three turns.
* A send keeps alignment. At j a visit contradicts the miss, so the label matches and must fail the rank comparison. Its difference at t is zero.

**All extra atoms vanish.** For an extra at e>0 with generation a≤8−e, let y be the target suffix of e bits after t. The putative marker site relative to the transported target at t is

    2^a y + (1024+v if y odd, else 2^(a+1)−1−1024−v).

Subtract 2^(e+a) times any of the five possible differences at t. The residue never lies in [0,2^(e+a)) for 0≤v≤⌊2^a/2⌋. This finite check is also in geometry. Only the ordinary label can be the extra. The fraction for e=0 with an extra vanishes. The proof uses row zero throughout.

## 2. Path and rank bound up to f

Use [the positive path records](ThreeGridCapLemma.md) on four original helpers through f−4 when f>0. The bound is uniform in target turns and owner. The first block uses the same-owner split 1/w. Mark inactive blanks with weight one, keep live runs and isolated contacts, and use just the outer child of Immediate as a necessary test. Each slot is free or uses a ranked comparison. Upper record weights are assigned before inclusion-exclusion. The union bound discards conditions on earlier inactive blanks, so the bounds on fresh entries do not condition on the absence of intervening contacts. No high-count truncation occurs with four labels. Round each outgoing count upward as in three_grid_path.py.

In the last full block before f apply a different output condition per label. This step attaches the marker costs. For a marker at h=t+a use these rules.

* A live output at f is impossible. In at most nine steps its displacement is too small to reach the prescribed site.
* A record ending with a contact and no live output has a last exit site u, one beyond the last set bit of the union of the free and ranked masks, measured from the block start. At that exit the doubled difference is in ±{2,3,4}. A mark within eight further turns is impossible by the same distance bound (for positive distance at most 3·2⁸−1 versus at least 1021). For n=h−u≥9 give the mark weight 2^−min(11,n). This bounds ceil(2^n/2049)/2^n for every such n.
* For a blank inactive record the preceding exit was no later than f−4, so use the same bound at n=h−f+4≥9. Also allow an untouched different owner by taking the maximum with ceil(w·2^h/2049)/((w−1)·2^h).

For the ordinary label keep outgoing alignment, also allowing a blank inactive label to enter at site f via the fresh predecessor bound divided by two. Such an entry comes from an unaligned parent and offers no direct or child service on that step. A recorded exit in the same block cannot be followed by this entry. For f=0 use the exact ordinary owner probability 1/w and the initial marker bounds ceil(w·2^h/2049)/(w·2^h).

For f>0 the preceding record envelope is exchangeable in the four labels. Divide each incoming count mass by choose(4,count) to get a bound per specific active subset. For each target word and test subset, remove records with a forbidden free success and multiply the others by the one-word probability of avoiding the selected ranked hits. For each helper form a linear polynomial with coefficients for inactive and live **inputs**. Multiply the four polynomials and pair with the incoming per-subset bounds. Signed summation over test subsets and target averaging give start. Equivalently this sums positive accepted rank masses over path records. One cannot round individual signed terms independently in the same direction before this interpretation.

## 3. Remaining ranks and lane coefficients

For each orientation the earlier probability bound holds pointwise, including the marker factors. Matching turns on the ordinary label from f through b cost 2^−(b−f) per fixed path, counting both departures and matches in the enumeration. The inserted label costs 1/(w·2^b) per retained prefix, with its required first g turns from t enforced when visible. If the forced turn is beyond b, use the entire cut prefix for an upper bound. Average over the target's remaining lag turns. For the ordinary visit at j−1 both choices at j are charged, even if one would be discarded. Before j include every obligatory send comparison. At j drop restrictions except the obligatory ranked miss on an aligned ordinary path.

After j only ordinary and inserted participate. The first divergence gives a visit and removes a sender. Later direct service from that label is impossible before b. At each restart slot enforce the required pass or miss, skipping later slots after a restart failure as in [schedule](../../src/Uniform2754ChainThreeSlots.lean). The function rank uses the full joint word law for all required and forbidden comparisons in that word. The two earlier helper alternatives do not introduce independent digit approximations.

For each marked far or middle helper the idle fee uses the marker probability already attached. A B or C fee uses that probability times the returned factor (1/1024 for generation zero, 6/1024 for one), and D has an additional divisor three. Indeed b+8<j+13≤b+12. Also multiply nonidle fees by 2^max(0,b−h). At h≥b the trace of a marker prefix is fixed. At h<b that prefix has at most 2^(b−h) extensions to distinct traces. In each trace the peak counts at most the retained marker prefixes. This argument relies on recomputing the mass after restriction.

For near, idle has factor 1/2 from the forced outward turn. With h=t+g, active fees have factor 1/2 when b>h, one when b=h and 2^(h−b) when b<h. In the last case bound each retained prefix at b by counting its extensions to the marker and converting the normalization from h to b. For b>h the required turn is already inside the prefix. Each ordinary or inserted cold path uses factor one in every lane, since the peak at b is at most the number of distinct prefixes and an idle path uses at most its whole cylinder. Hot paths allow only centered.

Fold these independent per-label bounds, multiply by A!B!C!D!, and apply the cell and grant factors. Since each complete trace has a fixed rank-test value, splitting active fees over the retained prefixes before applying the rank bound is legitimate. All paths and lane products here are upper estimates. In particular this does not use an inequality from physical occurrence back to grid charge.

## 4. Two tightenings used by the script

**Entry history.** In section 2, refine the incoming count by remembering three numbers l,u,z. These count live labels, untouched different owners and labels whose recorded exit was in the immediately preceding word. The rest are eligible returners. Initialize with the binomial owner split and z=0. Use the following update on each whole word before the marker gates.

* The z labels can only give a blank record. Their last exit lies at most seven steps before any site tested in this word. The no-return argument of [the record estimate](ThreeGridCapLemma.md) applies also to the possible predecessor of an entry. This restriction is on recorded exits, so it requires no inference from a blank.
* Choose i of u untouched labels and j of the eligible returners for nonblank records. An untouched label's nonblank mass may be multiplied by the maximum, over the word's possible entry sites with positive fresh bound, of the initial different-owner bound divided by that fresh bound. All nonblank inactive records have exactly one entry factor. Sites range from the previous step through the word's right boundary.
* Set a=i+j. Inside the usual inclusion-exclusion kernel use the live polynomial to power l and the inactive polynomial **minus its constant blank record** to power a. This is a sum of positive rank events once recombined. If r survive, the new state is (r,u−i,l+a−r). Apply the two subset multiplicities. The transition masses and outgoing totals are rounded up on a 2⁻²¹⁰ mesh.
* At the last gate before f average over disjoint sets of l live and a newly active inputs. Their number is choose(4,l) choose(4−l,a). For each marker take its blank coefficient separately, leaving the other two coefficients for active and live input. The ordinary blank coefficient is zero because it must reach alignment. Entry exactly at f counts as active for this gate. Extract the bivariate coefficient and apply the incoming per-assignment bound before the target-word average.

**Unused turns after departure.** In section 3 group the ordinary and inserted paths by first departure before charging their cold active lanes. If h turns remain free through the cut after that departure, all 2^h completions share one trace and give distinct sites at b. Indeed the difference after leaving alignment is ±1. The next helper site and its alternate cannot be the target sibling. The unrolled differences retain sign, remain small, and cannot give immediate child coverage. Thus this part of the trace is fixed, even on skipped dates. The positions are distinct by the suffix interval of length at most 16. Every key of the density at b fixes the site, so each active rate pays at most one prefix per group. Equivalently multiply each enumerated active contribution by 2^−h. Idle contributions still count all completions. The inserted label's forced first turn, if present, is already fixed at its departure or earlier.

**Regression check.** Against the unrefined computation, no positive coefficient increased. At k=0, K=1, A=2, B=C=D=0 the ratios of old to new upper values for j=24,25,26,27 are 15.991, 9.386, 6.743 and 5.086. All 72 cells still dominate the earlier single-census witness coefficients. This comparison tests consistency and is separate from the proof above.
