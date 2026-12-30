# Interior joint payment by positive histories

This replaces [Joint closure](InteriorJointClosure2752.md) §3.4 Step E
at 48ef9938b. Use the 6,032-state target below. The comparison is
conditional on the same site, word-law, selection and first-payment
certificates as the joint note. It changes no numerical entry. In
particular it does not claim a kernel check of the 75 pair ceilings.

## 1. The sum to bound

Use [BandCover](BandCover2752.md) for the geometry, [Interior](Uniform2754WorkerThreeInterior.md)
§§4–6 for the order and prices, and [Sites](Uniform2754WorkerThreeEarlySites.md)
§4 for the last-record calculation. Write B=2048, N=B+1. Fix
a trace, the full target owner and turns, a choice of initial center
labels C, the eleven actual masks, the ordered guard offsets, and
one near age and branch. Fix dates of extra arrivals with positions
in their respective ordered lists. Fix a run history **without
choosing any further helper labels** as follows.

Give each initial center its own token identified by its label.
Give each extra arrival a token identified by its date and list
position. A compulsory arrival has one token identified by the
near marker. For each token specify either a divergence turn before
44 or survival to 44. Its first center date is 0 or the turn after
arrival. Prescribe agreement from there up to divergence and disagreement
at divergence, or agreement through turn 43 on survival. This fixes
all block counts and exit tests. Discard inconsistent counts, masks
missing j, and histories outside the indicated caps. In particular
all runs meeting one block, including new runs there, use distinct
labels by the short exit exclusion. Keep this requirement.

A nonempty case has the following factors outside the matching sum.

* After multiplication by u^q the initial factor for this C is
  (u−1)^(q−|C|). The remaining starts outside C are independent
  uniform on the other u−1 positions.
* For each prescribed run bit use 1/2, and for each extra arrival
  use another 1/2 for the turn into the center. Keep the reciprocal
  factorial of each dated extra list. Keep the guard factor from
  Step C, including its one reciprocal factorial.
* At a near endpoint of age z, the first true oriented bit at
  zero-based i ≤ z frees j+1+i. If all z+1 are false, split on
  the chosen witness's next bit at j+1+z. In the arriving branch
  start the compulsory token. In the other branch record a separate
  exit at j+2+z. Both branches pay 1/2 for this bit. There is
  **one** contact here, a first marker. Never put it in Y as well.
  Other labels arriving there remain extras. With no endpoint
  neither action occurs.
* The vector probability is the product of the eleven exact mask
  probabilities at these token profiles. Indeed in each block the
  injection from its tokens into labels just renames independent
  uniform words. The target word is shared within the block.
  Across blocks the coordinates are independent even when a label
  recurs. Thus the factor is independent of the particular injection.
  Keep exact probabilities also in the tail until summing masks.

The remaining claim, with A the earlier roots, D the later roots
after omission of the free slot, I=A∪{j}∪D and Y the indexed
extras and guard positions, is

    sum of remaining contact masses with their monomial coefficients
      ≤ orders.amount
      ≤ (∏ t∈A H' t) fee (∏ t∈D H' t) (∏ y∈Y Q y / B).       (1)

Here the last product means ∏ y∈Y (Q y / B). The first sum is
over all monomials of this near class together. Never repeat fee
for each large set. Use position tags as in FirstLists.coeff_eq
and Encoding.injective for ordered small lists, separate large
indices by large set, and group ordinary terms with the same site
set by adding coefficients. Preserve all list positions even
when two sites coincide. A realized description with its draw
determines the tokens uniquely by following each actual run to
its first divergence. Conversely for fixed external data, monomial
indices and a label vector recover the description: C, counts,
exits, masks and branch are fixed, the ordered lists are read in
position order, and the witness function is the assigned label
on active requests and none elsewhere. Canonical choices on the
draw can only remove terms. Thus summing over histories loses no
multiplicity in the upper bound. In particular erase negative
tests only **after** indexing the true histories. A relaxed draw
may now be counted more than once, in the upper direction.

## 2. A product before summation

For fixed monomials and a full assignment keep only assignments
having a genuine completion for the specified data. This is a
support test, never a conditioning of the probability. Replace
each such event by its positive prescriptions on independent
helper tapes. For each label list contacts in date order. A record
is an unused noncenter start, a released position (date, point,
source), or a token surviving to the end. Initially install all
initial tokens, recording the exit position after divergence or
survival. At an ordinary root contact install its point at its
date. At an arrival install the whole token, at a separate exit
install the exit point. A terminal guard label is finished. A
45-contact uses the helper bit at 44 exactly once by Step B and
BandCover's terminal separation. Equivalently extend its fair tape
by that bit and omit the corresponding isolated 1/2 from the
column prefactor. No tested column needs that helper.

Between successive prescriptions from a known point x at v to
point y at s>v the exact probability is

    T = #{0 ≤ r < 2^(s−v) : 2^(s−v)x+r ≡ y mod N} / 2^(s−v).

The untouched turn word gives every r once. For a fresh start
average the same formula at v=0 over the u−1 allowed x, including
the length-zero case. Multiply these factors and the prescribed
bits of §1. This follows by counting the disjoint intervals of
bits on each label, with the previous endpoint fixed, then taking
the product across labels. No factor describes a draw conditioned
on having no intervening hit. A continuing run cannot supply a
contact, and an exit point at the destination date is excluded
by the geometry. A guard cannot supply a later 45-contact.

Use the following corrected statement for Rates.basic, where
value is rational division of the returned pair.

    u * 2^s ≤ 1024 → value (basic u q s) = 0
    1024 < u * 2^s → q ≤ value (basic u q s) ∧
      ∀ y, B * fresh u targetStart s y ≤ value (basic u q s) / q

Here u=16·2^k, 4≤q≤28. The first case excludes every requested
ordinary position by the initial frame in BandCover (first support
7−k). The second follows by counting one consecutive interval
[0,u·2^s), subtracting the target owner's interval of length 2^s.
At most ceil(u·2^s/N)−floor(2^s/N) hits remain. This is exactly
the numerator used before taking the maximum with q. Use L equal
to this full basic price throughout, with arrival bits outside.
For a 45-contact the formula already includes turn 44.

For a released record at lag d≥11, T≤1/B. Indeed with m=2^d/B
an integer, 2^d/N < m so its ceiling is at most m. For 1≤d≤10
a reachable position has T=2^(−d). Split BT into min(BT,1)
and its positive remainder. Charge the remainder as follows.

* From a root record x use δ(x,y) of BandEdges. Reachability
  and strictly later date hold. For an ordinary destination the
  source root t must satisfy t+10≤s by the common nine-turn
  frame of BandCover. For a guard, s−t≤8 would give displacement
  less than 512 by Sites §4 (D, O and X bounds). First roots
  have j≤27. Thus Eligible holds and the excess is exactly
  2^(11−d)−1. If the destination has root v, s≤v+9 implies
  t<v. There is no ten-turn lower bound on d itself.
* From a run exit to an ordinary contact only d=10 contributes,
  one unit per exit at divergence turn s−11. This is a turn
  0 through 34. The source block supplies at most e, plus two
  only at width 16 in block zero, hence only for 11≤s≤14.
  To the guard only d=9,10 contribute, from turns 34,33 in one
  block, with individual prices 3,1 and total at most 3e.
* The separate exit has d=10 at s−j=z+12, covered by
  Frame.exitUnit (z≤1 on triples, z≤5 otherwise). At the guard
  its lag is at least 10, since 44−27−5−2=10. Add this unit
  to the exit budget, leaving Frame.quote for first edges.
  Frame.allowance_quote pays exactly their sum.

## 3. Feasible prefix induction

Order all contacts by date with rank ties at first markers and
fixed list ties at extras. Within each four-date block [a,a+3]
stably move to its end the ordinary requests with root t>j
and **both** t and position date in that block. Nothing else
moves. A moved contact crosses only distinct labels. At ties use
BandCover's same-date separation including deletion of the free
slot. At a later crossed date the source slot is within three
turns. In the nine-turn frame its successors lie in [−256,767],
disjoint modulo N from [1024,1536] containing the crossed request.
This includes first markers. Thus the order on each actual label
is preserved. Store a token's entire prescribed run when its
arrival is processed, regardless of the dates processed on other
labels. The prefix now determines all last records.

At a prefix admitting completion, the following sets of labels
are known and common to every completion.

* At the l-th extra of a block take the entering c labels plus
  the l earlier extras. The short exit exclusion forbids reuse
  within that block. Earlier arrivals are distinct from entering
  labels and each other. Take d=c+l.
* Before j only D and O occur at t,t+1≤a+4. Use the c entering
  labels of the root block. Ordinary.excludes applies.
* At the first marker of rank l use entering labels through
  a+10, then the entering tokens surviving through a+4.
  The latter are known from their divergence dates and number
  at least c∸eₐ with eₐ the actual block cap including any
  width correction. Add the l earlier first labels, distinct by
  injectiveMarks. They avoid the same set since their dates
  are no later, using survivor_excludes through a+12. Thus d
  is c+l or (c∸eₐ)+l. This is first_exclusion with the exiting
  entering tokens, not all new arrivals, as its exit set.
* After j take all h labels centered at a+4. Every arrival in
  this block including a compulsory marker has already been
  assigned when needed. For s≥a+4 use Ordinary.excludes through
  a+12. For s<a+4 an ending token already at center at s
  excludes itself. Any other ending token arrives via a contact
  at s or later in the block, excluded by the tie or crossing
  argument. This supplies ending_exclusion. Use d=h.
* No guard deduction is required.

In particular d≥q makes that contact impossible. The sets use
only earlier labels and fixed token data. Their construction
does not select a future witness.

## 4. Expansion and the exact Assignment interface

For a supported occurrence let d be the §3 deduction. Write E
for the ordinary exit allowance plus exitUnit. Set b=L−d+E
where d<q. For an unsupported occurrence or d≥q set b=0 and
suppress all edges **into** it. Such occurrences cannot occur
in a realized term. In particular if any mandatory extra is
impossible the entire fixed-history inequality is trivial. This
suppression can be implemented by updating just Model.δ to zero
on those destinations. Denote this model by M. Its Mon, ok, U,
compat, heads and nonheads are unchanged. Use rank tags so d
is a function of the occurrence. Set unused requests to zero
weight or give them their ordinary role price and deduction.
The separate immediate exit does not need an edge.

For each genuine full assignment expand the product of transitions
by distributivity. At a transition from a root record there are
two summands, capped part and excess. Other transitions have just
one summand. Discard products containing zero. For each chosen
excess, store the previous record's site as predecessor of this
head, in its owner's matching map. A previous record can supply
only its next contact. The head has at most one predecessor, the
root order was proved in §2 and all endpoints are present. This
gives M.ok with empty choices outside I. Given the monomials,
labels and maps, the expansion subset is recovered as exactly the
matched heads. Thus no factor counting possible subsets remains.

For each ok configuration enumerate U by §3's order. Define a
prefix to be live when it extends to a genuine assignment and a
nonzero expansion term with these maps. This is an existential
predicate on a finite set. For every next label giving a nonlive
extension put w=0. Otherwise replay the prefix to its last records.

* At a head put w=1. Only the predecessor's already assigned label
  can extend. Its whole excess factor occurs in Model.excess.
* At a nonhead put w=T on a fresh start, min(T,1/B) after a
  root, and T after an exit. A run or marker bit already
  extracted in §1 is never charged here.

Use the same zero rule for a configuration with no live assignment.
Take the charge at each index exactly M.basic I b c y. Thus
Assignment.charge holds by definition. Use arbitrary enumerations
and zero weights outside ok. For nonzero chain prefixes and a
head use StepBound's singleton alternative, also valid when every
extension is zero since q>0. At a supported nonhead with d<q use
Labels.Scaled with denominator B, L as above, allowance E and
the §3 excluded set. On live extensions base is BT for a fresh
label and min(BT,1) otherwise. Extra is the exit excess for an
exit record, zero otherwise. Both vanish off live extensions.
Base is at most L/q, vanishes on all excluded labels, and the
sum of extras is at most E by §2: each contributing record names
a distinct token exit or the unique separate exit. This bound
holds simultaneously for all next labels since those records
are fixed at the prefix. The resulting charge is b/B. Impossible
sites have zero extensions. All charges and weights are nonnegative.
This proves Order.Valid without requiring a feasible assignment
for each combinatorially ok configuration.

For each nonzero expanded term the product of its coefficient
and transition factors is Model.excess times the chain on its
label vector. Injectivity above and nonnegativity give the first
inequality of (1) after summing. This argument uses the support
predicate solely for pruning whole summands. It never divides by
the probability of feasible continuations.

## 5. Suppressed edges and the first fee

Use Assignment.compare followed by Model.staged, the two steps
inside Bill.ranked_bound. This avoids requiring Bill.fits on
impossible requests. Here are the precise budget changes.

Let P be the original undeducted physical site upper bound in
numerator units. Use Q=(P−d)₊ on ordinary requests and extras,
P on guard and first markers. At the first root use donor one
and take H=H' equal to the full undeducted polynomial sum,
so every subset selection inequality holds by nonnegativity.
This dummy donor is absent from both ordinary transport sums.
For other roots use the original selection and discount proofs
with the same P,Q. The Hyp.sel sums do not read δ. On unused
roots one can use donor one and the full polynomial as well.
Root 36 and later never donate positive edges, so donor one
also suffices there with the complete-tree bound. For pre-j
roots include only D,O in the layout. Unsupported singleton
prices are zero. The discounted inequality on an unsupported
singleton still holds at Q=0.

Set direct y to Frame.quote at offsets 10 through 19 and zero
elsewhere, also zero on suppressed destinations. This cutoff
matters because Columns.rho uses natural subtraction and need
not vanish below 10. Write Δ for M.Δ. The two premises are

    b y + Σ_{t∈A} Δ t y + direct y + Σ_{t∈D} Δ t y ≤ Q y,
    b y + Σ_{t∈A} Δ t y ≤ (r−rank y)₊      on first markers.

For a suppressed destination both left sides vanish. Else use
the ordinary transport comparison on A∪D, which omits j.
In Fanout.physical_bill use its fast_transport subproof and
site_bill with the **full** directFee retained on the numerical
side. The physical first donor sum is not used. Specifically
Δ is bounded by the ordinary rate sum by rate_bound. At a
nonzero incoming lag t is earlier than the destination root,
or precedes the end of the selection list for Y. A clear bit
within three blocks rules out membership in A∪D, since each
member was unresolved and different from j. The selection vector
bound therefore applies at that row, exactly as in Interior §5.
The directFee is quote plus exitUnit inside the window and
both charges are zero outside. This proves the first premise
after subtracting d (or keeping the larger P at first markers).
For the second use the early or late site maximum before subtracting
the center deduction and rank. The positive part gives exactly
BandOrder.firstPrice followed by the rank deduction.

For Model.of_ranked use the same numbering and falling product.
Transfer Frame.Payment from the original layout: at a head set
K containing a suppressed or out-of-window destination the
whole left sum is zero. Indeed every contributing head requires
a first edge, and Eligible from a first site of date at most
j+9 requires destination date at most j+19 and at least j+10
(the guard has offset at least 17). Otherwise all factors on
K are unchanged. This proves the required payment with the
cutoff direct, including K empty. Use the payment sublemma of
Encoded.grid_sweep or triple_payment before applying staged.
Thus (1) respects the full first-root sum, including cases where
a matched head later donates.

## 6. Returning to the trace

All prices in (1) are uniform in the target bits at fixed branch,
age, masks and counts. Average the target turns only now. With
no endpoint the multiplier is one. With endpoint z the free
alternatives have probabilities 2^(−i−1), i=0,…,z. The two
all-false alternatives have weights 2^(−z−2) each including
the extracted helper bit. Their sum with the free alternatives
is one. Group by mode, summing over ages **before** forgetting
the alternative. This is exactly unchanged, released and compulsory
in FirstTerms.exact_mix divided by 128. An operation local to
the first block gives no carried change, even though it changes
that block's cost. Never infer the alternative from the trace.
For triple terms use the same split on their own near classes.

Sum the initial choices to get choose(q,c₀)(u−1)^(q−c₀).
For fixed block counts, token histories are equivalently local
exit or survival choices for the entering tokens and each new
token. Number entering tokens by any deterministic order inherited
from the preceding block. Carry survivors in that order followed
by surviving new tokens in date and list order. This is reversible
given C and the local choices. Induct from the last block: the
bound for remaining choices depends only on counts, flag, mode
and mark data since the word law is invariant under token
renaming. Thus every compatible local choice has the same
suffix bound. No binomial for renaming survivors enters. Remove
remaining feasibility restrictions by nonnegativity.

At m extra arrivals in a block use the sorted list with fixed
ties and the original ∏ 1/m_s!. After the label bound the
deduction is by chronological rank. For a permutation of the
m dates sort them back, carrying the token choices along.
There are m!/∏ m_s! date strings. Equivalently sum all strings
with 1/m!, using the sorting permutation for the deductions.
The word/run law is symmetric under simultaneous permutation.
For m>0 without a forced token use Arrival.law_bound. With
a forced token use Arrival.compulsory, whose divisor counts
only extras. With no extras the empty product is one. These
give the core rows, with flags split on the actual mask and
only slot prices using the cleared free bit.

For tail rows first bound the slot product by the common cap
and each extra numerator by (max P−index b c)₊. Sum the exact
mask probabilities over the two disjoint side classes **together**
to get at most one. This proves the shared total constraint as
well as each component bound. Keep the resulting true split
as the physical pair. Do not assign the full tail allowance
independently to both sides. An entering token contributes
(15x+z)/16, an arrival on local day i contributes
((16−2·2^i)x+2·2^i z)/16, where x counts exits and z survivors.
Multiply once for the compulsory day, and use the m-th power
of the sum over supported days for the extras. This is the
coefficient in Core.tailCell with the extracted (2B)^m m!
divisor. Compression multiplies each summand by the successor
scale divided by the entering scale only in the row check.

Finally sum the guard offsets against Step C and use the
unchanged terminal factor. The product of these block sums
bounds the entire fixed fiber. Program.trace_pay supplies the
mark. This proves the physical comparison from the indicated
local certificates without increasing any price.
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

## 7. Finite implementation of sorting and token carry

Here are more precise statements for the two reindexings of §6.
Write X = Fin m → D for a string of dates, σ for a permutation of
Fin m, and sort x for x composed with a chosen sorting permutation
p(x). Only sort(x ∘ σ) = sort x is needed. The image of sort
is the set of canonical strings. For each canonical string a put

    M(a) = ∏ d, (card {i | a i = d})!
    F(a) = {x | sort x = a}.

For a nonnegative weight W on the canonical strings, the direction
needed in Arrival.law_bound is

    ∑ a ∈ image sort, W(a)/M(a) ≤ ∑ x, W(sort x)/m!.

Indeed send σ to x = a ∘ σ and τ = σ ∘ p(x). Since sort a = a,
we have x ∈ F(a) and a ∘ τ = a. Restrict τ and its inverse to
each date fibre. Together these permutations and x recover σ by
composition with the inverse of p(x). Thus m! ≤ |F(a)| M(a).
Multiply through by W(a) and sum by fibres. This inequality alone
suffices, even without the reverse injection in BandWordCount.
Take W after summing the run choices carried by each fixed list.
The product of dated prices after deductions is evaluated in
sorted order. Unsorted run weights agree after permuting their
coordinates, so every right-hand term has the required rank rule.
A common factor such as (2B)^(−m) may be applied on both sides.

For the carry step keep a finite set S of full histories, a first
choice x(h) and a remaining history r(h) with (x,r) injective on S.
For each x let T(x) contain the image of its fibre under r. Assume

    0 ≤ w(x), 0 ≤ v(x,r), cost(h) ≤ w(x(h)) v(x(h),r(h)),
    ∑ r ∈ T(x), v(x,r) ≤ V.

Regroup by x. Within each fibre replace histories by their distinct
images, enlarge to T(x), apply the suffix bound V, and sum to get
(∑ x, w(x)) V. This uses injectivity only within a fixed x, so
the order inherited from each preceding choice need not be shared
across choices. A different enumeration is an equivalence of
the remaining choices, preserving the sum by change of variables.
The empty suffix uses the single empty history of weight one.
Iterate for eleven blocks, or send the complete tuple of choices
to the product comparison of HistoryFiber. The latter only needs
an injection into the full tuple space, since infeasible tuples
have zero preimage weight.

## 8. Separating turn 44 from the guard columns

Fix a positive history after its label assignment, before averaging
the enlarged event. Let U be the set of helper labels whose turn
44 belongs to a positive turn prescription (a 45-contact). This set
is fixed for that summand. Step B and the terminal separation of §2
give two independence-of-input statements. For l in U no guard
column test reads the helper's first column bit. For l outside U
the tape prescriptions read only its first 44 turn bits. The
target column stays intact. In particular this argument does not
split an average using a set U chosen afresh from the averaged bits.

Adjoin one unused independent fair bit per helper. For each helper
use the following bijection on its non-vector coordinates and the
adjoined bit. Keep the owner, first 44 turns, second column bit,
rank and remaining bits. If l belongs to U, append the original
first column bit to the tape, placing the adjoined bit in the
column. Otherwise append the adjoined bit and leave the column
alone. Reading off the first 44 tape bits and reversing that same
choice gives the inverse. This produces an unrestricted uniform
45-bit tape independent of a full uniform column for each helper.
Neither test reads a replacement bit. Unused coordinates have
average one, so no factor of two is gained or lost. This proves
the following useful comparison for any fixed U. Write E for the
bijection collecting the 45-bit tapes in b, everything else in r.
If g(o) ≤ A(b) C(r) whenever E(o,d)=(b,r), then

    avg g ≤ (avg A) (avg C).

Indeed average over the unused vector d, transport across E, and
factor the rectangular mean. In HistoryProduct.original_cover,
readsLast computes U just from the interval labels, starts and
lengths. The visible projection sets the first column bit to false
on U and preserves every other guard input. With the column function
composed with this projection, the original cover holds
for every d. The generalization in §10 uses this inside the average. Apply
HistoryTape.Intervals.factors to A. For a
label in U include turn 44 exactly once in that product. Keep
the remaining terminal tests in C. The same argument works if
g(o) is already a bound with the vector coordinates removed.

## 9. Exact reserve for the first-date handoff

The rate check in scaled_first needs the cap before dividing by
257/256. Here is a small sufficient integer test for the optional
outer ceilings in [Handoff](InteriorHandoff2752.md). For one fixed
coordinate H and one fixed candidate h let tₛ be the integer shares
and Nₛ/dₛ the rational contributions. Assume positive denominators,
65535 Nₛ ≤ tₛ dₛ H for every shard, and ∑ tₛ ≤ 65790. The local
test for an additive reserve R in the same units is

    65792 R ≤ H.

The share checks imply ∑ Nₛ/dₛ ≤ 65790 H/65535 = 258 H/257.
Now 257/256 − 258/257 = 1/65792, so the reserve fits. The test
also works at H = 0, where it forces R = 0. For the full reserve
of 105 units, H ≥ 6,908,160 suffices. At H = 6,908,159 the share
inequalities alone do not imply room for all 105 units: use shares
65535 and 255 with denominators 65535 and numerators tₛH. This
shows sharpness for the abstract inequalities, without claiming
this pair occurs in the physical data.

Apply the comparison for every h before taking a maximum or using
the bound of a particular h. Each mode numerator is a nonnegative
linear combination of these coordinates, with coefficients given
by §6. Consequently the same multiplier bounds the combined rate.
For example for mode i+1, add the bounds for ages z ≥ i with
weight 2^(6−i)/128. No further reserve enters the outgoing mixture
or the length-eleven path product.

## 10. Fresh intervals with variable owners

A fresh interval has an extra input. Its starting owner is still
random. In §8 a single fixed A can test arrival at y from a fixed
x, but applying that formula with a different x for every draw
would require another argument. Even with no tape bits this matters.
With two equally likely owners and destination 0, the average of
the length-zero endpoint test is 1/2. Inserting the fixed start 1
would give the false upper bound 0.

Keep the fixed intervals D and fixed U of §8. Let r be the entire
guard data including all owners, and v its visible projection.
Allow the interval functions wᵢ(v,word) to depend on v. Suppose
the cover on original inputs is

    rest(o) ≤ C(v) ∏ᵢ wᵢ(v, original word of interval i).

The same projection and read equalities as in §8 transport this
to all adjoined bits. Transport the average by E and exchange the
two finite sums so that r is outermost. Apply interval independence
at each fixed r to obtain

    avg rest ≤ avgᵣ [ C(v) ∏ᵢ avg_word wᵢ(v,word) ].

No exchange of a maximum with a sum is used. In particular only
the word probabilities for fresh intervals need depend on helper
owners. Owners never affect D or the choice of U.

For each r bound the integrand by K(r') ∏ₗ hₗ(ownerₗ), where r'
keeps all helper columns, residual bits and the whole target.
The helper split is a direct product, so the upper bound averages
to (avg K) ∏ₗ avg hₗ. The common target owner in the histories
is fixed by the external data, with its equality test in K.
For an initial center use hₗ(x) = [x = target]. Otherwise take
hₗ(x) = [x ≠ target] Fₗ(x), with Fₗ equal to one if unused or
the fresh word probability for the first contact. Multiplication
by u per label replaces these two means by 1 and

    (u−1) avg_{x ≠ target} Fₗ(x)

respectively. For an endpoint, the last mean is the product-space
mean in owner_cost by summing the word first. This yields exactly
one factor u−1 per noncenter even for labels with many later
contacts. The pointwise factorization still requires the record
argument of §2. Two different fresh intervals on a single label
cannot in general be averaged over independent owners.

HistoryProduct.original_cover and owner_product give the two
comparisons. The combined positive_product now takes w as a function
of the visible data. It requires the original word cover and the
pointwise owner bound on afterWords, in addition to the vector
cover. The fixed-function form tape_bound remains available when
the interval tests are independent of r. HistoryFresh.center_mass, off_mass and fresh_mass
perform the one-label normalizations for u > 1. The product in
center_set_mass extracts (u−1)^(q−|C|) before center_sum counts
the choices of C.

## 11. Multiplicity in the tail enumeration

The membership statement cell_mem alone does not suffice when
different triples (c,m,h) compress to the same row. Two copies
of a row charged one each have list sum two and set sum one.
The following identity keeps every position in Core.tail.

For any rational test L of a row write bill(xs) for the sum
of L over the list xs. Let v₀ be the optional forced polynomial,
E the entering step with coefficients (15,1), and A the extra
step with coefficients (xx,zz) read from the support bits as in
Core.tail. Put C = min(before+1,29) and M = extraLimit. Then

    bill(tail K T)
      = ∑ c<C ∑ m<M bill(tailCell K T forced c m (A^m (E^c v₀))).

For either fold write R(i,v) for its emitted row list and P for
its update of v. Starting at ([],v), after n steps the second
component is P^n v and the first component has bill equal to
the sum over i<n of bill(R(i,P^i v)). At n=0 this is immediate.
The last element of range(n+1) is n, so append additivity of
bill and one application of P prove the successor step. Apply
this first to entering counts, then to extras at that starting
polynomial. Neither update depends on the emitted rows.

Within a cell enumerate h from zero to min(length v,after+1)
exclusive. At each position use the exact test in tailCell and
charge zero if the output is none. This sum is the list bill,
since filterMap either preserves one occurrence or skips it and
zipIdx assigns a distinct index to every coefficient. Removing
the head shifts the local index down by one and the starting
index up by one, preserving the emitted index. The
divisibility check and tail_ratio of §6 apply separately to each
surviving position. No injectivity of the compressed row key
or sign condition on L is needed for the identity. In HistoryTail,
tail_bill expands the two folds and cell_bill expands each cell.

## Lean interface and remaining inputs

Start at [HistoryCertificate](../../src/Uniform2752InteriorHistoryCertificate.lean).
Its joint_of_certificates takes Family.Pays and event inclusion,
a Certificate per selected case, PairBound for the same kernel and
the sum of the ceilings. The case requires physical checks, recurrence,
evaluation and a decomposition into slices for every supported trace.
HistoryCertificate.full_of_slices sums directly by the tuple of
block choices. To price a slice, supply the support injection, a positive product
estimate for each assignment and the matching comparison. Concrete
witnesses for these inputs and the numerical pair comparisons remain
external. The field `slicePayment` bounds the sum over active slices.

| Part | Lean statements |
| --- | --- |
| Description and mark | [HistoryTrace](../../src/Uniform2752InteriorHistoryTrace.lean) gives the 6,032 states, change intervals, trace vertices, terminal support and address correction. |
| Helper coordinates | [HistoryTape](../../src/Uniform2752InteriorHistoryTape.lean) separates the vector digits, transports the ticket average and prices disjoint turn intervals. |
| Positive event | [HistoryProduct](../../src/Uniform2752InteriorHistoryProduct.lean) proves the augmented tape comparison and combines the vector and turn products. It also converts near probabilities to the three first-term numerators. |
| Endpoint rates | [HistoryFresh](../../src/Uniform2752InteriorHistoryFresh.lean) identifies fresh owner pairs with the residue count and bounds fresh and released averages. |
| Contact order | [HistoryOrder](../../src/Uniform2752InteriorHistoryOrder.lean) gives the numeric rank, crossing argument and prefix exclusions. |
| Prefix expansion | [HistoryReplay](../../src/Uniform2752InteriorHistoryReplay.lean) recovers latest occurrences, constructs the assignment and compares the expanded sum to its amount. |
| Nonhead step | [HistoryLocal](../../src/Uniform2752InteriorHistoryLocal.lean) uses the common prefix records and combines ordinary and separate exit allowances. |
| Site budget | [HistoryTransport](../../src/Uniform2752InteriorHistoryTransport.lean) restricts the quote to live destinations in the payment window and splits the numerical fee between quote and exit. |
| Matching | [HistoryMatch](../../src/Uniform2752InteriorHistoryMatch.lean) handles forced heads and obtains (1) from the live site budget, ranked fee and discount bounds. |
| Extra lists | [HistoryChronology](../../src/Uniform2752InteriorHistoryChronology.lean) accounts for ties and applies the ordinary and compulsory laws in chronological order. |
| Tail | [HistoryTail](../../src/Uniform2752InteriorHistoryTail.lean) gives the shared mask budget, center sum, survivor recurrence and tailCell coefficient. |
| Physical program | [HistoryProgram](../../src/Uniform2752InteriorHistoryProgram.lean) pools count rows with scale ratios, checks the endpoints and charges the handoff once. |
| Trace payment | [HistoryBridge](../../src/Uniform2752InteriorHistoryBridge.lean) regroups by draw-dependent histories, carries survivors, bounds the rate shares with the optional reserve and derives the scaled schedule comparison. |

The falling cap in HistoryMatch applies only at live sites. At a
dead site the base and pruned incoming prices vanish. For example
an unpruned incoming term of one would already exceed a zero cap.
