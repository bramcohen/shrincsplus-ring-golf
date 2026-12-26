# Paying for kept wins after trimming

Paper proof for T4, with source links at `b28dac0b`.
The [machine transfer](Uniform2754WorkerThreeMachine.md) gives
an observed winning probability. This note identifies a sufficient
payment for that probability on the existing P-indexed record
route. Use Q for the counted win and n = Q−2 for the tape.

**Result.** Keep the declaration `Dispatch.Retained` unchanged.
A choice of its fee makes `compare` immediate. Use
`Family.actual` to pass the cost of the record into the comparison.
The only positive contribution to this cost is the event

    the moved table wins and is kept,
    the source is untagged and alive,
    and no active row on the source has guesses ≥ 1.               (1)

All three lines refer to the **same** sample. The theorem below
charges the whole probability of (1). Its physical upper bound,
the validity of the retained rows and the comparison between
observed and kept wins still need evidence. The proof makes no
claim that (1) is rare on arbitrary data.

## 1. Why the distinction matters

[`Retained.compare`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterPhysicalRetained.lean#L34-L50)
asks for both `OutsideOK` and `¬Certified` whenever a kept winning
table W is coupled to a source T and tape d with tag off and
fee below one. This includes **every** such preimage of W.
The field `keep` sees W at the fixed record parameters. It has
no free T or d argument. Defining it by a universal condition
requires paying for all the wins that condition deletes.

For a fixed source use v = `x.applyAt T`, c = `v.observed Q g r H`
and ss = `v.cells g r H`. Write

    L(T,d) = loss c ss d Network.baseTable T,
    P(T,d) = premium c ss Q T d (x.tag g r H).

Both are flags. By [`loss`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterServicePrice.lean#L34-L35),
[`Adaptive.Contains`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterPositionAdaptive.lean#L34-L41),
[`freeze`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterServiceFamily.lean#L40-L51)
and [`row`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterServiceHits.lean#L61),

    L = 1  iff  ∃ p, T ∈ bits c ss p
                        and 1 ≤ (row c ss T d p).guesses d T.

Indeed put r₀ = `fun _ => T` in `Adaptive.Contains`. Its two tests
use r₀(p) = T and `Adaptive.frozen (family c ss d) B p r₀`,
where B is the blank. The update at p leaves every entry at q ≠ p
unchanged and `omitRow` overwrites p. Thus `freeze` rewrites the
configuration to `family c ss d p r₀`, which is `row c ss T d p`
by definition.
By [`premium`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterServiceSignal.lean#L38-L46),
P = 1 iff the tag holds or `alive c ss T d n ≠ 1`.

[`clean`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterServiceFinish.lean#L91-L112)
takes coupling, `Passed`, `OutsideOK` and a small combined cost to
`Certified`. The certificate is defined by [delivery, return and
faithfulness](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterServiceFinish.lean#L36-L83).
There is no contrapositive giving `¬Certified` from a large cost.
In particular the inference from a row guess to `¬Certified`
would require another theorem. The construction below does not
use that inference, nor infer that only an empty keep set is
possible. An empty keep set has zero kept reward, leaving the
corresponding observations entirely to the other allowances.

## 2. A single moved table per source

Fix the arguments x,g,r,H of a record. For any table T define
v,c,ss as above and p(T) = `assignment c ss T n`. For the tape d set

    W(T,d) = (Exchange.move p (T,d)).1.

This formula uses only the source and tape. The schedule has
[the timing and distinctness fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverExchange.lean#L13-L24).
On any chunk S = `chunk x.status R k` containing T, the following
facts hold.

1. By [`Dispatch.uniform` and `exact_mask`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterMeterDispatch.lean#L39-L58),
   all `applyAt` in S equal `x.select R k`, and S equals
   `accepted R c ss k`. Thus on S one can compute every move with
   this fixed c,ss. Only the schedule **at T** is used by `move`.
2. [`opened`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterServiceOpen.lean#L65-L74)
   and [`maintained`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverReindex.lean#L14-L24)
   put W(T,d) back in S. The [`spared` and `installed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverExchange.lean#L56-L89)
   equalities give [`Coupled c ss T d W(T,d)`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterServiceCopied.lean#L35-L38),
   exactly as in [`Exchange.compare`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverReindex.lean#L46-L56).
3. If any U is coupled to the same T,d, then U = W(T,d).
   At a key written at index i both tables have d(i) by `copied`.
   At every other key both agree with T by `fixed`. Apply
   function extensionality. Thus a quantifier over possible
   destinations at fixed T,d can be evaluated directly.
4. [`reindex`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverReindex.lean#L25-L45)
   applied to a function of the first component gives, for any
   rational reward f,

       Σ_{T∈S} E_d f(W(T,d)) = Σ_{T∈S} f(T).                     (2)

   Divide by the positive cardinality of the tape type. This is
   an equality of sums even for an empty chunk. It says nothing
   about independent samples T and W, or a fresh d conditional
   on W.

## 3. Construct the record, then compute its cost

Give sk, oracle, keep and `valid` as in
[`Retained`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterPhysicalRetained.lean#L34-L50).
The validity proof is still required on every kept winner.
Define f(U) = `flag (x.wins sk oracle U ∧ keep U)` directly from
these data, before constructing the record. It will be precisely
`keptReward`. In terms of the preceding, independently defined
functions let

    fee(T,d) = if L(T,d) + P(T,d) ≥ 1 then 1 else f(W(T,d)).        (3)

This is a nonnegative rational depending only on the allowed
parameters T,d at the fixed record. The `loss` and `premium`
tests use the dispatch and its tag. They do not refer to this
fee. It is an accounting function, with no role in the decision
to issue, retry, reveal, mark or probe.

To prove `compare` introduce R,k,T,d,U and all its hypotheses.
By §2 the coupled U equals W(T,d). Its kept win gives f(U) = 1.
Both branches of (3) therefore give one, contradicting `fee T d < 1`.
Eliminate this contradiction for the required conjunction. This
works at every preimage. Thus (3) supplies an actual record,
without a new relation between guesses and `Certified`.

**Why charging one is affordable on the first branch.** The
subsequent calculation has to use the adjusted cost. Write
B = `Network.baseTable` for the blank in the following formulas.
By [`Trial.actualSide`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterMeterSide.lean#L33-L40)
and [`net`, `remaining` and `excess`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterMeterTrim.lean#L38-L71)
the integrand at T,d is

    r = (if 1 ≤ L+P then 0 else max 0 fee(T,d)) − max 0 (L+P−1).

The first maximum equals the fee. The complete table is

| L | P | fee(T,d) | r | L + P + r |
|---:|---:|---:|---:|---:|
| 0 | 0 | f(W) | f(W) | f(W) |
| 0 | 1 | 1 | 0 | 1 |
| 1 | 0 | 1 | 0 | 1 |
| 1 | 1 | 1 | −1 | 1 |

In particular f(W) ≤ L+P+r. The last row is a subtraction of one
overlap. Dropping that saving gives a valid upper bound. Charging
it as a second independent saving elsewhere would be invalid.
We have the exact identity

    r = 1_{L=P=0} f(W(T,d)) − 1_{L=P=1}.                          (4)

To see how these rows enter the bill, sum f(W) ≤ L+P+r,
then apply (2) and [`charge`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterServicePrice.lean#L69)
on each accepted chunk at a fixed tape, and average over tapes.
That route replaces the **sum** of losses by an upper bound using
the ordinary prices. It gives no pointwise replacement of L by
the sum of prices on a single table. The existing
[`exact_billing` and `lower_cost`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterMeterSavings.lean#L35-L79)
already implement the needed averaging for records.

## 4. A sufficient condition for the P comparison

Use the parameters of
[`comparison_of_recordsP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPComparisonOfRecordsP.lean#L38-L88)
at whatever point the candidate ledger uses. Write

    A_k = retainedRecordsP P₀ fail p Q x a k,
    μ_k = coinLawP P₀ ξ fail p k,
    M_k = (A_k.audit).amount μ_k,    C_k = A_k.actual μ_k,

where P₀ denotes the point, independent of the flag P in (3).
Use the records of §3 at every index, including those outside
the support. Their sk, oracle, keep and validity proofs must
exist there too. On unused indices one may set keep to false
if the remaining parameters are supplied. Choose one set of
records before quantifying over the price rows and permitted
lifetimes.

For each k let R_k be the mean of (1). Use exactly the
[`Family.actual`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterMeterFamilyCost.lean#L33-L46)
order of integration. Take the family inputs from
`inputs μ_k A_k.audit.supply A_k.audit.emit`, then T under
[`counting Table`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterMeterSwap.lean#L31-L37),
then d under `fair n`. For these fixed inputs use their
[`bookP` trial](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPOuterKeptP.lean#L64-L84)
and its own c, ss and tag on T. Formula (4) gives

    C_k = R_k − E 1_{L=P=1} ≤ R_k.                              (5)

For the equality, add the overlap flag to (4) and apply
`RootGame.add` successively under `fair n`, `counting Table` and
`inputs`. Subtract the overlap mean in the rationals. For the
inequality use [`mean_nn`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterMeterSwap.lean#L34-L37)
at the same three levels. In particular `A_k.audit.fee μ_k` is the
mean of **untrimmed** fees and (5) need not hold for it.

Here are two sufficient inputs, for each usable k. Write [y]₊
for `ENNReal.ofReal (y : ℝ)` on rationals y.

    amount k ≤ [M_k]₊ + raw k,                                  (6)
    [R_k]₊ + raw k ≤ gap k.                                     (7)

One may use [C_k]₊ in place of [R_k]₊, or an upper bound on
either. For unusable k keep `amount k ≤ 1`. Under these premises
the [`Comparison`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPAveraged.lean#L80-L88)
conclusion of `comparison_of_recordsP` holds with the same coin,
input, driver and zero additional counter as in that theorem.

**Proof.** Replace just the reasoning inside the local `pass`
of `comparison_of_recordsP`. Given its inequality M_k ≤ z + C_k,
monotonicity and subadditivity of `ofReal` yield

    amount k ≤ [M_k]₊ + raw k
             ≤ [z]₊ + [C_k]₊ + raw k
             ≤ [z]₊ + gap k.

Equivalently it suffices to give the single inequality
`amount k ≤ [M_k − C_k]₊ + gap k`, since M_k − C_k ≤ z.
For a strong key, use [`Family.pays`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterMeterFamilyCost.lean#L35-L41)
with the given permitted lifetime and row, then the
`BasisP.main_game` equality. Strong implies usable. For a usable
key which is not strong use the same `pays` at 2^40 and
`BasisP.rare_game`. The extra term in `rareCost` is zero since
its exponent here is zero. These give the first two fields of
`Comparison`. The last field is the unusable premise. Every
comparison uses the same M_k and C_k.

**How to use existing inputs.** Equation (6) follows from the
`g`, `nf`, `rawLaw` and `cover` fields of
[`EnvironmentP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPOuterKeptP.lean#L108-L125)
by [`raw_fitP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPOuterKeptP.lean#L89-L97).
Equivalently one may prove (6) directly in mean, with all
omissions included in `raw`. For the retry convention of the
wrapper, show R_k ≤ [`retryShare Q (b k)`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterPhysicalAccount.lean#L48)
= n·2^−272 + b(k) in rationals and retain its debit premise to
obtain (7). The payment may also be apportioned directly in (7).
Keep the original global bound on E gap.

The finer estimate (5) replaces the use of
[`side_fitP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPOuterKeptP.lean#L98-L105),
which first increases `actual` to `audit.fee`. Feeding (3) to
the literal `EnvironmentP.retry` would demand the untrimmed
price, including all the ones in (3). Instead pass the proved
`Comparison` to [`StoreUA`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPTopPoint36StoreUA.lean#L39-L58)
or [`StoreUAC`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPTopPoint36StoreUAC.lean#L37-L55)
using the instantiation at the end of
[`RecordsUA`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPTopPoint36RecordsUA.lean#L55-L67)
or [`RecordsUAC`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPTopPoint36RecordsUAC.lean#L52-L64).
The additional counter is identically zero, so its bound by 2^41
is immediate. This is a paper replacement of the wrapper's
comparison proof. The Lean wrappers still have their original
types.

## 5. What must be proved about the physical rows

The construction eliminates a universal `OutsideOK ∧ ¬Certified`
argument from the record construction, including the suggested
implication from a guess to `¬Certified`. The fee definition
resolves the quantifiers without making the keep decision a
function of hidden source coordinates. It does not remove any
win from the amount to be priced.

For a concrete proof of (7), restrict attention to L=P=0 on the
source. Then on that source all active rows have guesses below
one, the tag is off and the run is alive. For the **moved**
destination with a kept win, §§2–3 give coupling and `valid`.
[`Network.uncapped`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterMeterActual.lean#L39-L57)
supplies `Passed` after using `Dispatch.uniform`. The
[fixed meter](Uniform2754WorkerThreeMachine.md#4-same-q-including-the-final-verifier)
provides the call premises, conditional on its path hypotheses.
These steps leave actual menu consistency and the identification
of the public key in the selected network.

On these rows a sufficient path argument is to cover any
exceptional or retry event first. Else prove `OutsideOK`.
Now `combined = L + (1−alive) = 0`, so `clean` gives the
**positive** certificate. On this kept win (3) gives
`fee(T,d) = f(W) = 1`, so neither the `fee < 1` premise of
[`Retained.compare`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterPhysicalRetained.lean#L40-L49)
nor the `fee < f(W)` premise of
[`SignalEvents.terminal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterServiceSignal.lean#L40-L46)
holds, and [`keptRecord`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterPhysicalRetained.lean#L50-L81)
never requires `¬Certified` here.

The delivery and faithfulness fields of the certificate can be
used in a separate proof that the agreeing replay and final
verifier cannot have a novel accepted packet unless another
priced event occurs. Alternatively apply the finite
[first-difference split](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754R1ExchangeDwin.lean#L14-L43)
to the two actual paths and pay for both disagreements and
agreeing wins. Either approach needs the physical replay and
byte-binding arguments. Existence of the certificate alone
does not exclude a win.

Concretely, for nonnegative costs y_j on the same samples,
a pointwise cover of (1) by Σ_j y_j and a bound
`[Σ_j E y_j]₊ + raw k ≤ gap k` imply (7) by finite summation.
Pay each use of a tick once. A missing class of agreement or
disagreement stays in R_k until it has a proof or a payment.
Separate inputs are still required for the installed law,
the observed comparison (6), the strong, weak and unusable
key bounds, the table receipts and the aggregate inequality
on gap. None can be supplied by setting the keep flag alone.
