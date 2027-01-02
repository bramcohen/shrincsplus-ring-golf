# One accounting proof for stopped-chain rows

RP-1 shares the comparison of a stopped computation with a
priced row table. The two initial variants are Rim and Repair.
The change keeps the existing value functions, exported statements,
terminal prices and conventions for charging a partial route.
The numerical witnesses are outside the comparison proof.

## The common state

A logical cut is an index and a state at that index. The index
can be a fuel, a date, or the remaining scheduled rows. The state
must carry the information on which the next row and its closing
fee depend. In a history sum, include the active finite fibre of
histories. The next fibre is the restriction to one common first
choice. A successor is a logical call and needs a proof that its
state is admissible. A stop pays its current terminal value and
does not use a successor. The list or fuel decreases on each call,
including a zero-price call. No step relies on the weight being
strictly positive.

Write `actual n x` and `allowance n x` for the actual and
certified values. At a continuing cut `(n+1,x)`, the manifest
provides one local row operator `row n x` on continuations.
The three input facts are its physical expansion, its order
transport on admissible calls, and its fee inequality. In
Lean the common comparison lemma can have the following
statement, with the concrete output types left at the interfaces.

```lean
theorem row_bound {X : Type} (live : Nat → X → Prop)
    (actual allowance : Nat → X → ℚ)
    (row : Nat → X → (X → ℚ) → ℚ)
    (stop : ∀ x, live 0 x → actual 0 x ≤ allowance 0 x)
    (unfoldCall : ∀ n x, live (n+1) x →
      actual (n+1) x ≤ row n x (actual n))
    (transport : ∀ n x, live (n+1) x → ∀ f g : X → ℚ,
      (∀ y, live n y → f y ≤ g y) → row n x f ≤ row n x g)
    (fee : ∀ n x, live (n+1) x →
      row n x (allowance n) ≤ allowance (n+1) x) :
    ∀ n x, live n x → actual n x ≤ allowance n x
```

Induct on `n`, generalizing the input state. A successor bound
is the expansion, transport of the induction hypothesis, and the
local fee inequality, in that order. A value on any intermediate
terminal branch is included in `row n x` as a constant, so the
transport does not compare a stopped value to a fresh call.
If there is direct state compression, the manifest maps every
contributing actual successor to its dominating row. The adapter
uses the successor inequality only after proving reachability.
The existing `Uniform2754.BlockFold` is the unrestricted global
order case. Reuse its positive sum lemmas. The restricted order
case here is needed where the existing row uses facts that hold
only on feasible states.

For fixed branch weights the operator is a terminal charge plus
a finite weighted sum of calls. A nonnegative weight permits
multiplying the continuation inequality. Positivity of the
terminal value is needed only if the adapter inserts a new
terminal or proves an empty sum below a bound. Dividing a sum
requires a nonnegative reciprocal, or a positive denominator
when the adapter uses identities for a particular quotient.
A maximum of finitely many bounds can be transported by applying
the inequality at each of the same branches. One cannot infer
additivity through a maximum. The separate source interchanges
of sums and products are required only when the row is linear.

## History-fibre recurrence

For a scheduled sum the shared inner induction should split the
finite index set `S` by the first choice. Use a typed state
space `X`, a row label `d`, and a transition alphabet `E`.
The manifest has `valid d x e`, `next d e`, weight
`weight d e`, current date, next date, and a terminal date.
The route attached to each index is a list. A closed route
consumes the scheduled list exactly and carries its terminal
state `end i`. On an empty schedule its weight is one, the
route is empty, and the starting state equals `end i`. A
nonempty route has a valid head `e` and a tail starting at
`next d e`; its weight is the head weight times the tail
weight. Relate a scheduled row's next date to the calendar of
its tail, including the terminal date.

Assume `i ↦ (end i, route i)` is injective on `S` and the
terminal quote satisfies `B i ≤ F terminal (end i)`. At the
empty row, `S` is empty or a singleton. The empty sum needs
`0 ≤ F terminal x`. In the singleton case the quote gives
the result directly. At a nonempty row set `U` to the image
of first choices. For each `e ∈ U`, keep the fibre alone.
Equality of two tails and terminal states in this fibre implies
equality of the original routes by adding the shared head.
Thus the induction hypothesis bounds the tail sum by
`F (nextDate d) (next d e)`. Multiply by the nonnegative
head weight and sum over `U`. The row fee is

```
∑ e ∈ U, weight d e * F (nextDate d) (next d e)
  ≤ F (date d) x.
```

This uses no probability normalization. The exact decomposition
of path weight, preservation of fibre injectivity, and closure
of the tail calendar belong in the common induction. A manifest
can use a larger declared set of first choices only if the
additional summands are nonnegative. Coarsening two choices into
one without summing their weights or retaining the fibre would
undercharge repeated calls. A one-node history with two indexes
and the same terminal state shows why the empty-row injectivity
premise matters.

## Which facts stay with the source rows

| Variant | Representative entry | Facts for the adapter |
|:--|:--|:--|
| Rim | `RowPlan.checked` in `Uniform2754ChainRimSweep` | `Sound`, volume and word bounds, nonnegative planned weights, safety of each live paired coefficient, suppression of the stopped true branch, and the `fallbackBound` comparison. |
| Repair | `Coins.Account.sweep` in `Uniform2754ChainRepairPhysicalInduct` | A chronological calendar, the leg source/valid/next relation, nonnegative leg cost, the terminal lane and quote, and injectivity of terminal lane and leg list on the chosen support. |
| Late | `chainUpper` and `CensusDp.step_mono` | The active suffix of the mask vector starts at the right index and determines the original pattern on its support. Carry pending masks, nonnegative normalized coefficients, and the stop reconstruction outside the kernel comparison. |
| Warm | `TraceUpper.rankTable` and `TracePackedStep` | The reachable key and selected panel, the bucket map of arrivals, the nonnegative continuation, limb fit for exact unpacking, and positive rounding divisors. Rounding and packed equality proofs are prior to the row inequality. |
| Radius | `Duty.LatePair.Joint.coldMonotone` and joint card folds | Bounds on the reachable counters and conditional row indices. Coefficient transport requires nonnegativity of the **difference** of hot and quiet lane prices; positivity of each price alone does not imply it. Preserve the natural-number limb and fit checks. |
| Ordered | `ChainOrderedProofFold` and `HighSource.OrderedChain.kernel_mono` | The residual subset/ordered-window state, support of the next state, nonnegative history weights, and cover parameters in `[0,1]`. Powerset expansion requires the fresh element premise and distinctness of the two branches. |

The Rim pilot uses `Marked × Bool` for the local comparison's
state. The extra bit selects the wild allowance or the accessible
row allowance. Both actual values are the same `sweep`. For
a wild request, or an accessible-row request with `keep=false`,
the paired operator calls the wild continuation at every
successor. For a kept row it calls the accessible-row
continuation. The selected continuation bit is the conjunction
of the requested bit and the row's `keep` test. Choose it
before recursing so a missing kept row needs no assumption at
the same depth. Both cases use the same physical paired
operator and `pairedOrder` on live successors. In the wild
case, first apply `fallbackBound` to the wild allowance
itself, then the row's `rollAll`. In the kept case the
allowance step is exactly `rollKept`.

The Repair pilot instantiates the history-fibre theorem with
`X = Lanes n`, `E = Leg n`, `date d = d`,
`nextDate d = d+4`, and terminal date 36. The present
`calendar`, `chainOK`, and `chainCost` unfold into those
inputs. Use the same `S`, terminal lane map and terminal
quote as the old result. No dominance between unrelated
lane histories is needed.

The two pilot families have the smallest raw totals of the
six source prefixes on the current bundle. This does not
predict the packaged reduction. The current downstream uses
of old declarations must be inspected and the complete root
repacked at both endpoints. Any numerical table or statement
retained through another import continues to count.

## Retention seen in the pilot

The combined pilot at `5096ded14` placed the live-row
comparison and the history-fibre theorem in one module. R4
retains `Uniform2754ChainRimSweep` and drops
`Uniform2754ChainRepairPhysicalInduct` from the pinned
certificate. It still retains the entire shared module,
including the unused Repair calendar and history sweep.
Conservative short-name matching sees names such as
`calendar` and `sweep` in the Rim import closure.

Use separate modules for the two interfaces and distinctive
fibre declaration names. The Rim import should bring in only
the row-order induction. With the Repair pilot measured under
its own proof root, this also lets the two proof costs be
compared independently. A retained-module count alone does
not establish that every declaration inside it is used.

## Paired source-package results

Use reference source `561069c34d`, packer `3bcb09729` in S2
mode, and the source patch at
`5096ded1471c31f66ae999b6624abcc3fd97ed72`.
The two public theorem headers compare byte-for-byte. Neither
of the later draw-call follow-up nor the import split is part
of the combined pilot patch.

| Package root | Reference bytes | Pilot bytes | Change |
|:--|--:|--:|--:|
| Full `Uniform2752CertificateReduced` venue | 54,093,672 | 54,100,300 | +6,628 |
| Rim `RowPlan.checked` proof root | 4,226,069 | 4,286,137 | +60,068 |
| Repair `Coins.Account.sweep` proof root | 4,423,860 | 4,426,723 | +2,863 |

For the full venue the directory byte sums agree with the
packer. Both have 681 entries and a largest file of 2,095,740
bytes. The claim file is byte-identical. The full package
fingerprints are respectively
`77f999e73014f22530d7f140e109e5b237a8aa9973993fca0ddf652757e7ed34`
and
`c43f1cdb1d11932712a221a78bc7a51d24ace05e8befbf7857c2f313d5ff0ee0`.

The import-split overlay using
`28c0dd8f7fa511c3ac2809c6276d82089ae1ed3a` on the
original Rim adapter measured 4,282,540 bytes on the Rim
proof root. The split recovers 3,597 bytes from the pilot
but leaves it 56,471 bytes above the isolated baseline.
This is source staging only. No kernel acceptance or time
improvement was measured. The observed growth rules out
taking package savings credit for these pilots.
