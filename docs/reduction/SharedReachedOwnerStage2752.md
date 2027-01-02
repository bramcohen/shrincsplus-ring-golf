# The reached shared Owner stage: a cylinder-local joint coupling

This note addresses `CERT.3.2.7.0.u8`. It separates the reusable
probabilistic argument from the physical replay and defect estimates that
must be proved for the installed signer. The Owner stage is the final
stage `n = s.val` of `InstalledSharedFiberPrices`, after all shared HT
stages. Its successful endpoint is `Issue.Opening.Typed`.

## The exact observed fiber

Fix the cut `i,j`, class `c`, stratum `s`, observation `z`, and a table
`g0` satisfying `obs s.val g0 = z` and `reach s.val g0`. Let

* `E(g) := obs s.val g = z ∧ reach s.val g`,
* `S := sharedStageCoords sk top m i (e s.val g0) g0`, and
* `C(g) := Cyl S (fun q => g0 q.val) g`.

`shared_stage_cylinder` gives `E = C`. In particular, this is a
conditional statement on the *actual reached fiber*, not a partition
made from the full future trace. The context equality on `C` fixes
`widthAt` for the selected shared scan by `shared_width_of_ctx`.
One must still identify this width with `width paid.p` in the reached
physical Owner handoff. Alternatively, partition `C` by the latter
width, as `shared_owner_fiber_prices` does. Denote the Owner width on
such a fiber by `w`. The carry at the stage start is fixed if it is
read from the observed machine state. Its needed range is
`carry < newCT 0`.

The observation also fixes the *machine state* at the scheduled
Owner start, which is useful for the carry. If
`Chain.stageObs ... s.val g = Chain.stageObs ... s.val g'`,
`Chain.stageObs_times` makes their `e s.val` clocks equal. The second
component of that observation is `obsC` at this common clock. Its
first projection makes the physical signing reveals equal. Apply
`runAt_det` at the common clock (with `n=T`) to obtain equality of
the entire `runAt` executions, hence of their machine states and
compression counts. Thus every machine field, including the Owner
carry, is constant on a witnessed reached observation fiber.
This does not identify the constant state with the canonical paid
handoff; that is the separate provenance problem below.

For the coupling below, a width subfiber must itself be a coordinate
cylinder or a disjoint union of such cylinders. Numerical width
aggregation alone does not provide that property. Proving
`width paid.p = widthAt` on `C` is the shorter route if the physical
handoff establishes it; otherwise refine by the builder transcript
using `builder_fiber_partition` before the ordinal exchange.

If `E` is empty, both desired weighted expectations are zero. Thus
all the following work is for a witnessed cylinder of positive mass.

## One-cylinder ordinary moment

Write `R = blockRate BUDGET_SIGN`, `K(g)` for the number of blocks
between `e s.val g` and `e (s.val+1) g`, and `P(g)` for the final Owner
pass. Add an independent ideal auxiliary Owner table
`y : OwnerAux w`. Let `G(g,y)` assert that the physical run and the
enlarged ideal tape satisfy the good-domain correspondence. This is a
**joint** predicate: merely projecting it to a predicate on `g` loses
the request-label coupling.

For this fixed cylinder, a fresh labelled request selector

```lean
ask : ℕ → List (BitVec 256) →
  Option (Unread S × InstalledOwnerSite w)
```

and a finite horizon `T` should enumerate only the physical first
reads made in the Owner pass. Known or repeated reads are replayed
from the already observed table or earlier answers. The request
prefix argument in `SharedOrdinalTapeReplay2752.md` then identifies
each selected physical answer with its ordinal ideal site after
`ordinalCouple ask T`.

The required pointwise good-domain implication is, for every unread
table `z0` and ideal auxiliary table `y`, with
`g = mergeCyl S v z0` and the exchanged tape `exp_tp`,

```text
P(g) ∧ G(g,y) ⇒
  Goodn merkleNodeOf rsd (shape w) exp_tp.1.1
  ∧ K(g) ≤ ownerFixedBlocks w + 97
           + needed merkleNodeOf rsd (accept 0 carry screened) exp_tp.1.
```

The second conjunct counts *every* compression from the actual stage
start through the first typed Owner return. Any blocks before the
first Owner request, on rejection, or in a restart belong to `K` and
must be accounted for in the fixed term or in an explicitly proved
separate term. The existing `owner_joint_cylinder_le` then yields

```text
E_{(g,y)}[1_C(g) 1_P(g) 1_G(g,y) R^K(g)]
  ≤ zWidth(w) · CountScreen.multiplier(0) / 10^10 · Pr(C).
```

The theorem can be applied with the single cylinder `C`; no global
disjoint partition is needed. This observation avoids constructing
future-dependent fibers and keeps the carry fixed before the Owner
randomness is exchanged.

## Defects and the numerical split

There are two independent defect obligations on the *same* cylinder:

```text
Pr_{(g,y)}[C(g) ∧ P(g) ∧ ¬G(g,y)]
  ≤ stageBadQ(0) · Pr(C),
Pr_g[C(g) ∧ ¬P(g)]
  ≤ stageFailQ(0) · Pr(C).
```

The second expectation may equivalently be over `(g,y)`, because its
indicator ignores `y`. It is **not** implied by the first estimate:
an execution can fail before any good-tape comparison is attempted.

Independently, the installed machine must give the hard bound

```text
C(g) ⇒ K(g) ≤ widthBlocks(widthIndex w) + 1250000.
```

The existing `OwnerStart.owner` fixed segment does not by itself give
this bound. Its full path allowance is 2,746,229 blocks, whereas the
largest Owner hard allowance (width 64) is
`807293 + 97 + 45472 + 1250000 = 2102862` blocks. The fixed path
allowance is larger by 643,367 blocks. The hard argument therefore
has to use the bounded number of physical offers (at most 1,150,000)
and the bank/menu and slot accounting of
`owner_whole_cache_hard_le` or `owner_first_list_hard_le`.
`shared_owner_block_cap_of_handoff` already transfers this budget to
the scheduled first stop, conditional on a matched `Paid`, `Launch`,
`nextReady .ht0`, handoff prefix, `BankFrom`, and ring state. The
remaining physical step is to construct these witnesses at every
reached Owner start with the same hash, entry, tree, mark, scan,
level, and selected place.

It is enough to produce a verified later Owner endpoint `u` with the
corresponding hard bound on the block increase from `e s.val g` to
`u`. If the first `StopC` is already true at the stage start, its
cost is zero. Otherwise the reached start is the open `StageEnd` at
layer 0: from `shared_prefix_hit` when `s.val = 0`, and from the
preceding HT pass when `s.val > 0`. The comparison endpoint must
either satisfy `StopC` itself (typed return, Ready cut, or closed
state) or be followed by a certified zero-block path to such a
state. A bare rejection PC requires that additional stop check. The
first-stop time is no later than that certified endpoint;
monotonicity of `runBlocks` transfers the block allowance to `K`.
This is the same first-stop principle used in `shared_ht_block_cap`,
with a different Owner row budget.

The reusable start lemma has the following exact statement. At a
current live shared cut, let `n = s.val`, let `e` and `stop` be the
installed shared stage clock and stop predicate, and assume passes
at every `k < n`. Then at `t = e n g` either `stop n t (run g t)`
already holds or the actual signer is open at `t` and its state
satisfies `StageEnd` at `.ht0` for this cut.

For `n=0`, `shared_prefix_hit` supplies the least `hitAt` candidate.
The definition of `hitAt` gives the open `StageEnd (layerOfNat 0)`
branch or a Ready cut, while a closed or fuel-exhausted state gives
the immediate stop. For `n=k+1`, the assumed pass at `k` is open
and satisfies `sharedNext k`. Since `k<s.val`, the HT branch of
`sharedNext_iff_stageEnd` gives
`StageEnd (layerOfNat (s.val-k-1))`. Here `s.val=k+1`, so the
layer is `.ht0`. This proof identifies the physical ring state at
the exact scheduled clock; it does not yet construct `Paid`,
`Launch`, or `BankFrom` witnesses for it.

## The missing provenance at the first stop

`canonical_shared_launch` constructs a `Paid` and `Launch` from the
live keyed cut. `shared_padded_witness` constructs a later physical
`StageEnd` from that same `Paid`, with a timed tape and no intervening
successor cut. But `canonical_shared_open_entry` takes the *least*
`hitAt` time before that later witness. Its result contains only the
existential `StageEnd` fields: a historical scan state, selected
place, decoded state, ring, and tables. The proof does not identify
those fields with the canonical `Paid` from `shared_padded_witness`.
The same loss happens after each successful HT stage when the next
end time is defined by `Chain.firstAfter`.

Consequently, the new start lemma above supplies the physical ring
predicate at `e s.val`, but it does **not** discharge the same-ring
premise of `shared_owner_block_cap_of_handoff`. A bare `StageEnd`
cannot be substituted for `Paid`/`Launch`: its existential old state
and decoded state are not equal by definition to those chosen from
the earliest live cut.

The useful strengthened invariant is a *provenanced stage end*: at
each reached start time `e n`, carry the canonical `Paid`, `Launch`,
retained `BankFrom`, actual timed calls from the keyed cut, and the
specific handoff witness for the row that just ended. Prove the base
at the least prefix hit by a first-occurrence statement for the
canonical timed path (or a uniqueness theorem for `StageEnd` on that
path). For the induction step, compare the next canonical handoff
with `Chain.firstAfter`; show no earlier stop on the physical row,
using the path-window exclusion and `quietC`. Only then can one
rewrite the scheduled state to the canonical handoff state and call
`shared_owner_block_cap_of_handoff`. A later candidate endpoint
without first-occurrence does not provide this equality.

There is a concrete place to retain the witness. In
`canonical_shared_physical_windows`, the successful `.ht0` call to
`lower_physical_window` returns an `after0` disjunction. Its success
branch contains the actual time `b0`, the endpoint state `t`, a
`Prefix image paid.h (PathWindow.nextStop .ht0) s t`, and
`nextReady paid d w .ht0 ... s`. The current theorem discards
`after0` with `_` when it assembles the three observed windows. A
new Owner-specific version can return this success branch together
with its original `paid`, `launch`, and `BankFrom`. The unresolved
comparison is then sharply local: show the scheduled time
`e s.val` equals this physical `b0` on a reached pass path. The
existing time-bound proof only gives `e s.val ≤ b0`; equality needs
exclusion of an earlier `.ht0` `StageEnd` or cut in that physical
window. `quietC` addresses the cut, but a row-local first-handoff
lemma is needed to exclude an earlier ring at PC `0x69cc`.

The time inequality and cut exclusion alone cannot imply the desired
equality. In the abstract `Chain.firstAfter` model, start at time 0,
let the stop predicate hold at times 1 and 2 because both states
satisfy the pass predicate, and let no state be Ready. A canonical
path witness at `b0=2` is a valid later candidate and `quietC`
holds, but the scheduled first stop is 1. This two-stop example
shows exactly why the retained physical prefix needs a first-ring
property; it is not a claim that the installed signer has two such
rings on the same path.

### The precise first-ring obligation

The available native prefix is weaker than the suggested row-local
exclusion. In `SignLogCapMomentPaidA5LowerTrace2752`, the successful
`.ht0` tape ends in `z` with
`Prefix image paid.h (PathWindow.nextStop .ht0) u z ...`.
`PathWindow.nextStop .ht0` is `ownerStop`, whose PCs are `0x8ce8`
and `0x136c`; `Following .ht0 z` instead makes `z.pc = 0x69cc`.
Thus this `Prefix` certifies no earlier Owner stop, but says nothing
about an earlier Ring PC. The generic `PathWindow.reveal_prefix`
cannot be used directly to exclude Ring either: its `interior`
windows include `(0x69cc,99)`. `SignLogA5Budget2752.dryStrip`
does exclude `0x69cc` on its strip, but that is a different segment
of the path and does not cover the whole `.ht0` handoff. These
source facts prevent treating first-ring as an existing path lemma.

Let `a` be the reached scheduled Owner start `e s.val`, `b0` the
retained physical `.ht0` handoff time, and `a0` the beginning of its
timed `.ht0` path. A sufficient comparison certificate has three
parts:

1. **Time enclosure:** `a0 ≤ a ≤ b0`. The existing observed-window
   argument proves only `a ≤ b0`; it does not show `a0 ≤ a`.
2. **No earlier matching ring:** for every `t` with `a0 ≤ t < b0`
   and an open physical run, the state at `t` does not satisfy the
   `.ht0` `StageEnd` for this keyed cut. This must follow from a
   control-flow and row-provenance argument on the concrete path;
   `Prefix ... ownerStop` alone is insufficient.
3. **No earlier cut:** a Ready/cut state at `a ≤ t < b0` is excluded
   by `quietC` on the reached pass, with the required open and
   `CYCLE_LIMIT` side conditions. The closed-run stop is excluded by
   the same reached-pass hypothesis.

Under these three conditions, `a` is itself a `.ht0` `StageEnd` by
`shared_owner_start_or_stop` and the reached pass. If `a < b0`,
condition 2 contradicts that StageEnd; therefore `a = b0`, and the
physical handoff state at `b0` is exactly the scheduled Owner state.
This reduces the hard-price adapter to two checkable native lemmas:
time enclosure and no earlier matching ring. A stronger direct
proof that *every* `.ht0` `StageEnd` between the keyed cut and `b0`
has the canonical `Paid`/`Launch` provenance would also suffice and
would avoid comparing times.

The generic first-stop calculation is short and can be checked
independently. Let `a ≤ b`, suppose `Stop b (run x b)`, and suppose
`¬ Stop t (run x t)` for every `a ≤ t < b`. Write
`n = Chain.firstAfter run Stop a x`. The witness at `b` makes the
`Nat.find` branch active, and `Nat.find_min'` gives `n ≤ b`.
`Chain.firstAfter_spec` gives `Stop n (run x n)` and
`Chain.le_firstAfter` gives `a ≤ n`. If `n < b`, the no-earlier
premise contradicts that stop. Hence `b ≤ n`, so `n=b`.
The native first-ring and cut facts above are exactly what must
instantiate the no-earlier premise at the scheduled Owner stage.

There is a narrower native route to the first-ring lemma than a
whole-program PC analysis. `SignPathDispatch.revealSteps .ht0 = 358`
and `afterReveal .ht0 = 0x20ac`.
`Reveal.Lower.run .one` starts at `0x2054` and reaches `0x20ac`
after `6 + 16·22 = 358` steps. Then
`SignPathAdvance.advanceCost .ht0 = 1`; its `toRing` symbolic
execution is the single jump from `0x20ac` to `0x69cc`.
Consequently, the `359`-step handoff from its `nextReady` state can
be shown first-ring by proving a PC invariant only for the concrete
358-step `Reveal.Lower.run .one` trace. Its program counter stays
in the lower reveal routine until the endpoint at `0x20ac`, so the
final jump is the first Ring PC on this handoff. This property is
not exposed by the current `Steps` conclusion of `Reveal.Lower.run`;
it requires an enhanced trace invariant or a control-flow scan of
that one routine.

The full physical candidate from the `.ht0` `Entry` starts *before*
this handoff. The earlier lower-row body must separately exclude
Ring PC until it reaches `0x2054`. Its path is covered by the
`PathWindow.windows` lower-code ranges, whose last interval ends
at `0x2054`; a specialized confinement certificate can use those
ranges and permit `0x2054` as the terminal PC. Only after both
segments are sealed does the candidate from `Entry` to `b0` have
the no-earlier-ring property required above. The existing broad
`revealWindows` validation includes the Ring window because it
also transports later execution, so it cannot alone supply this
specialized exclusion.

### Selected width is the physical Owner width

The width-matching side condition can be discharged independently
of the first-ring problem. Suppose
`selectPhys (mark x) (fsAt ... i x) (scanReply ... i x) = some p`.
`Uniform2752.GiveUp.Phys.selectPhys_some` supplies both
`PhysSelect.pick (mark x) (scanReply ... i x) = some p` and
`¬ PhysSelect.excluded (fsAt ... i x) p`. Expanding
`physKind` and `PhysSelect.kind`, the first fact substitutes `p`;
expanding `PhysSelect.kindOf`, the second rules out `.skip`.
Its remaining branches are `.fresh (width p)` and
`.shared k (width p)` for some stratum `k`. By the definition of
`widthAt`, **both** give `widthAt ... i x = width p`.
No assumption that the kind is shared is needed. The only further
work in the Owner adapter is matching the selected `p` to the
`Paid.p` used by the native hard-price tape; the width equality
then follows from this general selected-place lemma.

On a reached shared observation fiber, the width is constant even
before identifying the complete selected place. Equality of
`ctxOf sk top m i r0 g` and `ctxOf ... g'` fixes the keyed mark
and scan reply. If `kindAt ... i (m,g) = .shared`, then
`physKind ... = .shared k w` for some `k,w`; unfolding
`PhysSelect.kind` shows that
`(Digest.pick mark scanReply).map width = some w`.
The `.shared` branch excludes `.skip`, so its chosen place is not
excluded, and both possible stratum cases in `kindOf` carry
`width p`. The same reasoning for `g'` yields `some w'` from the
same pick, mark, and reply. Injectivity of `some` gives `w=w'`;
`widthAt` is respectively `w` and `w'`. This is the
`shared_width_of_ctx` argument from the earlier shared-stage line,
ported as an independent green-base lemma. It justifies choosing
one `OwnerAux w` for an entire witnessed observation cylinder.

The stage observation contains this context verbatim. In fact,
`obsC ... T g = obsC ... T' g'` for **any** two times `T,T'`
implies equality of `ctxOf ... g` and `ctxOf ... g'` by projecting
the second component. Hence, if both samples have shared kind,
`shared_width_of_ctx` gives equal `widthAt` values without needing
equal times or an equality of physical machine states. Equality of
two `Chain.stageObs` values supplies the required `obsC` equality
by its second projection, so every nonempty reached observation
class has one width. In the Owner joint coupling, choose that width
from a representative of the class and use `OwnerAux w` on its
entire coordinate cylinder. This avoids a width subfiber that might
fail to be a cylinder.

Then `owner_hard_pow_le` bounds `R^K` by
`zWidth(w) · priceQ(1250000)` throughout the cylinder. Split the
successful moment into `G` and `¬G`, use the ordinary moment on
the former and hard price times bad probability on the latter. Use
hard price times failure probability on `¬P`. The resulting two
coefficients are exactly

```text
zWidth(w) · ownerCoeffA0Q
  = zWidth(w) · (CountScreen.multiplier(0)/10^10
                    + priceQ(1250000) · stageBadQ(0)),
zWidth(w) · ownerCoeffF0Q
  = zWidth(w) · priceQ(1250000) · stageFailQ(0).
```

This is the `stage_joint_succ_fail_split` argument already used for
fresh Owner, now on the reached shared Owner cylinder. Since both
coefficients are nonnegative and
`zWidth(w) ≤ sharedWidthCap`, they imply the exact `sharedBackA s s.val`
and `sharedBackF s s.val` inequalities. `FailC` is `¬PassC` at the
first stop, as in the reached HT argument; this equivalence must be
checked at the final Owner branch too.

The numerical split and width aggregation are already present as
`shared_owner_price_at_width` and `shared_owner_fiber_prices` on
Cedar's `cedar-shared-owner-fibers` branch. The remaining contribution
here is the joint one-cylinder physical coupling interface and its
connection to the scheduled handoff. Together they prove both
`InstalledSharedFiberPrices` clauses at `n = s.val` once the physical
replay, handoff, bad mass, and failure mass are supplied. The failure
continuation quote and final typed output price are separate endpoint
facts in `SharedReplayStageEnds2752.md`.

## Why the existing ideal bound alone does not close u8

The ideal weighted moment controls `P ∧ G` only. For a one-point
probability space, let `C` hold, `P` fail, and let `G` be false. The
ordinary moment is zero regardless of `K`, while the required failure
moment is `R^K > 0`. Likewise, with `P` true and `G` false, the
ordinary moment is zero while the successful moment is positive.
Thus neither requested stage inequality follows from
`owner_ideal_bound` without the hard cap and the two conditional
defect bounds. A plain unweighted success probability is also
insufficient when `K` varies.

The concrete work remaining is to build `ask` from the installed
Owner request tape and prove that it uses fresh pairs of unread
physical coordinate and ideal Owner site; establish the good-domain
block comparison above; prove the hard block bound at the first
stage stop; and bound both defects on the reached cylinder. These
are the precise interfaces to be filled before asserting u8 in Lean.
