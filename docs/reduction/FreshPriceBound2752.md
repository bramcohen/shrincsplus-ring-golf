# Full fresh price from the concrete width bounds (RL-02)

Fix a key, a message, a finite oracle domain `D`, a cut `i < 2^25` and a
level `j`. Use `SignerLog.sub = images2752`, the installed keygen computation
`top`, and the tree and mark obtained from `keyedView`. Put
`G = D → BitVec 256`. The trace is

```lean
let fee := fun k g => feeAt sub sk tree mark k (m, g)
let live := fun k g => liveAt sub sk tree mark k (m, g)
let t := msgTrace sub sk tree mark m (sheetInner sheet15Flow fee live)
```

This is the trace in the `fresh` argument of `price_of_sheet` when its
sheet is `sheet15Flow` and its raw fee, live status and kind come from the
same concrete trace. The target is the `StageLaws.ht2` field

```lean
part sheet15Flow t i j .fresh ≤
  sheet15Flow.gain 2 * t.inner i j 2 + weight t i j * sheet15Flow.loss 2 j
```

Write `τ g := transcript sub sk tree mark top i (m, g)` and
`κ g := kap sk top m tree0 mark0 i g`. The stage bounds apply on
`τ` fibers. The available unread and cut-constancy lemmas apply on
`κ` fibers. The following comparison lets us use both on the same event.

## When the two fibers agree

Assume that the seed query occurs in the sign calls before every live cut
at `i,j`, or in the keygen calls for that sample. Equivalently for this
argument it suffices that its reply is determined by `τ` at every live
representative. If the seed is outside `D`, its reply is already fixed by
`hashOf_out`.

For a live representative `g₀`, the precise comparison is

```lean
theorem transcript_eq_iff_kap_eq_of_live {D : Finset Query}
    (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (i : ℕ) (j : Level) (g₀ g : D → BitVec 256)
    (hlive : liveAt SignerLog.sub sk (keyedView tree0 top)
      (keyedView mark0 top) i (m, g₀) = some j)
    (hseed : SaltWire.seed (zM sk m) ∉ D ∨
      SaltWire.seed (zM sk m) ∈ readAt SignerLog.sub sk
        (keyedView tree0 top) (keyedView mark0 top) i (m, g₀) ∨
      SaltWire.seed (zM sk m) ∈ keyRead top ((m, g₀) : Sample D)) :
    let τ := fun u : D → BitVec 256 =>
      transcript SignerLog.sub sk (keyedView tree0 top)
        (keyedView mark0 top) top i (m, u)
    τ g = τ g₀ ↔ kap sk top m tree0 mark0 i g = kap sk top m tree0 mark0 i g₀
```

The conclusion ranges over every `g : G`, including tables whose
status was initially unknown.
This comparison is between the entire fibers because the stage-3 bound
counts selector acceptance on the entire `τ` fiber.

* Suppose that `τ g = τ g₀`. Let `T` be the cut time of `g₀`. It
  equals `cutT` by `Cuts.segment_status` and `Cuts.status_some`.
  On each sign call through `T` under `g₀`, equality of the transcript
  values at that coordinate gives equality of the two replies. In
  `D`, the value on the `g₀` side is `some (g₀ q)` and forces the
  other side to be `some (g q)`. Outside `D`, both replies are zero.
  The same argument applies to the keygen calls under `g₀`. In
  particular it gives seed equality under the seed-read premise.
* By `calls_on_calls`, the sign calls at the fixed fuel `T` agree.
  Thus their revealed tables `obsAt T` agree. The key views agree by
  `keyView_const`. Now `cutsG_agree` gives equality of cuts through
  `i` using these two views and the seed equality. In particular the
  cut at `i` of `g` has time `T`. These are the four components of
  `κ` equality. By `liveAt_class`, `g` is live at level `j`.
* Conversely suppose `κ g = κ g₀`. The cut times agree by
  `cutTime_class`, and each is `T` since `g₀` has a live cut.
  Thus `kap_obs` gives equal sign reveals at the actual cut time and
  `kap_key` gives equal key reveals. At each `q : D`, the transcript
  is the union of those two optional replies. If the first is present
  it is the reply in the union. Otherwise the second is the reply in
  the union. Consequently the two transcripts agree pointwise.

The seed cannot be erased from the cut argument based on transcript
equality alone. In an abstract run with no oracle calls, a ready
predicate that depends on a hidden seed bit could make one table live
and the other dead, with both revealed tables empty. For the installed
run the seed-read assertion should come from the boot trace.
`SignLogBootSpan2752` has a seed call in `bothRun`, and
`startup_first` identifies the startup call list. A supplier still
needs to connect that startup prefix to the actual live cut used here.

## Live fibers and the width sum

For each `c` with a witness `g₀` of `τ g₀ = c` and
`t.live i g₀ = some j`, use the cut-class values
`q0C`, `b0C`, `markC`, and `fsC` at `κ g₀`. For other
fibers any defaults suffice. The scan-coordinate fallback may use the
existing domain hypothesis of `q0C`.

The fiber comparison transfers `cut_hconst` and `cut_hb` to the
whole live transcript fiber. It also transfers `cut_hinv` in both
directions, including the reverse direction for a table outside the
fiber, since the equivalence is for arbitrary `g`. On this
partition the needed invariance has the following exact guard.

```lean
∀ c, (∃ g, τ g = c ∧ t.live i g = some j) →
  ∀ g a, τ g = c ↔ τ (Function.update g (q₀ c) a) = c
```

The older `fresh_of_fibers` statement asks for invariance even on
fibers with no live representative. Its proof only invokes the
assumption inside the branch with a live witness. The corresponding
guarded argument is `hfresh_full` in astra-w23's
`SignLogCapMomentFreshFull2752` at `1f90d7509`.

For a live fiber let `M` be its probability and
`B = blockRate BUDGET_SIGN ^ b₀ c`. Its spent weight is exactly
`B * M`, by live constancy and fee constancy. Split its fresh charge
into the three widths using `widthAt`. For each width, the four
conditional stage inequalities and the concrete class/stop laws give
`hfresh_w_concrete` on that same fiber. Its selector probability is
bounded by `M * acceptance * strict2752.wt (widthIndex w)` by
`fiber_fresh_le`, using only the guarded invariance. Each multiplier
`B * rate15 * (freshSlope j * zWidth w + freshOffset j)` is
nonnegative. Multiply, sum the three bounds and use
`width_affine_mean` and `widthRho_sum`. This gives the desired
spend factor times the common affine fresh price. A fiber with no
live representative contributes zero on both sides, regardless of
its transcript or class values. Sum the finite partition and apply
`sheet15Flow_hinner` on the same `fee`, `live` and `kindAt`.
The result is the displayed full fresh bound. It uses no skip or
frozen premise.

## Remaining inputs to the installed instantiation

The assembly uses the seed-read assertion above, scan-coordinate
coverage, the live unread-scan gaps and the four actual width-stage
suppliers required by `hfresh_w_concrete` (including class/stop data).
It gives the exact fresh premise conditional on those suppliers.
A width bound on a coarse transcript does not by itself bound any
strictly smaller cut-class event with its own, smaller selector
probability. The fiber comparison is what justifies retaining the
existing conditional stage inequalities.
