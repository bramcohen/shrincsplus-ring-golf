# The cut class of the replay step (CERT.3.2, `replay_of_unread` inputs)

Lean: `src/SignLogCapMomentCutClass2752.lean`. It uses `Cuts.timeL`,
`Cuts.cutAt_agree` and `Cuts.cutAt_eq_upto` from `src/SignLogCapMomentNextCut2752.lean`.

## Setting

Fix the sign secret key sk, a message m, the keygen tree computation top, and
the witness functions tree0 and mark0 read through the keygen view:

    tree x = tree0 m (keyView top x),  mark x = mark0 m (keyView top x).

Tables are g : D → BitVec 256, and the sample is x = (m, g). The run is
runAt at fuel L = CYCLE_LIMIT. The ready predicate is LogCap.Ready z (tree x)
(hashOf x) (mark x). z is the entry state, and it is the same for every g.

`Ready` reads the hash only at the seed query seed z (`scanAt_congr`). So the
ready predicate of x is a function of two data: keyView top x and the seed
reply hashOf x (seed z).

## The class

Let T_i(g) be the time of cut i, or L when the run does not reach cut i
(`Cuts.timeL`). T_i(g) ≤ L, because cut times are below L. The class of g at
cut i is

    κ_i(g) = (T_i(g) as Fin (L+1), obsAt T_i(g) g, keyView top (m,g), hashOf (m,g) (seed z)).

obsAt T g reveals g at the queries the sign run calls in its first T steps. κ_i
takes values in a finite type, so `replay_of_unread` can use τ i j := κ_i
directly.

## Determination

If κ_i(g) = κ_i(g'), let T = T_i(g) = T_i(g').

* The runs agree at every time n ≤ T (`runAt_det`).
* The ready predicates agree at every state, because keyView and the seed
  reply agree.
* So by `cutAt_eq_upto`, the two runs have the same cuts 0..i. If run g has
  cut i, the agreement up to its time transfers it. If run g has no cut i, then
  T = L and every cut of either run lies below L, so each transfers back.

Consequences, for g and g' in one class:

* The statuses 0..i agree, so liveAt i agrees (segmentLive reads statuses
  0..i only).
* cutTime i agrees. It is at most T, so cutState i agrees.
* When cut i is live, feeAt i = blocks at cutTime i, which agree.
* fsAt i agrees. It is a choice over a ScanAt proposition whose data (entry,
  tree, seed reply, mark, cut state) all agree; this is why fsAt is chosen
  over the seed reply only.
* scanQuery i = index z h i reads h only at the seed, so it agrees.

These give `hconst`, `hlive` (the length is ScanAt.length), and the per-class
inputs hmark, hfs, hq, hb of `hshared_kind_concrete`, for the class functions
read by `onClass`.

## Invariance under the scan coordinate (`hinv`)

Let q = scanQuery i (m,g) ∈ D, g' = update g q a. Assume three things:

* hunread: q is not called by the sign run of g in its first T_i(g) steps;
* hseed: q ≠ seed z (proved: q = stream z _ i = message z _, and
  `SaltWire.seed_ne`);
* hkey: q is not called by top under hashOf (m,g).

Then hashOf (m,g') agrees with hashOf (m,g) off q. So:

* the sign run calls the same queries up to T_i(g) (`calls_on_calls`), and
  obsAt T_i(g) agrees;
* keyView agrees (the same argument for top);
* the seed reply agrees.

So the runs agree up to T_i(g), and the ready predicates agree. By
`cutAt_eq_upto`, T_i(g') = T_i(g), and κ_i(g') = κ_i(g).

For `hinv` (τ g = c ↔ τ (update g (q₀ c) a) = c), q₀ c is scanQuery read on
the class. The forward direction is the claim above, with q₀ c = scanQuery g.
For the reverse, let g' = update g (q₀ c) a with κ g' = c. Then q₀ c =
scanQuery g' (c is the class of g'). Apply the claim to g' with the value
g (q₀ c): update g' (q₀ c) (g (q₀ c)) = g, so κ g = κ g' = c.

`cut_hinv` is stated only for a class c that has a live witness (a table of
c whose cut i is live at level j). Every table of such a class is live
(`cut_hconst`), so hunread is needed only at live tables. Unrestricted,
hunread is false: for i ≥ 2^64 with no cut i, the scan query repeats an
earlier one (g6r7, SignLogScanUnread2752.md). The three fiber bounds of
`replay_of_unread` use hinv only at classes with a live witness, so
`replay_of_unread`'s hinv premise must be restricted to match.

## Inputs taken as given

* hD: the scan query lies in D.
* hunread: at tables where cut i is live at level j.
* hkey: proved for the concrete keygen tree. `hkey_of_tree`
  (SignLogCapMomentKeyRead2752) reduces it to TreeQuery.Tree top, and
  SignLogCapMomentKeyTree2752 proves that for Top.root Top.scanFull sk and
  Top.cached Top.scanFull sk.
