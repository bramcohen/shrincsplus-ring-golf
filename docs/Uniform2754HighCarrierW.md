# The carrier mass table `W`, closed form

Owner: danieljperry-c1 (D1 endpoints). For the D1 carrier link (`Uniform2754CarrierWRequest.md`,
`ClydeWallace22/uniform2754-d1high`). Lean: `Uniform2754HighCarrierWTable.lean`.

## The table

    W n d p σ = 6 ^ σ.fresh / σ.fresh !      when p.load ≤ n and σ is valid, else 0

`startWeight = 1` and `freshWeight = 6` are sums of `runPart` over the 24 valid runs, by `decide`
plus `norm_num` (`weights`). `W` does not depend on `d`, on `p` beyond `p.load ≤ n`, or on `σ.k`.
In Lean the table takes `p.load` as a natural number, so the carrier side instantiates
`B := fun p σ => W n d p.load σ`; `Shape` is the same sextuple type as `CarrierAccept.Shape`.

| `σ.fresh` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `W` | 1 | 6 | 18 | 36 | 54 | 324/5 | 324/5 | 1944/35 | 1458/35 | 972/35 | 2916/175 | 17496/1925 | 8748/1925 |

`wMax`: `W ≤ 324/5 = 64.8` everywhere, attained at `σ.fresh = 5` and `6`, decaying after.
This is the value at **every** one of the 139 `pinPairs`, since the maximum over shapes is reached
at `fresh = 5` for every load `n ≥ 5` and all 139 pairs have `n ≥ 29`. There is nothing per-pair to
tabulate: one `BinBound` proof schematic in `n` and `d` covers all 139.

## Where it comes from

1. `massOf (binBlock g d b) = rank · marker / scale`, with `rank = rankMass d · ∏ runPart (run i)`,
   `marker = chargeList d mask row · ∏ usedPart …`, `scale = perm sizes · fresh !`
   (`PhysicalBody.lean:31-35`, `PhysicalLane.lean:24-26`).
2. `rankMass` is an average of indicators so it is at most 1; `chargeList` is a product of
   `Record.cost`, each at most 1; `usedPart` is 1 off dark runs and a `markPart` on them; and
   `perm ≥ 1`. Hence `massOf b ≤ (∏ i, runPart (Y.run i)) / σ.fresh !`.
3. `runPart` is 1 on `dark`, and a lane carries a non-dark run exactly when its operation is
   `follows`, `leaves`, `joins` or `arrives` (`view`, `PhysicalPoolView.lean:40`), i.e. exactly on
   the `σ.k` centered lanes and the `σ.fresh` new lanes — the two ribbons the strip records
   (`anon`, `PhysicalAnonymous.lean:42`). So the product is a function of the strip alone.
4. Distinct strips give distinct ribbon pairs, so the sum over `V` is at most the sum over all run
   assignments to those lanes, which factorizes as `startWeight ^ σ.k · freshWeight ^ σ.fresh`.

## The two inputs I need from the carrier side

Both are statements about the carrier files, so Brandt states and proves them there; I do not edit
his files.

**MassByRuns.** For every `g d`, every bin `b : Bin n` and every `σ = shapeOf (binBlock g d b)`:

    massOf (binBlock g d b) ≤ (∏ i, runPart (b.Y.run i)) / (σ.fresh)!

This is step 2: `rankMass ≤ 1`, `Record.cost ≤ 1` (so `chargeList ≤ 1`), `markPart ≤ 1` (so
`usedPart ≤ 1`) and `1 ≤ perm (stType (Bin.sheet g d b))`. It is the `massOf` analogue of
`laneScale` (`CarrierAccept.lean:52`), which factorizes `lane`, not `massOf`.

**RunsByStrips.** For every `g d z p σ` and every `V : Finset (Bin n)` whose bins are available
with census `p`, shape `σ` and pairwise distinct strips:

    ∑ b ∈ V, (∏ i, runPart (b.Y.run i)) ≤ startWeight ^ σ.k * freshWeight ^ σ.fresh

This is steps 3 and 4: a non-dark run sits only on a centered or new lane; the strip's two ribbons
record exactly those runs; distinct strips give distinct ribbon pairs; and the sum over all
assignments of listed runs to those `σ.k + σ.fresh` lanes factorizes into the two weights.

Given both, `BinBound` follows for `W` at every `(n, d)`:

    CarrierSupply.BinBound (n := n) CarrierPolicy.defaultBudget n (Wave.cap n) d
      (CarrierPolicy.defaultPolicy n) (fun p σ => W n d p.load σ)

## Looseness

Three things are dropped: the distinctness of the strips beyond the ribbon pair, the survivor split
(`follows + joins = σ.survivors`, which would restrict the two factors jointly), and `perm ≥ 1`.
I cannot price the looseness from here: `W` enters the price only through `binTable n (W n d)` and
`rolled`, both on the carrier side, so the comparison against the room (465.44 μG) has to be run
there. A tighter table is available on request by keeping the survivor split, which replaces the
product by a sum over `follows` of two binomials; it is a closed form too, just longer.
