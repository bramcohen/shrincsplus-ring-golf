# The physical skip fee at a live signer cut (RL-17)

The skip price takes two successor facts about the actual trace: its fee
rises by at most one block and its next live level is either absent or
unchanged. These have distinct machine inputs. The fee bound follows
from an endpoint, even if the endpoint is later than the first eligible
cut. The next-level assertion requires control of earlier ready states.

## One block in the actual skip route

Fix a sample `x`, let `n` be the time of live cut `i,j`, and assume
`kindAt sub sk tree mark i x = .skip`. The `ScanAt` supplied by
`fsAt_scanAt` uses exactly the history used by `kindAt`. Unfold
`kindAt`, `physKind`, `scanReply`, and the selector. A token miss
or excluded place gives `selectPhys ... = none`; a nonexcluded pick
has kind shared or fresh. The physical query and reply are those
used by the machine at this cut.

Apply `CapIssue.dispatch` to that `ScanAt`. Its paid alternative
preserves the original starting state and the same history and
requires `selectPhys ... = some p`. This contradicts the selector
equation. The generic `LogCap.scan` postcondition instead allows a
new existential history inside `Pay`; use `dispatch` so that no
history uniqueness lemma is needed.

Prepend the `call` segment, whose scan query has one block. The
remaining ordinary instructions add zero blocks, including restore
and the guard. The resulting `Cut ... (i+1) j` either supplies
`Ready ... (i+1) j` or gives the rejection PC. In the latter
case append `LogCap.reject`, which adds zero blocks. This gives one
`FixedSegment` with allowance one and open postcondition
`Ready ... (i+1) j`. The guard, scan and terminal costs remain inside
the bound `425 + 3` for ordinary cycles.

Reach this segment inside the actual execution with
`FixedSegment.reach_after`, using `trace_cut_ready` for the open
cut at `n` and `feeAt_live` for its exact fee. Obtain an endpoint
`t = n+k) with at most the old fee plus one block, and either an
unfinished state ready at `(i+1,j)` or a terminal execution. The
endpoint satisfies `n < t`. If `k=0` the run is unfinished by the
old cut, so both old and successor Ready would have to hold at one
state. Their `x25` values are `BitVec.ofNat 64 i` and
`BitVec.ofNat 64 (i+1)`; they differ since live `i < 2^25`.

## Bound the fee at the actual next cut

Use `feeAt_succ_cut` to identify the next trace fee with `Cuts.cut`.
Write `L = CYCLE_LIMIT`.

* If `L ≤ t`, apply `Cuts.fee_le_late`.
* If `t < L` and the endpoint is Ready, it is a candidate for
  cut `i+1` because `n < t` and it is unfinished. Its earliest
  candidate time `m` is at most `t` by `Nat.find_min'`. By
  `status_of_ready`, the selected Ready cut has a live status.
  The fee is exactly the blocks through `m`, hence at most the
  blocks through `t` by monotonicity.
* If `t < L` and the endpoint is terminal, any live successor
  time is strictly before `t` by `runOpen_down`. Its fee is
  bounded by monotonicity. If there is no live successor the fee
  uses the terminal execution at fuel `L`, whose block count
  equals the one at `t` by `runBlocks_stable`.

This proves the following without a global termination premise.

```lean
theorem skip_fee_concrete {D : Finset Query} (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark)
    {i : ℕ} {j : Level} {x : Sample D}
    (live : liveAt SignerLog.sub sk tree mark i x = some j)
    (skip : kindAt SignerLog.sub sk tree mark i x = .skip) :
    feeAt SignerLog.sub sk tree mark (i+1) x ≤
      feeAt SignerLog.sub sk tree mark i x + 1
```

## Next-level witness

In all three endpoint cases, any live next cut has a time in `(n,t]`.
Thus for the next-level result it suffices to exclude an unfinished
`Ready (i+1) (j+1)` at times in this interval before the execution
cap. It suffices further to check only machine states at scan PC
`0x1238`, since all Ready states have that PC, and to prove that
the paid slot there still has value `j`. A state whose paid slot
has value `j` cannot satisfy the Ready predicate at level `j+1`.

The fixed-hash segment alone does not imply this condition. In an
abstract run with three successive unfinished states, let time zero
be Ready at `(0,0)`, time one Ready at `(1,1)`, and time two
Ready at `(1,0)`. Put the fuel cap above time two and charge at
most one block for the whole segment. The endpoint is Ready at
the unchanged level, but the first next cut takes level one.
This example explains the need for an intermediate-state fact in
the active installed branch.

There is already an unconditional result for the inactive successor
case. If `Active (i+1) j` fails, `Active (i+1) (j+1)` also
fails by monotonicity of the guard. Both candidate Ready predicates
are impossible by `Ready.active`, so next live is none. For the
active branch the remaining machine witness concerns earlier scan-PC
states only, across the direct-skip and excluded-history routes.
