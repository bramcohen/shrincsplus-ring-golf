# Return witness shared by stopped cover and issuance at 2,752 bytes

Fix `sk`, `m`, and `h` for the approved `SignerLog.sub`. Let `z` be its
signing initial state and let `p` satisfy `evalWithAnswerFn h (root scanFull
sk) = some p`. Both the stopped-cover proof and the issuance proof need
`BootProof.Returned sk m h p t` for the actual first HT3 return `t`.

## Preserve the evidence already produced by the trace

`top_call_trace_with_boot` already obtains `out.toExit.success front picked`.
In its successful arm, keep the resulting `chosenPair t = p` and the
`BootSpan z t` produced by `BootProof.top_of_front`. The current theorem
uses both to prove the singleton seed trace and then discards them. A
common theorem can expose this success tuple on the same `t`:

```lean
∀ p, evalWithAnswerFn h (topTree sk) = some p →
  t.getReg .x10 ≠ 0 ∧ Signer.Scan.chosenPair t = p ∧ BootSpan z t ∧
    ∃ u k, TracePrefix h topCut (t.setPC 0x1018) u k [SaltWire.seed z]
```

Keep the existing stopped state equality, ordered query equality,
`Path h topCut` witness, miss register equality, and `PackedTopBack` on
that same `t`. The old theorem follows by dropping the two new success
fields, so its consumers need no change. The new tuple uses the original
path and `from_choice` proof.

## Obtain the exact return budget on that path

The existing coarse `walk_fuel` statement is false. At join 2 the
capacities of frame 2 and its two children are 7,183, 1,492 and 1,492.
The `joinSteps 2` term `1492 * (1492 + 1) * (28 * 7183 + 74)` alone is
448,179,812,088. It occurs inside `budget 822`, and already exceeds
`CYCLE_LIMIT = 2^36 = 68,719,476,736`. It is an allowance for the shape
of that proof, so the calculation does not assert this many steps on an
actual run.

`Returned` requires `n ≤ 4416094483`, where `n` is the length of
the ordered top trace. Reuse the independent priced first-return prefix
from `BootProof.pricedReturn`. This gives a return `v`, a length `k` with
`k ≤ 4118992405`, and, via `dualTrace`, a prefix to `v` stopping at
`returnedPC`. The actual path to `t` has the same start and oracle and
gives a prefix stopping at `returnedPC` by `returnPrefix`.

Run both prefixes to completion with fuel `n+k`. Each endpoint has PC
`0x1010`. The two `Prefix.finish` equalities compare the same deterministic
evaluation. Project its length to obtain `n=k`. This is the fuel comparison
already used in `SignLogHT3SelectedTop2752.selectedTop`. The equality of
endpoint states is also available, though the construction below keeps
the original endpoint `t`. The virtual comparison fuel `n+k` is legal
for `Prefix.finish` independently of the venue fuel. After deriving
`n=k`, apply `Prefix.finish` again at `CYCLE_LIMIT` on the original
trace, now using the true bound. Export the sharper length in the shared
witness so the `Returned` constructor can project it without comparing
the paths a second time. The new price-side import for `pricedReturn`
has a separate footprint to measure.

At a successful root use the exposed tuple for hit, identity and span.
Specialize the `PackedTopBack` marked branch at `p` to obtain its
`TopBack`. The `Path` supplies `observed` and `trace` for `topCut`, which
unfolds to the same two PC cases as `SignerLog.Scan.CapBootRange.either`.
Unfolding `topTree` identifies the ordered queries with `root scanFull sk`.
`Returned.of_top_back` now provides the required witness at `t`, using the
derived length bound and `root_calls_common` for the listed calls.

## Consumers

- Given this witness for every actual root pair and the banked stopped
  implication, build `CapActualCover SignerLog.sub visit sk m` by
  `CapActualCover.ofStopped`. The implication uses `initialKept` and the
  same installed signing run as described in `AltStoppedTopCall2752`.
- For issuance, keep the real `Issued.Signing` predicate, 15 paid slots,
  and fuel `2^25`. In the successful root arm, use `pair_key` on the
  original keygen proof to identify the packet key, then apply the
  banked issuance proof to the very same `Returned` and root pair.
  The miss arm still needs its exact zero-flag prefix and issuance
  path. A zero register at the first return is only an input to that
  path. The existing `outerMiss` construction additionally gives the
  path and terminal result.

No interchange of `SignerLog.sub` and a different capped image is
needed. The certificate remains on `images2752` by `sub_eq`. Constructing
the later successful owner `SelectedAt` and the independent empty-mask
Reader inequality remain separate obligations.
