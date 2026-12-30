# S11 successful trace on the capped image (route C)

Scoping note for the salt half of `Result` in
[SignLogCapIssueHalt2752](SignLogCapIssueHalt2752.md), with the producer
requirements of [SignLogS11Fields2752](SignLogS11Fields2752.md) on
bramcohen/w2-s11-fields. The verifier half is worker 2's math and comes later.

## Why a new trace

The paid rows (`Rows`, `CountedSupply`, `owner_row`) are FixedSegment
certificates. Their closed case is a `Segment`, and `Segment.stop` accepts any
ECALL that is not a valid HASH, including a successful halt. So they do not
exclude a success before the pack call, and `FinalOutput` cannot be read off
them. An `Issued.Path` with reject allowed can: its `stop` constructor requires
a non-success exit. A stopped `Prefix` cannot pass a mode-one ECALL either.
Route C rebuilds only the successful case as such a chain, from the stopped
prefixes and `Steps` that the rows were built from. No landed certificate
changes.

## Shape

1. From the paying state u, build
   `Issued.Path h im True (fun v => v = T ∨ Cut' v) u`. T is the HALT at
   0x74bc after the pack call. `Cut'` is the next Ready at the incremented
   counters.
2. `halt_post` (SignLogCapIssueUnique2752, done) applies it to the given
   `Arrived u h t` with `Halt t`. It gives `t = T`, since a Ready state is at
   0x1238, not an ECALL, or since the no-cut hypothesis excludes it.
3. `TypedSig.halt` (SignLogCapIssueTyped2752, done pending its check) gives
   `readOutput T = Wire.pack sig` from the typed owner return. The salt is
   then field 0, by `Wire.pack_salt` and `salt_of_field`.

## Handoffs

| From → to | Reuse | New |
|---|---|---|
| Paying u (0x13c0) → decode → HT3 walk → `Request .ht2` | `launch_with_decode`, `ht3_run` (Steps) | none: `Path.steps` |
| `Request l` → `Report l` | `Offers.request_steps` / `ResultAt`: `Span.path` holds `Prefix image h (stop l) s t n`; `arrived_prefix` | an accessor from `AfterBuilder` keeping `Span.path`, since `CountedSupply` drops it |
| `Report l`, tag 1 → `Following` (`Request l'` or `Ring`) | `PathWindow.report` (Steps, Handoff) | none |
| `Report l`, tag 0 or 4 → retry or reject | `caller_zero`, `caller_four`, `refusal` as in `Returned.path` | bind into the `Cut'` disjunct |
| `Ring` (0x69cc) → typed owner return | SignLogOwnerFirstPass2752: `Prefix image h ownerStop s t k ∧ Typed t` | discharge its premises from `AtRing` and `Tables`; owner failure exits (0x8ce8 log, 0x136c) go to `Cut'` or reject |
| typed return → HALT 0x74bc | `dispatch`, `selected`, `OwnerCodec.assembled`, `PackValid.body`, `PackTail.transfer`, owner `transport`, `packed` | `TypedSig.halt` (done), which keeps memory: `Holds`, the `assembled` bytes and `Encoded.wire` |

## Producer facts to carry (SignLogS11Fields2752)

* Salt (field 0): the triple at 0x70000 equals the live nonce at the
  decoded state. `Saved.fields` keeps the Fields region equal to `decoded`
  through HT2, HT1, HT0 to `Ring`. Through the owner run a frame is new:
  `SaltWords.seek` with the `RingRows.InputStorage` saves of the owner passes.
* Selected links and occurrences: carry `p`, `decoded`, `Saved.extra` and
  `Request` / `Following` unchanged from the paying state. Keep the
  `Handoff` pairs P_l and decoded words D_l of each tag-1 report, rather than
  only `Following`.
* Carry: `Tables` and `ScanAt` carry from the paying state, as in
  `counted_exit`.
* Cut provenance: `Cut'` comes from the same `ScanAt` at (i, j). The no-cut
  hypothesis is used once, at the end.

## Order

1. The accessor for `Span.path`, and the HT rows as Paths. Mechanical.
2. Owner: `AtRing` → FirstPass premises. Size unknown until its premises are
   read; this is the largest unknown.
3. Assembly and `halt_post`, then the salt equality.
4. Worker 2's candidate composition for the verifier half.
