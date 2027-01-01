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
| `Ring` (0x69cc) → typed owner return | `SignLogRingPaidSearch2752.paid_search` (paired first seek), then `ComparedSearch.left.prefixRun` as the physical result, not `.prepared`, which types the normalized side | a strengthened reachable Ring carried from the paying trace: Paying, the decoded 310-step run, the salt limbs and the actual HT selections. `AtRing` with `Tables` is too weak, and `Ordered.run` needs `Wins` and has no failure exit. Owner failure exits (0x8ce8 log, 0x136c) go to `Cut'` or reject |
| typed return → HALT 0x74bc | `dispatch`, `selected`, `OwnerCodec.assembled`, `PackValid.body`, `PackTail.transfer`, owner `transport`, `packed` | `TypedSig.halt` (done), which keeps memory: `Holds`, the `assembled` bytes and `Encoded.wire` |

## Producer facts to carry (SignLogS11Fields2752)

* Salt (field 0). `SignMenuRoute2752.Fields` covers only 4320..4376,
  5120..5167 and 0x1900, so it does not carry the salt. Carry the two nonce
  limbs 0x70000 and 0x70008 separately: from `Stores.to_attached'` via
  `SameSalt`, `SignHeadStages.HeadFrame.salt` and `Handed.salt` through the
  paid stages. The pad 0x70010 stays zero by `Ring.extra` with `Carry.pads`
  (`HeadTrail.pads`). Correction from worker 2.
* Selected links and occurrences: carry `p`, `decoded`, `Saved.extra` and
  `Request` / `Following` unchanged from the paying state. Keep the
  `Handoff` pairs P_l and decoded words D_l of each tag-1 report, rather than
  only `Following`.
* Carry: `Tables` and `ScanAt` carry from the paying state, as in
  `counted_exit`.
* Cut provenance: `Cut'` comes from the same `ScanAt` at (i, j). The no-cut
  hypothesis is used once, at the end.

## Owner terminal (worker 2, SignLogInstalledGridOwner2752 on bramcohen/w2-installed-grid)

The owner row is not a reuse. The physical part classifies the given finite
`Arrived` trace from the ring. It does not assume a winning list.

* O1, strengthened paid boundary. Keep Pay's `ScanAt`, `selectPhys`,
  `Paying`, the 310-step decode, the pick, and the actual HT3 and lower
  handoffs with their selected path and reveal data. The salt limbs at
  0x70000 and 0x70008 come from `Stores.to_attached'` and `SameSalt`, carried
  through each body and handoff (`HeadFrame.salt`, `Handed.salt`), starting
  after the nonce stores. With the pad this is `SaltWords` at 0x69cc. It is
  carried beside each Report; it does not follow by projecting Report.
* O2. `SignLogRingPaidSearch2752.paid_search` from that evidence; take
  `ComparedSearch.left.prefixRun`.
* O3, physical search induction over the given trace. Invariant: occupied
  prefixes, suspended cursors, bank heads, saved root and ports including x27
  (`EntryTree` leaf and join). On a root match, `Trees.selection` gives
  Selection, then Ready at the routed pc. `Ready.total`: status 4 returns zero
  within 12257 steps; 0 or 1 by `Ready.ordinary` and `Done.exit` within 12265.
  A resume debits one credit and applies induction to the shorter trace.
* O4. Failure exits (last credit, veto, patched refusal, failed search) go
  through the owner log at 0x8ce8 or reject at 0x136c, and then to the next
  Ready (contradicts no-cut) or reject (contradicts success).
* O5. `Done.select`: `HeadTrail.sources` with Inputs, `AttachedEntry`,
  `Earlier` (`earlier_of_copy`, with the HT reveal marks 69..133) and the
  Opening give `SourceBounds.ranges`. Then `SavedSlots.typed`
  (SignLogOwnerStored2752) gives Typed at the physical return. Keep the head
  equations: they identify field 0 and the selected occurrences.
  `Omitted` / `Prepared.buffers.empty` is false here and is used only on the
  isolated side.

## Method

Peel known prefixes off the front of the given `Arrived u h t` with `Halt t`.
A `Steps` or stopped `Prefix` from u to v gives `Arrived v h t`, since t is an
endpoint and cannot lie strictly before v. At each branch, split on the actual
condition. A rejecting continuation contradicts the success; reaching the
next Ready contradicts no-cut. This replaces the Path-to-(T or Cut') shape
above; `halt_post` stays for the last step, t = T.

## Order

1. Peel lemmas (Steps, Prefix, hash) on `Arrived`, and the HT layers
   (`SignLogCapIssueLayer2752`, drafted).
2. O1: the strengthened boundary with the salt limbs through HT3 and the
   lower layers. Mechanical but long.
3. O2, O4, O5, then the pack (`TypedSig.halt`) and `halt_post`.
4. O3, the search induction: the largest new piece.
5. Worker 2's candidate composition for the verifier half.

## Seek invariant J (draft statement for review)

Done in Lean so far: `owner_search` (SignLogCapIssueOwnerLoop2752) and
`callback_exits` (SignLogCapIssueCallback2752), with J abstract. The existing
FirstPass Lean (Point, Checkpoint, Arrival, ChildSteps) takes its data
invariant X : OwnerData as a parameter. No module defines X concretely, so J's
data part is new. Proposed shape, using the trace spec's B and the ChildInsert
note's X(k,s,m) without the potential m (the bounded induction needs none):

    J x := OwnerFrame z tree h mark fs i j p x ∧ B x ∧
      ∃ k, k < 24500 ∧ Point l p c a sa k x ∧ Seek k x

    Seek k x :=
      Ports x ∧          -- ChildInsert "Interface": x27 = 131, (x5,x10,x11,x12) =
                         -- (0,0x2000,64,0x2040), words 0x2008 and 0x100008 = word 4320
      Installed x ∧      -- static frame fields LIMIT, LEFT, PARENT, MOD, HEADER or tip
                         -- number, per the (H, depth) capacity and modulus table
      Suspended x ∧      -- per nonroot frame: occupied first-run prefix with END,
                         -- STEP and CUR, the pending supplier stack and earlier-partner
                         -- positions ("Suspension invariant")
      Banks k x ∧        -- depth one: planted lists at ceil(k/2), floor(k/2); head and
                         -- next chain per tag ("Storage and the tip case")
      Cache x ∧          -- each nonzero flag at +56 certifies its chain at h
      Trees x ∧          -- EntryTree at each committed record, Allocated P, child
                         -- occurrences with tag equation and payload; for a tip the
                         -- menu requests, nonce and chain values
      Twins x            -- the actual twin flags

Open points: (1) Suspended refers to the successful lists R of "Which lists are
being executed". The trace spec rules out Good, so in the bounded statement
Suspended must name the actual stored records rather than R. (2) Each component
needs a move lemma across the seek steps and across Done and Resume. Each
component is a new definition, so the statements need a strong-model author.
