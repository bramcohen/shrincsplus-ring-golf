# Audit batch 3: two worker 17 notes and one worker 18 note at 2,752

Auditor: independent reviewer. Read-only audit, no build. Each note was compared
with the Lean on its own branch. A text scan of `src/SignLogUpper*.lean` at
517286116b and `src/ReaderWriter*.lean` at 241328509f finds no `sorry`,
`axiom`, `admit` or `native_decide`. I cannot run `#print axioms`.

| Note | Note commit | Branch and tip used for Lean |
|---|---|---|
| SignLogUpperFront2752.md | 1bf384587a | bramcohen/astra-w17-capped-rows, 517286116b |
| SignLogUpperScan2752.md | 800ac8b74b | bramcohen/astra-w17-capped-rows, 517286116b |
| R9aWriter2752.md | 1111f04137 | bramcohen/astra-w18-r9a, 241328509f |

Neither branch is on main (merge base with main 21705341fc).

## 1. SignLogUpperFront2752.md

Definitions. `Line`, `Line.limit`, `Line.past`, `Line.row`,
`Line.allPairs` and `Front` in SignLogUpperFront2752.lean lines 10-21 are
character for character the block in the note. `stopStep xs ys =
min (2 * xs.length) (2 * ys.length + 1)` (SignLogCapNondraw2752 line 64).
`disc`, `newp`, `disc_prefix` are opened from `ShrincsGolfCandidate.Match`.

Three operations. Each sentence has a theorem.
- First operation: `Front.next` (line 27) gives `t < q.limit` from an
  empty rest and `n < allPairs.length`; `Front.draw` (35) gives the two
  length facts. I checked them against `stopStep` by hand: at t = 2j,
  `2j < 2|left|` and `2j < 2|right| + 1` give `j < |left|`, `j ≤ |right|`;
  at t = 2j+1 they give `j+1 ≤ |left|`, `j < |right|`. These are the note's
  claims, with no equal-length assumption.
- Second operation: `Front.charge` (43) replaces t by t+1 and the empty
  rest by `q.row t` with the same used list.
- Third operation: `Front.hit` (50) gives `Front q (n+1) t rest` and
  `allPairs[n]? = some e`; `Front.record` (59) gives the element of
  `(allPairs.take cap).map f` under `n < cap`; `Demand`, `Demand.need`,
  `Demand.emit` (64-88) are the root prefix demand and its head/tail split.

All premises are stated. Not vacuous: `Front.zero` (25) inhabits the
relation, and the hypotheses of the other lemmas are met by any line with
at least one match.

Placement on the logical heap. This section is prose with no displayed
statement. The names it cites exist: `Shape.path`, `Shape.drawn`,
`Shape.partner` are fields of `Shape` (SignLogHeapShape2752 lines 73-80),
and they say what the note uses (zero CUR on the active ancestor path,
supplier length = STEP/2 plus one when made, partner length = STEP/2 +
STEP mod 2). `newp_even_eq` and `newp_odd_eq` are SignLogCapDescendant2752
lines 500 and 509. The strict-demand invariant and the claim that a hit
changes the count at exactly one node have no statement in this file. The
branch has later files (SignLogUpperRow2752, Walk, Chain, Root, RootStep)
that presumably carry them; I did not compare those.

Verdict: the formal part matches its Lean exactly and follows; the
placement section is a plan.

## 2. SignLogUpperScan2752.md

Definitions. `shade`, `color`, `Shows` (values, tags), `picks`, `slot`,
`valOf` in SignLogUpperScan2752.lean lines 12 and 41-47 match the note.
`valOf` carries the proof that the value is below 2^128.

Filter equation. `Shows.filter` (65-76) is the stated identity: mapping
`valOf ∘ slot` over the picked indices equals the stable filter of xs by
colour. Its proof is the note's argument (`slots_range`, commute filter
with map, `tags` on each index in range). Follows.

Scan split. `picks_miss` (25) and `picks_hit` (28-39) are the two cases:
`firstHit` none gives the empty list; `firstHit` some i over length
`n - c` gives `(c+i) :: picks p (c+i+1) (n-(c+i+1))`. `firstHit`,
`firstHit_none`, `firstHit_some` are SignLogHeapRowDet2752 lines 225-255.
Matches, including the length identity the note states.

Located but not compared in detail: `curIdx_eq` (SignLogHeapRuleRow2752
line 455), `tagged_eq` and `tagIdx` (SignLogHeapRuleAppend2752 lines
51-54), `linkAfter_split` (SignLogHeapRootDet2752 line 62), `pair_value`
(SignLogUpperValues2752 line 50, value of a pair record equals
`OwnerModel.labelDec v`), `rootRest` (SignLogHeapRootDet2752).

Not in this Lean file: the even/odd paragraph (which list shows which
prefix), the remark that cast equality of colours is equivalent to
`shade = b` for `b < m ≤ 128`, and the whole insertion paragraph (parent
modulus one at every tip by the three schedules including HT1 at 992 to
1023, the Nodup argument against a twin, the bucket bound below 256, and
preservation of both Shows clauses under the three kinds of insertion).
SignLogUpperInsert2752.lean and SignLogUpperBucket2752.lean exist on the
branch; I did not compare them. These are claims of the note without a
displayed statement, so "every premise is stated" cannot be confirmed for
them.

Not vacuous: `Shows m [] []` holds, and the tag clause is met by any
record list whose tags were written from the values.

Verdict: the three stated facts (filter, miss, hit) match Lean and
follow; the insertion paragraph is unaudited prose.

## 3. R9aWriter2752.md

The note at 1111f04137 has 390 lines. The same file at the branch tip has
476 lines after two later commits. I audited 1111f04137 as asked and
compared it with the ten ReaderWriter files added on the branch since
73bd655a6.

Pins. 73bd655a6, a7dbb8760 and a34a36085 are all ancestors of the tip.
`gridBounds_of_gates_pop` is ReaderPopulation2752 line 294.
`successful_sign_calls_of_boot` is SignCallFloor2752 line 53 and
`physicalBootGoal` is SignLogBootComplete2752 line 20, a theorem
(`bootOfBatch installedBatchInsertion`), not a hypothesis.

### 3.1 One honest execution

- `covered` (ReaderWriterFloor2752 line 22): agreement of two hashes on
  the query list gives equal evaluation and equal query lists. Matches the
  induction in the note.
- `honest_outputs` (36): from the cover and `¬ failed`, for every m a key
  and a signature exist. Matches the two displayed equations.
- `capped_floor` (72): `3217187 ≤ calls h (sign (sk,m))` from `BootGoal`,
  the cover and `¬ failed`. This is the floor used below.
- `trace`, `expand`, `issues`, `count_pad`, `real_prefix`
  (ReaderWriterTrace2752 lines 16-86): the padded event list is `expand`,
  `count_pad` gives `length + saved * issues ≤ cost` from `B+1+saved ≤
  calls` at every message, and `real_prefix` gives the reverse history at
  step i. `counted` (Floor 50-61) assembles them: with keygen floor 380724
  and sign floor 3217187, `w.1 = true`, `w.2.2 = expand ..` and `length +
  102178 * issues ≤ Q-6`.
- Arithmetic: 3115008 + 1 + 102178 = 3217187. Checked.

Matches and follows. Relevance to my batch 2 finding: `PaidIssues` in
ReaderWinningWalk needed a floor of 3,115,009 calls per reached sign with
no owner. Here the floor 3,217,187 is proved for the submitted signer on
Keep (all signs succeed by `¬ failed`), through `physicalBootGoal`. So
that premise has an owner on this branch. It is proved for
`SignerLog.sub`, with `SignerLog.sub_eq` asserted in the note as rfl; I
did not check that identity.

One difference: the note's display has `≤ v.2.1` (the raw cost) and the
Lean `counted` concludes `≤ Q-6`. Both are in the files (`count_pad` and
`counted`); the note states the first and derives the second in prose.

### 3.2 Structural room and the launch

`pad_room` (ReaderWriterPad2752 line 99) is the displayed statement for an
arbitrary service and arbitrary u, proved through `At.room` (68) with the
strengthening `j + B ≤ i`, exactly as described. `Trial.Keep`, `Clear`,
`Agree`, `Fits`, `place`, `Active`, `AtPlace`, `First`, `I`
(ReaderWriterLaunch2752 lines 50-88) match the note's definitions,
including `N = Q-6`, the tree `pad starQuery 3115008 raw` and `place` read
from the returned buffer's own salt. `fits` (90), `hIL` (95) and `unique`
(105, equal index and equal place) are the three claims. Matches and
follows. Not vacuous: `Active` is a universal statement over the command
at i, so `¬ Active i` together with `AtPlace i a` is consistent.

### 3.3 Retaining the missing scan facts

- `dispatch_exact` (ReaderWriterRoute2752 line 25) is the displayed
  strengthening. The Lean none-branch is `Cut (ScanAt ..) (i+1) j t`, and
  `Cut ready i j t = ready i j t ∨ (¬ Active i j ∧ t.pc = 0x136c)`
  (SignLogCapTermination2752 line 35). The note's display omits the
  `¬ Active i j` conjunct, so Lean is slightly stronger.
- `failure_reaches_exact` and `Back.zero_reaches_exact` (80, 101) keep
  `(p, failedStage r) :: fs` through the write, as the note asks.
- `Plan.Past` (ReaderWriterMiss2752 lines 67-70) is the three-line
  invariant (length, source, missed); `start`, `Past.skip`, `Past.retry`,
  `Past.winner` (72-124) are the induction steps; `follow_scan` and
  `from_start` (ReaderWriterScan2752 74, 100) run the induction on
  `i + fuel = 2^25`.
Matches.

### 3.4 Why paid excludes at its address

This is where note and Lean differ in status. In Lean, exclusion is the
field `Plan.excludes` (Miss line 25). It is discharged by `Replay.plan`
(ReaderWriterReplay2752 line 85) from three hypotheses:
1. `rf : ReplayFacts s visit S C R` (SignRowsReplay2752 line 180, the
   image facts ok3, ok2, ok1, carry3, carry2 and so on);
2. `owner : Owner S h retained` (Replay lines 28-31): at a retained place,
   if two visits both pass the three upper stages and one has an owner
   result, so does the other;
3. `positive`: every retained place has some successful visit.
`Replay.conflict` (50) derives the contradiction from these. The note
argues the owner stage in prose (deep bank at the genuine index, Q rebase,
UniqueM, cache hit or miss). That argument is exactly the hypothesis
`Owner`, which no file on the branch proves; the later commit message
"Isolate the owner presence comparison needed after same-table upper
replay" says the same. So the exclusion claim is proved relative to
`ReplayFacts`, `Owner` and `positive`, not outright. The note's opening
paragraph does list the producer facts of H1s, W8 and B as dependencies,
so the premise is declared, but the section reads as a proof.

### 3.5 Indexed invocation invariant

Arithmetic checked: 41 + 21·42 = 923, 21·53 = 1113, 22·42 = 924;
412·923 = 380276; 412·512·1113 = 234780672; 412·512·992·924 =
193352957952; 412·512·1024·512·1113 = 123092688961536; total
123286277080436. The per-leaf counts agree with `widthL` (54 on even
layers, 42 at the first HT3 column, 43 otherwise, one less per column)
and the column counts 22, 21, 22, 21. `idxL`, `offL_succ`, `cls_step` are
in Uniform2752ReaderPlaceLayers (lines 66, 72, 149). The two displayed
conclusions (the classified list entry at `a.num` and `h (packet r w a) =
w a.num`) are not theorems in the ReaderWriter files; they rest on
ReaderIndexedPackets2752.md. Not located as Lean on this branch.

### 3.6 From a retained winner to lastWriter

`Trial.lastWriter` (ReaderWriterActive2752 line 132) and `split` (144) are
Lean theorems, but both take `inputs : w.Inputs b`. `Inputs` (128) asks
for `Prepared` at every agreeing sign command, and `Prepared` (96-104)
asks, for the actual halting run, for a `Plan` with the right mark and
words, the cell equations `b.H (d.line (r m) i, m) = a.scan.cell i` for
all `i < 2^25`, the kept-implies-retained clause, and `Payments` with
output `Offered`. `Offered` (87-94) contains the conclusion `∃ v, payload
.. = some (pack v) ∧ VerifierRelease.Fields v (f.ok.head.attach path)` for
every Tail path. So the whole last section of the note (the 46 mate
equations, offsets 48, 69, 91, 112 with lengths 21, 22, 21, 22, lastTip
at 133, leaf nonces at 134 to 137, ring nonce at 138, top and leaves at
139 to 143, and the path cursor induction) is the content of the
hypothesis `Inputs`, not of a proved theorem. `reply` (106) and
`lastWriter` then follow from it by `Winner.lookup` and `same_bytes`, as
the note's final paragraph says.

Consistency checks on that section: the offsets and lengths give fields
48 to 133 with 133 split off, so 85 upper marks, matching `Fields.upper`
and `lastTip`; the path cursors 180, 173+b, 165+b, 156+a+b, 148+a+b, 144
consume 7−b, 8, 9−a, 8 and 4+a+b positions, total 36; the HT2, HT1, HT0
counts agree with `count` in SignPathCursor (8, 9 − k mod 2, 8). The HT3
and owner counts were not checked against a definition.

`PanelData` (36-44) adds `room : 2^25 ≤ d.T`, the line equation and the
service sign equation as fields, and `frame` (64) is the frame identity
below 2^25. These match "the index is below 2^25 and d.T".

### 3.7 Verdict for R9aWriter

Sections 3.1 to 3.3 match Lean and follow, with all premises stated. The
five R9a projections are proved in Lean relative to three inputs that the
note presents partly as argument: `Inputs` (which contains the Fields
equality at every offered Tail), and for exclusion `ReplayFacts`, `Owner`
and `positive`. No premise is unsatisfiable on its face and none assumes
the conclusion of the lemma it feeds, but `Offered` does assume the
service-side Fields equality that the last section of the note sets out
to derive, so that section is not yet discharged by Lean. The indexed
invariant of 3.5 is doc only on this branch.

## Summary

| Note | Stated lemmas match Lean | Unstated or undischarged premise | Vacuous premise |
|---|---|---|---|
| SignLogUpperFront | yes (8 theorems) | placement section has no statement | none |
| SignLogUpperScan | yes (filter, miss, hit) | insertion paragraph has no statement here | none |
| R9aWriter | yes for floor, pad, launch, scan | `Owner`, `ReplayFacts`, `positive` for exclusion; `Inputs` for lastWriter; indexed invariant doc only | none |

## Not checked

Any build. The later SignLogUpper files (Row, Walk, Chain, Root, Insert,
Bucket) against the prose sections of the two worker 17 notes. In
R9aWriter: `SignerLog.sub_eq`; the R7, R8, H1s, W8 and B inputs; the
within and LIFETIME claim; the peel lemmas (`Arrived.peel`, `peel_hash`,
`layer_next`, `caller_four`, `caller_zero`, `lower_back`); `nonce_index`
and the message-cell law; the ServiceRule closure argument; the HT3 and
owner path counts; the 476-line revision of the note at the branch tip.
