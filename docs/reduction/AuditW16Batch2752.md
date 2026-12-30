# Audit of five worker 16 paper notes at 2,752

Auditor: independent reviewer. Read-only audit, no build. Statements were read
as text and every cited Lean name was located by search. Main at the time
of the audit: 070f0b3a2d.

Notes audited

| Note | Commit | Branch |
|---|---|---|
| ReaderInstalledHistory2752.md | 18c8342737 | bramcohen/astra-w16-installed-proofs |
| SignLogActualSiblings2752.md | 6256ddad7d | bramcohen/astra-w16-installed-proofs |
| SignLogLinkedCuts2752.md | f7eb24ca73 | bramcohen/astra-w16-actual |
| SignLogProducerJoin2752.md | ffd3f5f083 | bramcohen/astra-w16-actual |
| ReaderPassingExit2752.md | bcaa27ef43 | bramcohen/astra-w16-r9-release |

## 0. Where the cited Lean lives

All five notes sit on branches whose only changes over main (merge base
f27b3e579a) are docs. The Lean they cite is not on those branches and not
on main. It is at 4075861af, which exists in the repository but is not an
ancestor of main or of any of the five note commits. In particular
ReaderVerifierRelease2752.lean, ReaderReleaseTrace2752.lean,
ReaderReleaseRows2752.lean, the SignLogA5 files, SignLogSelectedCuts2752.lean
and SignLogSelectedWitness2752.lean are absent from main and from the note
branches. Only ReaderInstalledHistory and SignLogLinkedProducer state the
4075861af pin. Everything below that says "located" means located at
4075861af unless main is named. Files that are also on main and identical
there: Alias29ColumnSync, Alias29ColumnEagerInv, Uniform2752DescentPrefix,
Uniform2752DescentCover.

## 1. ReaderInstalledHistory2752.md

Lemma `issued`. Follows from the cited definitions.
`historyCore` and `update` are ReaderReleaseTrace2752 lines 47-57, with an
issue event mapped to `askSign d r T n c`. `askSign_ok` (Alias29ColumnSync
lines 35-38) gives `(esignLookup T m (etouch d m r T c)).1 = opening d r T m`.
`etouch_props` (Alias29ColumnEagerInv lines 325-328) gives the invariant and
`mst m ≠ .untouched`, which are exactly the two premises of
`esignLookup_props` (lines 528-534), whose last conjunct gives
`g ∈ (esignLookup V m c).2.sd`. The tail case uses `later` (Trace line 59)
and `Grow.sd` (EagerInv line 319). Every premise is stated, and the
hypotheses are satisfiable (any history containing an issue of a message
with a present opening). Not vacuous.

Set J and transport. `gathered P xs j` is Uniform2754FinalPEvent lines 20-21
and matches the definition of J. `historyCore` puts the newest event at the
head, so "es is a suffix of endHistory" is the right direction. `mem_mono`
(Uniform2752DescentPrefix lines 27-29) takes `sub : ∀ h, ∃ l, b l = a h`,
which the inclusion map supplies. Follows.

Channel paragraph. `annotate` and `unpack_record` are Uniform2752ReaderEmpty
lines 29-34 and state what the note uses. The claim about four padding
entries and unframed dummy reads was not checked against a source.

Saturation paragraph. `InC.mate`, `InC.leaf`, `InC.join`
(Uniform2752DescentCover lines 26-30) have the shapes used: mate and leaf
carry an upper bound on the degree, so the unary weakening is by
constructor, and join needs `j < 45`, `e ≤ A j` and both child zeros.
ReaderServiceRule2752.md exists on the branch. The row 1 and row 0 site
and degree ranges were not checked.

Supplying the records. The fields of `Installed` (ReaderVerifierRelease2752
lines 112-123) are list_eq, answer_eq, present, covered, alarm, rows, writer,
and the note addresses each one. `PacketRows` (ReaderReleaseRows2752 lines
60-74) has start, unary, pair and lastB, and the note addresses each one,
including `B 45 = 13 + (last τ).c`, no call at a zero mate cut (unary needs
`e < cutDeg τ j`) and no pair at row 45 (pair needs `j < 45`). `Fields`
(lines 63-73) has ten components and the note covers all ten: salt, guard,
46 mate marks, marks 46 to 130, lastTip, four leaf nonces, ring nonce, and
41 quotient fields, which is top plus 4 leaf plus 36 path.

Premise gaps.
1. `Machine` (lines 43-53) has seven fields: accepted, novel, issues,
   answers, message, calls, transfer. The note says only "using passing
   queries for Machine". The fields novel, issues, answers and transfer are
   not argued in this note, and `calls` depends on `passing_list`, which is
   a doc-level target (see section 5).
2. `present` is discharged through ReaderUpperRecovery2752.md, whose
   interfaces are unbuilt (my Part 286 report: BoundTo, ReaderStepsOff2752
   and ReaderBytes2752 are not in Lean).
3. Keep, I ∨ L, η, xsA, yA and the caps A are taken from ReaderR9Proof2752
   sections 2 and 3 and are doc-level.
4. The writer paragraph cites the active sign law, the common-visit laws
   and SignLogLinkedProducer2752.md without statements. These are stated
   as inputs in the opening paragraph, so they are declared, but they are
   not Lean.

Vacuity. `SameOpening` (lines 92-97) is an implication whose antecedent is
later refuted by `no_issue`. That is not a vacuous premise: `no_issue`
needs the consequent to derive the contradiction with `Machine.novel`, so
`SameOpening` has to be proved honestly, and the note does so and says so.
`release_pair`'s `off : Fail → xs = []` is met by the empty xsA on I ∨ L as
claimed.

Verdict: the one formal lemma is correct and provable as stated; the rest
is a consistent plan whose interface references are right where the
interface exists at 4075861af.

## 2. SignLogActualSiblings2752.md

Recover the same prior. Follows.
`Front x d w y u s a b` (SignLogA5Front2752 line 39), `Launch x d w` and
`nextReady` (SignLogA5History2752 lines 63 and 111) have the arities used.
`nextReady .ht0` unpacks into three `handedStep` witnesses (lines 93-113).
The last one carries `Prefix image x.h (nextStop .ht0) u z' (revealSteps .ht0
+ advanceCost .ht0)`; `nextStop .ht0 = ownerStop` (SignLogPathCut2752 line
24), `revealSteps .ht0 = 358` and `advanceCost .ht0 = 1`, so the length is
359 and matches `f.pre`. Two `Prefix` facts from the same state with the
same stop and length give equal endpoints at k = 0 (definition at
SignLogUntilPrefix2752 lines 19-22, `observe_zero` at SignLogTraceReplay2752
line 39). `PathWire.Prior` (SignPathStages lines 51-62) is built from
`launch.table`, `launch.top`, `launch.frame` and the three stages, exactly
as the existing `history` proof does (History lines 147-151), and each
`handedStep` carries `LowerSiblings x.p (lower l) stage.pairs stage.first`
(line 103). `HeadTrail` (SignHeadStages lines 46-50) needs the three
`Handed` facts and a reflexive tail. All premises are stated. Satisfiable
whenever `nextReady` is, so not vacuous. This is a strict strengthening of
`Front.trail`, which lacks the LowerSiblings conjunct.

Move to the return. The three disjuncts of `Earlier.Source`
(SignOwnerWalk lines 42-46) are top, lower, owner, and the note bounds each:
`launch.siblings : TopSiblings x.p d` (SignLogA5Slots2752 lines 17-19),
`LowerSiblings` (lines 21-23), and `ownerNode_callback` (SignPathCallback
lines 97-100) followed by `Offer.small`. `Done.path_span` is SignPathCallback
line 25. `Held.left : OwnerInputs a s` is SignLogA5Held2752 line 18.
Gaps: `Front.physicalOffer` exists only as a statement in
SignLogLinkedProducer2752.md, so g and its fields are doc-level;
`g.links.separated` was not located; that `f.pair.first.storage` covers the
whole path interval was not checked.

Eliminate the universal path. `siblingAt`, `source_eq`, `source_at`
(SignOwnerPathInputs lines 23-66) and `Wire.pathField` (Wire2752Sig lines
230-232) are as used. `Producer` (SignLogSelectedCuts2752 lines 64-67)
quantifies over every path with `Tail (profileIndex a) r (observed ..) y
path`, and `Tail` (SignLogSelectedWitness2752 lines 42-43) is the
field-equality predicate, so showing every such path equals `fields` does
reduce Producer to one Cuts. The logic is sound.
Unstated premise: `tail_sources` is used by name but stated nowhere in
this note and exists nowhere in Lean. Its intended statement appears,
unnamed, in SignLogLinkedProducer2752.md lines 211-216. This note should
state it or cite those lines. The note's last sentence correctly says the
cuts themselves remain to be established.

## 3. SignLogLinkedCuts2752.md

Label and pairAt. `recover_pathField` (Wire2752Sig lines 234-237) and
`Sibling.matched` (VerifierSiblingFields lines 87-89) take exactly the
`Label` congruence plus the bound `o.val j < 131 * 2^120`. The note relies
on that bound through `o.small` from the previous note without restating
it. `PathFold.valid` is `Sibling.Good` at `(sig.path i).val` (PathFoldModel
lines 17-18). Follows.

Fold. `PathFold.eval` (lines 58-65) tests `valid`, queries
`mkQuery 1 le_rfl (words kind tree dir height (children sig i dir x))`,
takes `PathMerge.parent`, and recurses with `i+1`, `dir >>> 1`, `height+1`.
`children` is `Last.ordered dir x (ofNat 128 (recover ..))` (line 24), which
is `pairAt` under Label. `Report.prepend` keeps `node` (line 53). The
recursion in the note matches step for step. Follows by the stated
induction.

Owner. `LoadedPath.climb` (VerifierOwnerClimb lines 15-19) has no validity
test, and its query (VerifierOwnerMerge lines 27-30) is literally the
expression in the note. `ordered` (lines 70-72) is `children sig (handoff
k 0) (dir >>> n) (climb .. n (start k 0) dir x)` with `n = repeats k 0`,
so one more Label at `handoff k 0` and no hash, as stated. Follows.

Layer endpoints. `PathFull.climb` (VerifierPathFullModel lines 56-61) is
`PathFold.layer`, which is `eval` at `repeats k l.succ`, `start k l.succ`
(VerifierPathFold2752 lines 17-19), with the kind, direction, height and
start node the note lists. `handoff` (lines 66-69) tests
`PathLast.low sig i z < 2^120`; `PathLast.moduli` (VerifierPathHandoff
lines 42-44) says the handoff modulus is not a power of two, so Good's
first disjunct is excluded, and `low`, `sibling` (lines 46-51) recombine to
`o.val j` by the same arithmetic as in the proof of `matched`.
`Report.finish_iff` is lines 46-50. Follows.

Layer 3. `Last.recover` (VerifierTopWords lines 36-41) needs field, mark,
low label and `pk.toNat % 5 = pkSumOf x y`; the note supplies the first
three as hypotheses and the fourth from `pkRootOf_nat` (Alias29PkValues
line 11). `calculated` (VerifierPathLast2752 lines 21-23) evaluates
`Pk.root (Last.pair ..)`, and `accepts_iff` (PathFullModel lines 94-99) has
the three conjuncts used. The definition of pk as the root on the ordered
children z and v is not circular: `candidate` depends on pk only through
`pk % 5`, which `recover` pins. Follows. The word "distinct" for v is not
used by the argument.

Not vacuous: every premise is an equation or bound met by an honest
signature. No missing premise other than the inherited bound above.

Naming: the note never names its lemmas. SignLogProducerJoin calls them
Edges, Edges.lower, Edges.top and Owner.ordered.

## 4. SignLogProducerJoin2752.md

`Cuts` (SignLogSelectedCuts2752 lines 23-34) has owner, pass, edge, root.
- owner: `LoadedPath.labels a w h = ordered h w (OwnerRoot.location a).val
  (direction a) (PathMerge.parent (RootWords.answer a w h))`
  (VerifierLoadedDraw lines 16-18). The X equation and the Owner relation
  give it. Follows.
- pass: `screen` (VerifierReferenceChildren lines 42-46) is decode, then
  `LayerFields.combined w l v < LayerCheck.radix l` and coverage of the
  word. With `(w.leaf l).val = B l / newCT` and `carry = B l % newCT`,
  combined equals `B l` by `Nat.div_add_mod`, and `B l < radix l` is a
  stated premise. Follows.
- edge and root: `children` (lines 79-83) is leaf `ofNat 64 (DrawEntry.leaf
  a l)`, tree `DrawEntry.tree a l`, the low 128 bits of `LayerBudget.node`,
  and `ofNat 128 combined`, matching the T l and B l equations. The root
  token is `(Digest.layout a).2` as in Cuts.root. Follows from note 3.

All premises are stated as equations on named objects. Not vacuous.

Gaps.
1. `producer_of_fields` is cited as if it exists. It is in no Lean file and
   no doc. It is evidently the unnamed reduction of section 2 above
   (Producer from one Cuts at `g.ok.head.attach fields`), and should be
   stated under that name there.
2. `Edges`, `Edges.lower`, `Edges.top` are not defined in note 3 under
   those names (see above).
3. The note says the X and T equations and the ordered edges are still
   owed. So this is a correct join lemma, conditional on those inputs.

## 5. ReaderPassingExit2752.md

`sim_calls`. `ExecSim` (Alias29Sim lines 109-118) has exactly the
constructors pure and query_bind, and query_bind uses the same query on
both sides with the relation shifted, so the induction (generalizing R)
gives equal lists. `queryList` and `queryList_cons` are
Uniform2752ReaderProgram lines 39-46. Follows. Detail not checked:
`queryList_cons` is stated with `liftM (HashSpec.query q) >>= f` and the
constructor with `HashSpec.query q >>= f`; these should be the same term up
to the coercion.

`PrefixCalls.finish`. With `PrefixCalls` as in ReaderPassingQueries2752.md
line 80 (`∃ i, ∀ fuel, L s (fuel+i) = qs ++ L t fuel`) and `FinishCalls`
as defined here, the witness i + j and `fuel + (i+j) = (fuel+j) + i` prove
it. Follows. The note's `PrefixCalls h im s t xs` takes h and im
explicitly; the doc definition takes neither. Cosmetic.

Top. `accepts_iff` gives the node, `candidate < 131 * 2^120` and the key
equality. `Climb.top_entry` (VerifierPathLast2752 lines 44-47) needs the
field, mark and stored-key hypotheses the note lists and gives six steps,
`u.x22 = dir` and `Last.Entry`. `Last.Entry.sim` (VerifierTop2752 lines
40-44) is `ExecSim .. (execute image (fuel + 79 + count dir) s) (root (pair
q m x pk dir))`, so j = 79 + `Last.count dir` by associativity, and the
list is that of `Pk.root` at `Last.pair`. Follows, with no use of sampled
answers.

Cutoff. `calls_stable` as stated in ReaderPassingQueries lines 99-101 plus
`FinishCalls` at fuel CYCLE_LIMIT gives the list at CYCLE_LIMIT.
`images2752_verify_finished` (VerifierReferenceExit line 25) is in Lean.

Not located in Lean or docs: `dispatch_calls`, `lower_calls`,
`through_draw`, and a module or namespace `ReaderPassingCalls2752`. Doc
only: `PrefixCalls`, `calls_stable`, `passing_list`. `Next` is located
twice (VerifierPathFullLower line 42 and VerifierPathHandoff line 105) and
the note does not say which; `Before` here is presumably
`LayerBudget.Before`. The earlier-layer paragraph therefore rests on three
lemmas that are named but stated nowhere.

Not vacuous: `FinishCalls` is satisfiable at any halting state and the
three stated theorems have ordinary hypotheses.

## Summary

| Note | Stated lemmas follow | Missing or unstated premise | Vacuous premise |
|---|---|---|---|
| ReaderInstalledHistory | yes (`issued`, J transport) | Machine fields novel, issues, answers, transfer not argued; R9 and upper recovery interfaces unbuilt | none |
| SignLogActualSiblings | yes | `tail_sources` unstated; `physicalOffer` doc-level; `links.separated` not located | none |
| SignLogLinkedCuts | yes | bound `o.val j < 131 * 2^120` inherited silently | none |
| SignLogProducerJoin | yes | `producer_of_fields` and `Edges` names undefined | none |
| ReaderPassingExit | yes (`sim_calls`, `finish`, top) | `dispatch_calls`, `lower_calls`, `through_draw` stated nowhere | none |

No note assumes its own conclusion and no premise was found unsatisfiable.
None of the five proves a bound by itself; each is a reduction to named
inputs. The common defect is the pin: four of the five notes do not say
that their Lean names live at 4075861af, off main.

## Not checked

Lean elaboration of anything. The R9 grid objects and the service rule.
The physical arguments in note 1 (channel padding, Stage A cases, M, Q and
deep packet bullets, sibling inversion order). InputStorage coverage of the
path interval, x.rowIndex, profile versus key naming in note 2. Arithmetic
of `PathFold.words` word 0. The `pkRootOf_nat` commutativity step. The
dispatch and lower inversions in note 5 and the total-function remark.

## 6. Correction to sections 0 to 5: the Lean transcriptions exist

When I wrote sections 0 to 5 I searched the five note commits, main and
4075861af. I had not fetched worker 16's later branches. Three of them
carry Lean and descend from 4075861af: bramcohen/astra-w16-release-lean
(30d1bd1b35), bramcohen/astra-w16-actual (7e00356fd9) and bramcohen/astra-w16-cap-bridge
(a4d194b46d). The last is a superset of the other two for the files below.
None is merged to main. A text scan of the Reader, SignLogLinked,
SignLogCap, SignLogActual, SignLogProducerJoin, SignLogPhysicalOffer,
SignLogSelectedSources and SignLogReader files at a4d194b46d finds no
`sorry`, `axiom`, `admit` or `native_decide`. I cannot build, so this is a
text check only.

Every item I listed as "stated nowhere" or "doc only" is a Lean theorem
or definition at a4d194b46d:

| Item | File and line at a4d194b46d |
|---|---|
| `issued`, `routed_mem` | ReaderInstalledHistory2752.lean 35, 58 |
| `tail_sources` | SignLogSelectedSources2752.lean 14 |
| `Front.physicalOffer` | SignLogPhysicalOffer2752.lean 22 |
| `Front.actual` (unique tail) | SignLogActualOffer2752.lean 17 |
| `producer_of_fields` | SignLogActualOffer2752.lean 46 |
| `Edges`, `Edges.lower`, `Edges.top` | SignLogLinkedCuts2752.lean 19, 30, 59 |
| `Joined`, `Win` | SignLogProducerJoin2752.lean 51, 26 |
| `FinishCalls`, `sim_calls`, `PrefixCalls.finish`, `lower_calls` | ReaderPassingExit2752.lean 16, 19, 29, 96 |
| `PrefixCalls`, `calls_stable` | ReaderPassingCalls2752.lean (55 for calls_stable) |
| `dispatch_calls` | ReaderPassingLayer2752.lean 78 |
| `through_draw` | ReaderPassingOwner2752.lean 123 |
| `passing_list` | ReaderPassingQueries2752.lean 115 |
| `machine_of_replay` | ReaderPassingMachine2752.lean |

The Lean statements agree with what the notes say and with what I derived
by hand: `tail_sources` has the bound on every Source as an explicit
hypothesis; `producer_of_fields` takes the unique-tail fact and one Cuts;
`Win` has exactly the six draw premises I listed in section 4;
`machine_of_replay` supplies all seven `Machine` fields from six
hypotheses, which closes gap 1 of section 1 once `won_compile` (section 7)
provides them. So the "missing or unstated premise" column of the summary
table reduces to this: the notes themselves do not carry the statements or
the pin, but the statements exist. The findings that the stated lemmas
follow and that no premise is vacuous stand. The pin finding is sharper:
the notes should cite a4d194b46d (or the branch), not only 4075861af.

## 7. Second batch (eight notes)

All eight note commits are docs only over f27b3e579a. Each note has a Lean
file of the same name at a4d194b46d (bramcohen/astra-w16-cap-bridge), and I compared
the note with that file's statements.

| Note | Commit | Lean file first added |
|---|---|---|
| ReaderWinningMachine2752.md | 6bd3ef980b | cb4635ed7 |
| ReaderWinningWalk2752.md | 26c9f1adf1 | 0931ad60e |
| ReaderGrantClosure2752.md | cbd75d62df | 78097185f |
| ReaderFirstOccurrence2752.md | e2f0a91bd3 | e8643ef66 |
| ReaderCommonOperands2752.md | 271e9db007 | ca17b7942 |
| SignLogLinkedRows2752.md | b011d60f94 | 7e00356fd |
| SignLogLinkedColumns2752.md | 7636f482e8 | 83087bcfb |
| SignLogCapBridge2752.md | 933ea1e264 | 0456424b6 |

### 7.1 ReaderWinningMachine

Target is `Won pg sk h pk es` (ReaderWinningMachine2752.lean 20-23), which
is literally the existential in the note. The event lemma is `hash_events`
and `finish_events` (ReaderWinningLog2752.lean 52, 62). The generalized
invariant is `Tracks` (lines 19-24) with three fields: every log entry
equals its sign evaluation, every issue in es is in the log or still ahead
in the tree, every read of the tree is in es. These are the three
requirements in the note. `won_player` (line 59) is the induction and
`won_compile` (line 82) the specialization, with hypotheses same (verify
programs equal pointwise), win, issues, reads. All four are stated in the
note. Follows. Not vacuous: an es equal to the tree's own events satisfies
issues and reads. The note's last sentence correctly leaves the history
equality to the next note.

### 7.2 ReaderWinningWalk

`Preserves` (ReaderWinningPad2752.lean 23-25) is subset plus "every issue
of the larger is in the smaller", with refl, trans, cons, read and reverse
(27-46) as the note lists. `unpack_id` (50), `extra_reads` (60: Preserves
and length = d + length), `padded` (76: Preserves and length ≤ cost) match.
`won_walk` (ReaderWinningWalk2752.lean 26) has win, pay, room
`d + c(t) ≤ N`, agree; `won_priced` (48) has d = 4, B = 3115008 and
`4 + Q ≤ calls keygen + N`. Follows; the proof text at lines 34-46 is the
note's argument.

Premises to flag.
1. `PaidIssues pg sk h B es` (Pad 72-74) is `B + 1 ≤ calls h (pg .sign
   (sk,m))` at every issue in the tree, with B = 3115008. This is a lower
   bound of 3,115,009 hash calls on every reached signing run. The note
   states it and says a global floor of 1 does not suffice. It is not
   vacuous in form, but nothing in the note or the file shows it holds for
   the submitted signer, and a signer that returns early on some message
   would falsify it. It needs an owner.
2. `won_priced` also needs `kg : evalWithAnswerFn h (pg .keygen sk) = some
   pk`, the keygen floor 3 and the sign floor 1. The note mentions the two
   floors but not kg.
3. `agree` (the real run at N equals es) is a hypothesis in Lean; the note
   says "equality of the real and public runs at N transports", which is
   the same input, stated.

### 7.3 ReaderGrantClosure

`Grant` (ReaderGrantClosure2752.lean 21-30) is the round predicate with
exactly the four sends: mate at `e = mateDeg a h j` with `j ≤ 45`, leaf at
row 45 with `e = leafDeg a h`, the unary step from e+1, and the join at
`j < 45`, `e = A j` with both zeros at j+1. `degree_le` (15) is the
weakening lemma, `Grant.sound` (32) the conclusion, with no bound on n.
`table`, `strict`, `table_eq` (63-71) give the table identity, and
`grant_mem` (85) transports along `es <:+ allEvents` to the final gathered
set. Follows. All premises stated. Not vacuous (Grant at round 1 is
inhabited by any mate). The scope limits in the last paragraph (no claim
about the fixed half zero, soundness only) match the Lean, which proves
soundness only.

### 7.4 ReaderFirstOccurrence

`past`, `past_next`, `past_suffix`, `first_event` (ReaderFirstOccurrence2752
17-37) give the least index with `i < N`, absent at i and present at i+1.
`cache_event` (46) is the cache-hit lemma. `first_ask` (62) has the public
prefix agreement for all `i ≤ N` as its only hypothesis besides membership
and returns the ask continuation, the index, the cache miss, the answer
equation at `PublicRun.visible x r`, and the suffix. `first_issue`
(ReaderFirstIssue2752 17) returns the sign continuation, `p.sign` on the
view after merging grants (`fun j => r j || p.grant es m j`), the equation
with the real sign evaluation, and the suffix. Each sentence of the note
has its conjunct. Follows. Not vacuous. The closing paragraph's use of
`grant_mem` is consistent with 7.3.

### 7.5 ReaderCommonOperands

`Common w v` (ReaderCommonOperands2752.lean 18-26) has path (two current
values x, y, Good on both sides, equal `opposite` words), leaf (two
successful screens with equal 128-bit combined words) and top (two
in-range candidates with equal 128-bit words, with independent tokens,
nodes and keys). `Common.fields` (28) takes the seven literal equalities
and returns `Fields w v`. The supporting lemmas are in
ReaderOperandBounds2752.lean: `path_room` (15, the masked-branch table
bound m times field range ≤ 2^128), `split_value` (19), `path_value` (38),
`leaf_value` (52), `top_value` (62, division by 2^19, 5, 75723). These are
the note's three computations. Follows. No quotient equality is an input,
as claimed. Not vacuous: `Common w w` holds for any signature that passes
the verifier. I rechecked the split-branch arithmetic by hand: with
b = m·(q/131) + u mod 2^120 mod m < 2^120, the word b + (q mod 131)·2^120
has low part b, b/m = q/131 because the remainder is below m, and high
digit q mod 131, so the quotient is recovered.

### 7.6 SignLogLinkedRows

`StepsAt` (SignLogLinkedRows2752.lean 14-15) is the displayed recurrence
and `StepsAt.run` (17) its conclusion. `Rows` (30-43) has mate, mark, own,
start, guardSteps, guardStart, matching the three bullets, including the
radix 135 when `Forward.value a 46 = 22` and length `Forward.value a 46 +
12`. `Rows.ordered`, `parent`, `descend`, `labels` (46-63) are the chain in
the note, and `Rows.first` (71) gives the node X under the Fits premise.
Follows. One detail the note omits: the guard steps use the header
`Unpack.tag a`, not `d.header`. Not vacuous: the tables of an honest
creation satisfy Rows.

### 7.7 SignLogLinkedColumns

`Agree`, `PlainRun`, `PlainRun.run`, `Agree.pair`, `Filled`, `Filled.run`
are SignLogLinkedSuffix2752.lean 19-60 and match the Local suffixes
section, including that `Filled.run` needs agreement only through
`PairWrite.need l i`. `Columns` (SignLogLinkedColumns2752.lean 19-27) has
plain for `j < plain` and filled for each `i : Fin 9` with the literal
`BitVec.ofNat 129 (PairsEnd.tip w l i)`. `Columns.append`, `fold`, `ends`
(29-65) are the append induction, and `Columns.packet`, `Columns.tip`
(75-87) give the T l equation. Follows. Not checked: the inequality
`2 * Row.delay i ≤ i` and the `used`/`padding` bound, which the Lean proof
carries. Not vacuous.

### 7.8 SignLogCapBridge

`SelectedAt` (SignLogCapBridge2752.lean 17-21) is the displayed predicate
and `selected_path` (23-28) the displayed conclusion; its three-line proof
is the note's argument (`selected`, then `selected_result`), and the
`Arrived` argument is unused as the note says. `selected_of_joined`
(SignLogCapJoined2752.lean 20-29) introduces `SelectedAt` from the
unique-tail fact and `Joined`. Follows. Not vacuous in form. The note's
closing caveat is the real remaining input: `Offer`, the unique tail and
`Joined` must come from one retained physical history, and
`callback_exits` alone does not give them.

### Batch 2 summary

| Note | Matches Lean at a4d194b46d | Unstated premise | Vacuous premise |
|---|---|---|---|
| ReaderWinningMachine | yes | none | none |
| ReaderWinningWalk | yes | `kg` not mentioned | none, but the sign floor of 3,115,009 calls per reached issue is undischarged |
| ReaderGrantClosure | yes | none | none |
| ReaderFirstOccurrence | yes | none | none |
| ReaderCommonOperands | yes | none | none |
| SignLogLinkedRows | yes | guard header is `Unpack.tag a` | none |
| SignLogLinkedColumns | yes | none | none |
| SignLogCapBridge | yes | none | none |

Not checked in batch 2: any build or `#print axioms` output; the proofs
beyond the statements, except the two short ones quoted; `under_exact`,
`compile_eq`, `walk_done`, `walk_step`, `cache_true`; whether the
3,115,009-call floor holds for the signer; `Roots`, `OfferReads` and
`Done` in `physicalOffer`; the definitions of `Opp`, `Owner` and `Label` in
SignLogLinkedFold2752.lean.
