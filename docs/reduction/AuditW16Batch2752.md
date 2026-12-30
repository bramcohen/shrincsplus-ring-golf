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
