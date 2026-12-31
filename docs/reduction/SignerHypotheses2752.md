# Section 7 hypotheses behind written Lean

Scope is the 356 stage 5 and seven stage 6 rows at 4d2215c64.
This is a source review of how the principal inputs fit together.
Stage 5 includes implications. No combined build or release measurement
is inferred. The seven main claims are confined to frames_only_budget
in HonestPointwise and the original SignIssueWire definitions and
verification proof at 9b5586cc3. Keep the legacy-to-installed step separate.

## Where the inputs come from

At 7861ba0a8 the statement installedCompleteOfPhysicalOwners has no
named hypotheses. Follow SignLogOwnerComplete, S11Owner and S11Complete
with suffix 2752.lean. physicalOwners supplies the owner argument and
topAgreement.returned supplies the found tree. rows_of_returned builds
the launch supply and applies machine_of_owner and rows_of_machine.
installedStatement uses statementOfReturned and signingOfReturned.
completeOfCappedRows applies IssueWire.verify directly. In this snapshot
the declaration is on legacy2752. It is the same verifier and initial
verification state. SignLogAdmission.verify_issued itself starts at
images2752, so it cannot alone explain the legacy step. The installed
completeness application is the relevant evidence.

The other arguments in completeOfCappedRows are tie_fits, path_of_tie_at
on tie with tie_hm, D_lost, covers_lost, draws_lost, onMiss_lost on
narrow and model, and cap_tail_le with installedStages, the supplied
rows and installedActualCover. The successful call floor is conditional
on BootGoal and success. SignLogBootComplete.physicalBootGoal applies
bootOfBatch to installedBatchInsertion. Success is the branch in which
the floor is used. Neither the floor nor completeness constructs the
signing moment.

For retained_transfer in Uniform2752ReaderLogAssembly use sub_eq and
completeness above. SignLogInstalledGridScope at 06ca3c7e4 gives
scope_log, scope_request and scope_honest on one scope at installationSeed.
This discharges the domain conditions of retained_transfer only. The
stronger preparedReader inputs belong to the reader. For certificate
assembly take the compression conjunct directly by compressionBudgets_iff,
moment_2752 and signMoment_le_direct followed by AverageSign.direct.
SignAverageMoment.honest_fields_of_average displays this expression in
its second conjunct. Applying the whole theorem would introduce joint
coverage and earlyMass hypotheses which are unnecessary on this route.
VerifierLimits2752.limits_proved accepts the two images as parameters.

## Termination and the two continuations

Reserve.termination_of_witness at ccebffd66 takes KeyEvidence and a
universal Witness. KeygenTie.keyEvidence supplies the former. For each
input and hash keep the same tree and mark throughout. Take the first
field from packed_metered at 86debc546 and the second from lower_supply
at df3dfa691, which accepts arbitrary entry, tree, mark, i, j and layer.
The residual field is OwnerWithDecode at every i,j. OwnerStart.owner
needs Walk. OwnerWalk.walk_of_edges consumes the initial and progress
proofs for an existential Live. It does not construct them.

Use the physical cuts of LogCapOwnerMeter2752 at df3dfa691. Define
live a u by existence of a finite prefix of window contracts from this
Source and Start to a pending cut u, carrying the physical invariant at
that cut and remaining budget a. Each extension records the postconditions
of the window. In particular paid_edge quantifies over every t satisfying
the displayed callback conditions. Neither continuation receives an
execution witness. The FixedSegment is provided inside paid_edge.
Start with the empty prefix and budget H at the
installed height. Installation gives Ready and the installer Steps
at the same t, enough for Store.start. SearchStart.ready gives the
seek and clear facts. Keep the original ring witnesses from Source.
Use the two cursor records from the current occupied frames, the
preserved row, header, stack, return address, debit, PAD, slots,
active cache, both head tables and retry frame as appropriate to the
cut. For any issued offer keep the actual fixed hash reply.

Store the exact difference between each initial allowance and the
charged prefix. The four components are pairs, menus, offers and
ordinary. As in LogCapOwnerMeter count the pending reservation once
when charging a production. At each ordinary window spend plain n,
at each joining hash pair n, at each full menu menu n, and at the
callback offer n. These are the four Ticket constructors. Window
lengths n here are ordinary charges. Fold zero-cost bookkeeping into
the adjacent nonempty window. The prefix estimates must hold in each
component before subtraction. Spend follows by adding the fee to the
previous used counts. Each continuing edge has positive fee, hence
Spend.decrease and follow apply. This construction depends on the
physical progress and prefix proofs in 7.7.3.3.2, including incomplete
requests. It is a specification of their common invariant.

For paid_edge in SignLogCapWalkPay the following fields require care.

* Set P to AtDepth at the current occupied counts with remaining depth.
  At a root comparison x17 and x18 point to occupied records of the
  two root child frames. Their remaining depth is top (owner k).
  Slots.stored supplies Stored. For a selected callback use
  Stored.selected with the current row and path words, Header.of_seek
  transported by Header.fixed or Header.callback as applicable, and
  Slots.menu for each depth-zero pointer. This gives SelectedReturn
  from Done and Back at one. The no-veto and children evidence is
  available at this branch. No assumption that selection occurs is
  needed.
* A continuing status-zero response supplies Resume, Retry, the PAD
  bound and the debit and credit equations from paid_edge. Keep the
  returned state itself at the next pending orientation. Do not claim
  the orientation has already executed. afterOffer subtracts one
  offer and offerCost only. debit_resume leaves 56 ordinary units
  in addition to the new credit. The following orientation consumes
  at most these 56, leaving the new credit intact. Use Done.snapshot,
  Resume ports, Header.callback and the frame away from callback
  scratch to preserve the two root cursors and occupied slots.
  retry_callback handles the protected retry words. Last, veto and
  status four return through the terminal cases of paid_edge. At
  an already empty debit use empty_edge with separate ordinary room.
  The last positive debit exits and cannot generate a second empty
  callback. The global edge induction still needs Lean integration.

## Activity at a later read

In addition to the production-side change in SignerActiveCache2752,
the unmodified W12 physicalLinks consumes a global cache invariant.
At 7861ba0a8 the changed ChildLive.LiveTip records
g.owner.toNat < 2^(s.getMem 4376).toNat. Use this field as follows.

1. At Slots.tip pass activity from the production proof to
   Result.liveTip. Its bound is stated at t. Rewrite 4376 using the
   returned frozen proof r.frozen e frozen.
2. Supply equality at 4376 to LiveTip.move inside Slots.moveOne.
   Thread that equality through Slots.move, Slots.append and
   Slots.bumpAt. For deep and indexed writes use the before and after
   Frozen facts at 4376. For Store.cursor apply mem at 4376 since
   framePtr j + 24 lies in the frame area. For a callback use Done.frame
   there. Retained alone does not assert this equality.
3. After each continuing callback rebase the cache reference to
   rebase entry t. Keep Source, Start and hash fixed. PAD at 0x18f8
   can increment by pad_resume, so Frozen at the old reference can
   fail. Use callbackMenu and frozen_iff for the new Frozen proof.
   Done.frame gives Silent.outside and hence preservation by Silent.cache.
   Apply (MenuSame.patch entry t).transport to change the cache reference.
4. Give Slots.menu only the equality at 4376 from the current Frozen.
   Destructure LiveTip including act, then rewrite act by this equality.
   Setting x17 does not change memory. Pass the resulting bound to
   CacheOK.physicalLinks. In that theorem use the active half key
   before its live witness, as in SignLogCapChildOpening.CacheOK.opening
   at 7861ba0a8. Only the MenuLinks part of that proof is needed.
   This avoids assuming Choices for arbitrary replies. The unused
   owner flags never enter the argument.

## Moment and replay

At d4afffb0a SignLogCapMomentAverage.average consumes path, fit, cover,
key, covers, setup, laws, replay and owner. Its arguments also include
a Sheet and a Trace on the same finite sample. The two footprint
inclusions in 7.8.1 use one finite union. The four SetupTrace fields
are in 7.8.3. Use the rational Sheet of 7.8.4 and the fee, live, kind,
inner construction of SignerReplayPrice2752. Build inner only after
fee and live fix the weight. The five StageLaws fields use 7.8.5.
Replay and OwnerCost are 7.8.6 and 7.8.7. These are paper constructions
conditional on the physical comparisons. None is supplied by scans.

In particular SignRowsReplay2752.shared_fails_low requires ReplayFacts,
ReadyPhys, successful selection, stratum and failure on frameTape.
Its conclusion is idx stage ≤ i. ReadyPhys includes fs.length + k = 26.
Do not infer equality of the installed flags from that inequality.
Use 7.8.6.5 directly on one hash. shared_upper gives the earlier record,
Stages.passed gives its upper passes, and ok3, carry3, ok2, carry2 and
ok1 in SignLogTarget2752 propagate only as far as the shared stratum.
The reaches of the fresh tail still require the physical call coverage
of 7.8.5.6.5.1. The account does not need ReadyPhys for the 15-level cut.
