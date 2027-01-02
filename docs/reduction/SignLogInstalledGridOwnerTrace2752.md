# Physical owner handoffs for the capped issue trace

Paper specifications for opus-h1, at 1071c80770. New names in
the displays denote proposed local predicates or statements.
Use SignerLog.History.im, the same h throughout, and CapIssue's
Arrived and Reaches. The conclusions below are about actual
states. No change to CountedPaths, Ordered or PaidHalt is needed.

## Fixed parameters and endpoint

Open PaidHalt through the paying step u. Keep its z, tree, mark,
fs, old scan state s, p, m, pk, n, k and all its premises fixed.
Use i = 2^25−(n+1), j = 15−(k+1), a = h (SaltWire.index z h i),
sa = salt z h n, d the actual decoded state, R the ring state.
Put g = profile p and r = ownerRow a g. Let l = caller p in
OwnerPass. Let row be owner4, owner5 or owner6 for the actual
height 4, 5 or 6. Case split on height once to identify l.link
with row.caller (0x7190, 0x7248 or 0x7300 respectively) and
failedStage row with .owner. All indices below are absolute.

    C v := Cut (Ready z tree h mark) (i+1) (j+1) v
    buf v := readOutput sub.sizes sub.layout .sign v
    H v := Issued.Halt im v ∧ Result z h m pk n (buf v)
    P v := C v ∨ H v

Use i+1 = 2^25−n and j+1 = 15−k from the strict fuel bounds.
The target before using the no-cut premise is

    Issued.Path h im True P u.

Discharge cuts **before** halt_post. The following useful general
statement avoids threading Arrived through each postcondition.

    Path h im True P u → ¬ Reaches u h C → Path h im True H u

Induct on Path with extra hypothesis Arrived u h current, starting
with .next rfl. On next with C v contradict no-cut by the witness
v and the accumulated arrival. On H v use next. On steps advance
the witness by Arrived.advance, on hash by Arrived.request, and
rebuild the same constructor. If the hash query is named q rewrite
it to hashInput current with QueryAt's equality first. Copy miss,
fault and stop unchanged. Apply Arrived.halt_post with fin v hv =
hv.1 and project the second component. The fin premise is false
for a disjunction admitting Ready. Also, CapIssue.ready hides a
new tree and mark, so keep C at the original parameters.

For a stopped prefix use the following single conversion everywhere.

    Prefix im h stop v w b → Arrived v h w

Specialize Prefix to zero residual fuel and take fst. Unfold
observe, simplify selfRunUntil at zero and 0+b, then rewrite
CapIssue.stopped im h stop b v by the endpoint equality.
Compose with Arrived.trans or continueWith. No assertion about
the stopped interpreter after the endpoint is required.

## Failure frame and ring installation

Write EqOn A v w for ∀ q, A q → w.getMem q = v.getMem q.
Use this exact failure frame, separate from the packer frame.

    F v := v.getReg .x2 = 0x18d0
        ∧ v.getMem 0x18d0 = BitVec.ofNat 64 (i+1)
        ∧ (v.getMem 0x18d8).toNat = j+1
        ∧ (v.getMem 4320).toNat = Keys.pos p
        ∧ Both fs v ∧ Carry z tree h mark v

    A q := StableWord q ∨ Refusal.Region q ∨
           q = 0x18d0 ∨ q = 0x18d8 ∨ q = 4320

    moveF : F v → EqOn A v w → w.getReg .x2 = 0x18d0 → F w

The last two fields use Both.frame and Carry.transfer. Do not
require stack equality at *every* interior instruction. Prove EqOn
by transitivity and check x2 on return. In a store proof use the
aligned updated word (both words if the instruction spans two).

    ringF : ScanAt z tree h mark fs i j s →
      Ring extra s d p (2^25−(i+1)) (26−(j+1)) R →
      Tables R → F R

Use the proof of lower_back starting with the Ring's Saved. Its
index hypothesis is available since j < 15. Its paid equality
gives j+1 by subtraction. Use fields 4320 followed by packed_pos
coords. Both.frame uses keep on the two bitmap regions and extra
on the log. Carry.of_counts uses Tables R, keep on RetryWord and
extra on the other SavedWord cases. No older table counts are
substituted for the current counts.

The physical run needs three more groups of evidence. Keep the
same p, d, a and sa in all of them.

* At R retain the actual AttachedEntry, Prior through the last
  lower handoff, its three Handed proofs, path values, Blank d,
  top quotient bound, four nonce and label bounds of HeadTrail.Inputs,
  and bounds on each lower mark as in earlier_of_copy. Retain the
  decoded SaltWords and the zero path pads. Carry the real records
  used for the verification equalities of SignLogS11Fields2752.
  Keep the Paying, decode Steps, pick and OwnerStartup proofs for
  paid_search. These are parameters from the preceding trace.
* For the first seek w require the left Charge prefix R → w,
  SearchStart (height p) R w, F w, the physical fields B w below,
  and the initial search state J w below. The statement producing
  them takes ringF and the preceding evidence. It must expose the
  *same* w from the charged run. Retain the row-copy equations
  and the bounds at their source, before copying away the scratch.
* For EqOn A through this installation, first.ready.retry covers
  RetryWord and first.ready.history the bitmap. first.ready.saved
  gives the two counters and first.ready.fields gives 4320 and
  root quotients. first.storage covers CountCell by its bounds,
  SavedPath.region, and all PadWord locations via InputStorage.
  Retain in addition **16, 24 and every 0x58200+8e for e ≤ 26**.
  They are outside the ranges promised by storage. Carry this
  conjunct through metadata, rows, copy, menu clear and dispatch.
  At metadata use the actual outside-store proof. During rows use
  Safe (the log lies between 9696 and 0xa8000), at copy use
  Row2.Output.other and Written.bounds with 8·2^height ≤ 512.
  All these words satisfy OutsideMenu during clear. For dispatch
  retain the low memory equality away from 0x18f8 and 0x2008
  used in search_start. Reassemble F with first.ready.state.

## Physical search and callback transitions

At the first seek w take pr : Prior p d w with pr.ring = R.
In the following B, transport this *same* prior by Prior.move.
Do not quantify over a fresh matching set of paths at a later
offer. Its stage projections do not change on move.

    B v := EqOn (fun q => 0x70000 ≤ q.toNat ∧ q.toNat < 0x710e0) w v ∧
      ∃ span : Span w v,
      HeadTrail (pr.move span) ∧ HeadTrail.Inputs (pr.move span) ∧
      HeadTrail.Earlier g v ∧ Header v ∧ SavedSlots g r v ∧
      SaltWords sa v

Here Header is PathWire.Header. Keep along with B the exact field
equalities of SignLogS11Fields2752 at w for salt, ring cuts, lower
reveals, tip indices, opposite tips, root quotient and stored path
slots. The first conjunct avoids repeating each packer equality. Use it only before the selected return.

    moveB : B v → OwnerInputs v y → B y

Restrict OwnerInputs to Span and HeadFrame, then HeadTrail.move.
Inputs is unchanged by the move. Transfer Earlier by OwnerInputs.earlier
(SignHeadTransfer), Header by Header.move at the static table and
selector words 0x1440 and 0x1448, SavedSlots by its move theorem and SaltWords by the first
three words. Construct B w as in SignLogInstalledGridOwner2752
with reflexive span. The three low controls for SavedSlots.move
are 0x1900, 0x1908 and decimal 4368. The right-hand isolated
Buffers.empty predicate must never be included.

Here is a transition interface that needs no induction on the
number of unsuccessful probes. Use W v for F v ∧ B v. Use J v
for W v and the search invariant at one of two checkpoints.

* Initial or continuing seek has the root pointer 0x101040, mode
  zero, x2 = 0x18d0, x3 = 0x100000, x27 = 131, installed position
  and HASH ports, and actual count and pad. Retain the three
  controls pc, root half-step index and pending cursor. At the
  initial seek both counters in the root frame are zero, count
  is 1150000, pad is zero, and all bank heads are null.
* After a callback use the exact Resume l v y and Done l v y
  (h (query v)), with the preceding suspended root scan. Store
  the supplier, side and address of the consumed partner's link.
  Its contents give the next pointer, possibly zero. Keep the
  preserved supplier and the unconsumed chain. Restore the seek
  registers from the saved state and reload the supplier before
  the next scan. Do not assume that Resume alone describes the
  heap or entails a zero cursor.

At both checkpoints retain the installed limits and moduli,
first-run occupied prefixes with END, the pending supplier stack
and earlier-partner positions of SignLogCapChildInsert2752, the
exact head and next chain per tag, cache correctness and EntryTree
at each committed record. Keep actual twin flags. In addition to
EntryTree record the ordered child occurrences, their tag equation
and returned payload, and for a tip the menu requests, nonce and
chain values at the same h. These are the identities used by the
successful candidate proof. On continuation require the same
concrete register and port equations at the actual next state,
rather than quantifying over arbitrary states satisfying Fixed.
Keep the link at 0x100000, position at 0x100008 and credit at
0x100010. Endpoint presentations may use these local definitions.

    Zero y := F y ∧ y.pc = row.caller ∧ y.getReg .x10 = 0
    Four y := y.pc = row.caller ∧ y.getReg .x10 = 4
    Offer v := W v ∧ OwnerPass.Ready l v ∧
      Trees v (top (owner g)) (v.getReg .x17,v.getReg .x18) ∧
      suspended scan as above with the actual ordered pair

    seek : J x → ∃ v b, 0 < b ∧ Prefix im h ownerStop x v b ∧
        (Zero v ∨ Four v ∨ Offer v)

At the checkpoint consume the actual next seek instructions.
For each child extension split *before* assuming room, a fresh
label or a free bucket slot. On failure follow the local return
to the matching caller. On a save update exactly the pending END
and extend the planted chain. On an empty suffix advance the
root half-step. On a nonempty suffix run the orientation and
call steps, stopping at l.base. Keep both live pointers at this
state. All paths to this event are nonempty since neither
checkpoint is an offer or a caller. The finite descent before an
event is charged to the remaining slots and partner comparisons
of SignLogCapChildInsert2752. For a failing extension stop the
charge at the first exhausted request or unsuccessful insertion.
No conditional Good assumption is available. To avoid a separate
proof of seek termination, the bounded version below suffices.

The local callback result should expose the actual choice.

    callback : Offer v → ∃ y b, 0 < b ∧ b ≤ 12265 ∧
      Prefix im h ownerStop v y b ∧
      (Zero y ∨ J y ∨
        (Done l v y (h (query v)) ∧ y.getReg .x10 = 1 ∧ Typed y))

On the selected branch retain Offer v in scope when invoking the
continuation. No new existential choice of the pre-call state.
Use Ready.body and split on actual status as in Ready.total.
For 0 and 1 keep Done from ordinary_return. Done.exit gives last
and veto as Zero, resume as the second checkpoint by Done.snapshot,
Done.debit, Done.pad and the unchanged chain, and select as the
last alternative. The stop constructor with status 4 contradicts
this split. Done.frame implies EqOn A and OwnerInputs, since all
requested words are Away and different from 0x2008. Check
CountCell.bounds and the log addresses separately. Done.base
restores x2. For select, apply Trees.selection with memory
equality rfl. Its four conclusions and B v give Ranges via
HeadTrail.sources and SourceBounds.ranges, then SavedSlots.typed.
Do not transport an old value through a later pack store.

For status 4 strengthen SignLogOwnerLocal2752.refused by adding
y.getReg .x2 = s'.getReg .x2 and y.mem = s'.mem, where s' is
the state at l.pc 22. Keep Restored.state and Restored.mem from
restored, the unchanged stack and memory of the taken branch,
and the last conjuncts of miss_return. Compose these with
Returned.state and Returned.frame from Ready.body. The 13+1+3
suffix returns **Zero**, never Four. The bound is 12240+17.
The earlier ordinary arm consumes the same nonempty HASH prefix.
Use Four only for an actual unpatched caller tag 4.

## Exact caller exits

Assume wCode : Windows im throughout. Use the original ScanAt
and fs even on the final attempt. The owner version of lower_back
is just the following record construction.

    backZero : Zero v → Back z tree h mark fs i j p row v

In declaration order supply pc, F.base, scan.live, scan.order,
F.ix, F.paid, scan.length, F.both, F.carry and F.pos (rewrite
failedStage row = .owner). Split off these fields of F by their
display order. Then use these stronger conclusions in place of
Back.exit and AfterWrite.finish.

    retryCut : AfterWrite (Ready z tree h mark) (i+1) (j+1) y →
      Reaches y h C
    logCut : F x → x.pc = 0x8ce8 → Reaches x h C
    zeroCut : Zero v → Reaches v h C
    fourPath : Four v → Issued.Path h im True P v

* For retryCut follow SignLogCapResume2752.retry_cut through its
  last Steps, keeping the endpoint. If j+1 < 15, concatenate
  slot_more and resume_steps with d.base, d.hi, d.ix, d.paid.
  The witness is (restored (resumed (atResume y))).setPC
  (guardPC (i+1) (j+1)), its arrival is .steps run (.next rfl),
  and guard_cut d.ok gives C there, including the inactive case.
  Otherwise choose retryTarget y with slot_steps. It has pc
  0x136c by d.paid and the failed comparison. Active would imply
  j+1 < 15 so C holds by its right disjunct. No scan reload or
  next HASH is required on this branch.
* For logCut take FailureAt' x p .owner from pc and F.pos.
  Apply Scan.write at fs with F.base, F.both and
  fs.length = j < 15 < 26. Its endpoint y is at 0x1450. Get
  both counter equalities by excluding the words from history_band.
  Apply F.carry.transfer with the returned frame and StableWord.safe.
  Construct after_write with (p,.owner)::fs, the returned pc and
  stack, i+1 ≤ 2^25, the two counters, succ_le_succ scan.order,
  the successor length, updated Both and transferred Carry. Apply
  retryCut. Prepend the write Steps to its arrival. Only the
  history is extended here. The counters already contain i+1,j+1.
* For zeroCut use caller_zero row v on the Back pc and x10 = 0.
  The returned four ordinary steps preserve all memory and x2.
  Apply moveF, then logCut at the resulting 0x8ce8, and prepend
  the four steps. For fourPath use caller_four and rejectPath
  at 0x136c. If a producer already stops at 0x8ce8 use logCut
  there, and if it stops at 0x136c use rejectPath directly.
  There is no inference from a bare 0x136c to inactivity.
* For either Reaches conclusion obtain the actual endpoint e,
  arrival and C e. Use arrival.continueWith (.next (.inl cut)).
  Remain in the original tree and mark throughout.

## Bounded composition for PaidHalt

Use the following version if proving seek termination would duplicate
the termination certificate. This version is sufficient even if
no full search cost theorem is available.

    Tick x y := (∃ c, Steps im x 1 c y) ∨
      (Issued.QueryAt im (hashInput x) x ∧
       y = writeHash x (h (hashInput x)))
    Run 0 x y := x = y
    Run (b+1) x y := ∃ t, Tick x t ∧ Run b t y

In the base case demand equality. Split Steps by their constructors
and flatten the given Arrived u h t to some Run N u t. Rejection
constructors are impossible under False. Tick is deterministic
by fetch and ordinaryStep, with the HASH case fixed by the input.
A Halt cannot take a Tick by the ECALL mode. Hence any finite
Run b x v alongside Run N x t and Halt t has b ≤ N and leaves
Run (N−b) v t, by induction on b. Flatten prefix arrivals in
the same way. Keep one explicit first instruction in each emitted
seek fragment so the flattening has positive length.

Replace seek by its bounded statement for every N, t.

    J x → Run N x t → Issued.Halt im t →
      ∃ v b, 0 < b ∧ b ≤ N ∧ Run b x v ∧
        (Zero v ∨ Four v ∨ Offer v)

For this statement keep the child, insert, reload and sweep
invariants at their interior pcs. At each reached instruction either
expose one of the three endpoints or prove a Tick and the successor
invariant. Induct on remaining N. At zero a nonendpoint invariant
would give a Tick out of a successful Halt. An ordinary branch
uses its actual comparison and a HASH uses its actual reply.
Split early failures before entering the successful extension
lemma. This bounded formulation requires safety of those interior
transitions, without any potential inequality. At each J entry
consume its first Tick before testing endpoints.

Finally prove J x → Run N x t → Halt t → Path h im True P x
by strong induction on N. Concatenate the bounded seek prefix.
Apply zeroCut or fourPath at failures. At an offer use callback
and remove its prefix from the residual Run. If J recurs, N has
already decreased strictly in seek. On selection pass the actual
v, y, Offer v, Done, selected flag, Typed y and retained equations
to the following continuation.

    selected : Offer v → Done l v y (h (query v)) →
      y.getReg .x10 = 1 → Typed y → Issued.Path h im True H y

This last interface can be supplied by the packing producer as
an arrival at T, Halt T, sig, Wire.pack sig = buf T, the equality
sig.salt.val = sa.val and successful verification of (m,pk,
Wire.pack sig). Use Result.of_pack and continueWith. A rejecting
pack branch uses rejectPath. Typed alone does not identify sig.
Lift H to P by Path.bind. Prepend the paying-to-ring and ring-to-seek
prefixes to the resulting path, handling earlier lower failures
with the corresponding fixed-tree cuts. The endpoint argument in
the first section now gives exactly PaidHalt's Result.

These are transcription targets. In particular the strengthened
ring frame, interior search safety and the successful producer
equations must still be proved on the physical code. None is a
consequence of an arbitrary FixedSegment endpoint.
