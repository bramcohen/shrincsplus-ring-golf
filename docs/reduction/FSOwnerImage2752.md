# Image obligations for the exact failure log at 2,752

Use the 65505.499 case of [longer searches](FSOwnerRedesign2752.md).
Below are proposed Lean interfaces. All snippets are statement
schemata for the new image. Primes mean simultaneous ports to that
image and the revised selector. None of these statements has been
kernel checked here. The [layout check](scripts/fs_owner_layout.py)
assembles a candidate in memory without replacing any image.

## 1. Fix the code before specializing the statements

Take im to be the signer with the extended limits, log and local
refusal exit described below. Let sub replace just the sign field
of images2752. The target byte count is 32024 + 40960 = 72984.
Use the old data and dataBase = 0xff6000. Prove

```lean
theorem valid : im.Valid sub.sizes sub.layout
theorem small : im.byteSize < MAX_PROGRAM_BYTES
theorem key_same : sub.image .keygen = images2752.image .keygen
theorem verify_same : sub.image .verify = images2752.image .verify
theorem sizes_same : sub.sizes = images2752.sizes
```

Check loaded code at every changed word. Retaining an old PC
does not transport a statement pinned to the old image. For an
unchanged interval prove equal fetched instructions and translate
the step induction up to its first exit, including any branch
leaving the interval. Recheck all computed destinations, loads
of constants and callback continuations against im.

The proposed layout leaves the 33 HASH sites and both HALT sites
in place. Change the last bitmap branch at 0x13bc to a jump to
0x8c70. On nonzero x6 go through 0x8cd4 to 0x1220. Otherwise
test the log with loop head 0x8cb8. Return via 0x8cd0 to 0x13c0
on a miss and 0x8cd4 on a hit. Change the jump at 0x1f84 to
0x8cd8 and the three jumps at 0x71a0, 0x7258, 0x7310 to 0x8ce8.
Both append routines share 0x8cf4 and resume at 0x1450.
The last 42 words are new.

**Refusal exit.** The original judge returns 4 on refusal 14.
In the installed [tree](../../generators/ht3_image_2752.py)
the callback arm of _offer propagates it. Both
[attached and owners](../../generators/sign_image_2752.py)
then reject the entire sign. A local q^14 bound on a retry
does not justify this terminal rejection in an exhaustion proof.
The proposed retry variant sends the branch after subtracting
four to miss, which sets x10 to zero before returning. This
affects only the six callback trees. The judge, screen and
keygen tree are unchanged. Each new zero must enter its actual
row's failure test, including the isolated owner test. Count it
inside the existing fourteen-refusal term. Use this version
throughout the proof below. Keeping the original halt instead
requires a separate early-failure bound or exclusion on good keys.

**Checked local exits.** On `SignerLog.image`,
[Row.refused](../../src/SignLogRefusal2752.lean) starts at the
subtract-four instruction with x10 = 4, x3 restored and the caller
link saved at mem[x3]. Five instructions return with x10 = 0.
Four more skip the caller's reject and success arms and reach the
failure handler with memory unchanged. This is the pre-write cut of §4.

| Row | Subtract four | Saved link | Handler | Steps from handler to retry |
| --- | --- | --- | --- | ---: |
| HT0 | 0x3da8 | 0x1f74 | 0x8cd8 | 13 |
| HT1 | 0x48bc | 0x1e10 | 0x143c | 5 |
| HT2 | 0x53c0 | 0x1c88 | 0x142c | 4 |
| Owner 4 | 0x7bc8 | 0x7190 | 0x8ce8 | 12 |
| Owner 5 | 0x83ac | 0x7248 | 0x8ce8 | 12 |
| Owner 6 | 0x8c10 | 0x7300 | 0x8ce8 | 12 |

[Row.retry](../../src/SignLogRefusalRetry2752.lean) continues to 0x1450
with x2 = 0x18d0, preserving mem[4320] and all words outside the two
bitmaps and the 27 log words. HT1 and HT2 require the saved pointer in
the respective bitmap. They OR the saved mask into the pair byte or
set the third-coordinate byte to one, preserving all 27 log words.
HT0 and the owners require count < 26 and append the branch or owner
key computed from mem[4320]. Reaching the six cuts with the saved
values, identifying the packed point and establishing the new history
invariant of §3 remain separate obligations.

## 2. Selector, memory and scan

Use Place, Stage, History and St from
[Digest rates](../../src/Uniform2752DigestRates.lean),
[Loop](../../src/Uniform2752Loop.lean) and
[Paid bridge](../../src/Uniform2752PaidBridge.lean).
The executable history check imports the deterministic
[selector](../../src/Uniform2752PhysPick.lean), its
[result type](../../src/Uniform2752PhysKind.lean) and
[width](../../src/Uniform2754CallsWidth.lean). The
[selector bounds](../../src/Uniform2752PhysSelect.lean) use the same
definitions. Checking `SignLogSkip2752` through the bitmap and failure
log does not require the generated cost tables.

For p = (a,b,c,d) define pos p = a + 512*(b + 1024*(c+512*d)).
Use Nat for the following keys and prove the Word conversions exact.

```lean
def branch (p : Place) := 2 * (pos p / 512)
def leaf   (p : Place) := 2 * pos p + 1
def entryKey : Place × Stage → Option Nat
  | (p,.first) => some (branch p)
  | (p,.owner) => some (leaf p)
  | _ => none
def keys (fs : History Place) := fs.reverse.filterMap entryKey
def excluded (fs : History Place) (p : Place) :=
  Digest.blocked fs p ∨ branch p ∈ keys fs ∨ leaf p ∈ keys fs
noncomputable def select' (m : Mark) (fs : History Place) (a : BitVec 256) :=
  (Digest.pick m a).filter (fun p => decide (¬ excluded fs p))
theorem branch_eq (p q : Place) : branch p = branch q ↔ p.2 = q.2
theorem leaf_eq (p q : Place) : leaf p = leaf q ↔ p = q
theorem excluded_iff (fs : History Place) (p : Place) :
    excluded fs p ↔ ∃ f ∈ fs, addr f.2 p = addr f.2 f.1
```

Here addr projects to d, (c,d), (b,c,d), p at third, second,
first, owner respectively, with the address type indexed by stage.
Use classical decidability in select'. Radix bounds give pos < 2^37
and each key < 2^38. Parity separates the two key classes.
The reverse is needed because Loop prepends but memory appends.

For i from 0 through 26 take L i = Word.ofNat (0x58200+8*i)
using BitVec.ofNat 64. Write mem for Bitmap.mem of a state, and
read m i for m at L i with its Outside proof. Use the predicate

```lean
def LogInv (fs : History Place) (m : MemoryProjection) :=
  (keys fs).length ≤ 26 ∧
  (read m 0).toNat = (keys fs).length ∧
  ∀ i : Fin (keys fs).length, (read m (i.val+1)).toNat = (keys fs).get i
def Both (fs : History Place) (m : MemoryProjection) :=
  Bitmap.inv fs m ∧ LogInv fs m
theorem initialLog (i : Input sub.sizes .sign) :
    Both [] (Bitmap.mem (initialState sub .sign i))
theorem log_preserved (ok : LogInv fs (Bitmap.mem s))
    (frame : ∀ i ≤ 26, t.getMem (L i) = s.getMem (L i)) :
    LogInv fs (Bitmap.mem t)
```

MemoryProjection is the type of Bitmap.mem s. Initial zero follows
from the loader. Also prove preservation to first scan, since the
probe uses that zero instead of an explicit clear. The new words
end before 0x582d8 and are disjoint from both aligned bitmap
regions, saved heap, count and mark tables, payload and RetryWord.
Extend [VisitData.inv](../../src/SignVisitData.lean) by LogInv,
keeping the original saved data. Extend its frame obligations to
every scan, launch, HASH reply destination, prefix exit and retry.
The tracked part of the log may grow only in the two append routines.

Use [Live.history](../../src/SignHistoryPath.lean) with these
replacements. The local lemma from 0x13bc should be

```lean
theorem logCheck (live : Live' z h mark inv' (n+1) (k+1) st s)
    (pc : t.pc = 0x13bc) (adv : Advanced s t i a)
    (args : Arguments t a p) (saved : BitmapRegs t p)
    (low : ((t.getMem 4160).toNat % 512) = p.1.val)
    (row : ¬ Bitmap.third st.1 p)
    (bit : t.getReg .x6 ≠ 0 ↔ Bitmap.second st.1 p) :
    ∃ j, j ≤ 170 ∧ ∃ u, Steps im t j j u ∧
      ((excluded st.1 p ∧ u.pc = 0x1220 ∧ Advanced s u i a) ∨
       (¬ excluded st.1 p ∧ Paying s u i a p))
```

BitmapRegs is the row, pair and bit equalities of Paying.
Require also that the current reply at 4160 has low nine bits
p.1.val, from pick and adv. The first 18 instructions from 0x8c70
construct both keys if the count is nonzero. At iteration j the
cursor is L j, the remaining count is length−j and no earlier
entry matched. Each iteration costs at most six instructions.
The initial jump and final jump give 1+18+6·25+1 = 170.
Only x5,x6,x7,x21,x22 may change. Thus Live.history' can use
307 instead of 137, select' instead of select and Both in Records.
A hit advances only the digest index and tape, including the
last-fuel case. The existing reload at 0x1220 is essential.

## 3. Local failure and retry

### Capped signer

[LogCap.ScanAt.failed_memory](../../src/SignLogRetryMemory2752.lean)
checks all four handlers on `SignerLog.image`. `refused_memory` starts
at any of the six status-four sites and includes nine dispatch steps.
The handlers take at most 13 ordinary cycles, or exactly `r.extra`
after dispatch. Neither path spends a HASH block.

At 0x1450 the retry reads the advanced paid count `j` first. With
`j = 15` it closes by rejection in 6 cycles without needing a saved
index. Otherwise the helper at 0x3bd4 sets the bound for the advanced
index `i`. If `i + 2^21 * j ≥ 2^25`, rejection takes 40 cycles from
0x1450. A continuing retry reaches 0x1238 in 37 cycles.

The caller supplies the prior scan, tape prefix and stable projection,
plus the saved values and a `MemoryFrame` at the failure site. This
frame requires the stack, the advanced counters read by the retry and
an unchanged bitmap and log. Only a continuing retry needs valid
count tables and agreement on `SavedWord` and the projection's support.
The next scan records the failed stage, extends the tape by the current
answer and retains the projection. `failed_saved` keeps the same HT3
tree and its 822 records. Given the original `Chosen` witness,
`failed_visit_data` also recovers both count tables and the menu.

### Original specification for the earlier signer

Use [FailureAt](../../src/SignHistoryRetry.lean) unchanged on
third and second. On first and owner require respectively PC
0x8cd8 and 0x8ce8 and (t.getMem 4320).toNat = pos p.

[Keys.decoded_position](../../src/SignLogStoredPosition2752.lean)
proves this saved-value condition for first and owner failures.
It needs `Stores.Decoded` and agreement with the decoder at
`mem[4320]` alone. `Keys.ht2_position` establishes the equality at
the HT2 call using the checked HT3 walk. Preservation through
the rest of the failed tree, including menu callbacks, remains
to be proved.

For x2 = 0x18d0 the append handlers load this word at x2 − 2032.
Given the preserved word and a valid log with a free slot,
`Keys.decoded_branch` and `Keys.decoded_owner` identify the key
written to that slot and prove the updated log invariant.

Let Region' be Bitmap.Region or
membership in the 27 addresses L i.

```lean
theorem write (site : FailureAt' t p f) (base : t.getReg .x2 = 0x18d0)
    (ok : Both fs (Bitmap.mem t)) (room : fs.length < 26) :
    ∃ j, j ≤ 13 ∧ ∃ u, Steps im t j j u ∧ u.pc = 0x1450 ∧
      u.getReg .x2 = 0x18d0 ∧ Both ((p,f)::fs) (Bitmap.mem u) ∧
      ∀ x, ¬ Region' x → u.getMem x = t.getMem x

theorem failed (live : Live' z h mark inv' (n+1) (k+1) st s)
    (site : FailureAt' t p f) (base : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25-n))
    (keep : ∀ x, RetryWord x ∨ Region' x ∨ VisitData.region x →
      t.getMem x = s.getMem x) :
    let a := h (SaltWire.index z h (2^25-(n+1)))
    let next := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece im h (after' z h mark inv' n k (.retry next)) t 0
```

[Scan.write](../../src/SignLogWrite2752.lean) checks the write above
on `SignerLog.image`. Its `Both fs s` combines the bitmap invariant on
`Bitmap.mem s` with the log invariant on the same machine state.
The saved pointer and mask identify the updated bitmap cell, while
`mem[4320]` identifies the point on the two append paths.
`Both.record` shows that the new state represents `(p,f) :: fs`.
`Scan.write_refusal` also proves this from each of the six
status-four cuts in §1. The caller supplies the saved values and
`fs.length < 26`. The proof stops at 0x1450, before the retry
counters are tested.

Check 4,5,13,12 instructions at third, second, first, owner.
In the last two cases the writes are exactly L 0 and L (length+1).
The local frame is stronger than the displayed conclusion.
Derive room from Live.length and k+1 positive. Port
Live.retryJoin with this frame. At zero slots or zero remaining
fuel the path closes by rejection, with no live successor.
Otherwise it reloads the saved values and enters the next scan.
These cases also explain why an unconditional next-state lemma
at 0x1450 would be false.

[Scan.retry_segment'](../../src/SignLogJoin2752.lean) and
`Live'.retryJoin` describe the earlier 26-visit signer. Its bounds
from 0x1450 were 6 cycles at slot exhaustion, 35 at salt exhaustion
and 32 on a live resume.

### Failure and refusal on the capped signer

[LogCap.ScanAt.failed](../../src/SignLogFailed2752.lean) joins the
history write to the retry decision on the installed capped signer.
The previous scan has `fs.length = j < 15`, so the 26-entry log has
room. The caller supplies the salt tape prefix, the advanced paid
count, the salt index if a slot remains, valid count tables and
preservation of the saved words and history through the failure site.

The retry rejects if `j+1 ≥ 15` or `(i+1) + 2^21*(j+1) ≥ 2^25`.
Otherwise the next scan has indices `i+1, j+1`, both history
representations for `(p,f) :: fs` and a tape extended with answer
`i`. The bound is 53 ordinary cycles, allowing 13 for the write,
37 through the retry guard and 3 for rejection.

`LogCap.ScanAt.refused` starts at any of the six local status-four
cuts in §1. Its bound is `9 + r.extra + 40` ordinary cycles.
Neither path uses a HASH. Reaching these cuts from the paid prologue
remains a separate obligation.

## 4. Paid path and actual charge

Keep the three old upper searches in the order HT2, HT1, HT0.
Use the revised rows, not the old [Work.price](../../src/SignVisitLower.lean)
arithmetic. In particular 3316765 includes **all** old upper
offers and five first-tip calls. Replacing it by 3518245 gives
a hard bound with the new offers. Neither constant can be used
as a debit on every successful visit. Bypass
[SearchTasks](../../src/SignLoadedVisits.lean) at its
[PaidOnly](../../src/SignHistoryPath.lean) conclusion or port
the continuation argument with prefix-dependent credit.

The five calls above include one first-tip query on each tree
and a second one on HT1 and HT2. From the first reply,
[TipReply.finish](../../src/SignLogExtraTip2752.lean) checks the
log image through the start of insertion. HT0 takes 13 ordinary
instructions and 16 cycles. HT1 and HT2 prepare the next packet
in 15 instructions, issue one more block and then parse its reply,
for 29 instructions and 161 cycles in total after the first reply.
`Path.prefix` retains the optional query in order. The saved index
and all memory outside the packet and reply are unchanged.

Define a deterministic Visit record from one table, decoded
launch and mark. Store the actual requests and replies, selected
links and the outcome at every reached stage. Use a list in
execution order with no entries after the first miss. Give it
a debit body equal to the sum of reached stage charges and the
final allowance 154 on issue. The record may conservatively
extend a truncated machine prefix. Define done v to be issue
for four successes and retry of the true missed stage otherwise.
For this record prove the following facts.

* For each reached nonroot site, the first list is the alternating
  pair prefix with the stated cap and the completed pointers are
  the filtered continuation. The first pass appends at most cap,
  the second adds at most cap internal hashes. For a tip the
  second pass reuses pointers. Prove this for every interruptible
  prefix, including partial appends and the x26 veto. Require
  complete child linkage, whole-value comparison and absence of
  a fresh HASH on reuse. Each issued offer decrements exactly
  once even at the last slot. The judge tests the current carry
  and current rank screen. A callback 4 immediately yields a
  local miss without another offer.
* Port [owner count](FSOwnerCount2752.md) and
  [second pass](FSOwnerSecond2752.md) with the new capacities.
  Prove the enlarged list ends below **0x800000**, the first
  mark buffer, in addition to the data bound. Recheck all
  shifted addresses, link copies, alignment, counter increments
  and disjoint stores. For the unchanged HT1 and HT2 use their
  original shapes. The critical enlarged end is HT0 at 0x77e980.
  [Arena.totals](../../src/SignLogArena2752.lean) gives the three lower
  endpoints, exclusive. HT2 uses 101,064 slots through 0x7b0840, HT1
  uses 101,520 through 0x7b8880 and HT0 uses 98,224 through 0x77e980.
  Each slot uses two 32-byte records and two 4-byte indices. The proof
  checks row separation, alignment and room after 32-bit truncation.
  [Arena.select](../../src/SignLogArenaRows2752.lean) checks every row
  test and assignment on the log image, including the HT0 capacities
  11,800 and 2,540.
  [Arena.select_store](../../src/SignLogArenaWrite2752.lean) runs from
  the first test through the common stores, with x9 advancing to the
  next row. The child and tip arms and the complete initialization
  loop are separate obligations.
  Include preservation of the log, position, heap, reply and
  paid words on the appropriate paths. At an upper success
  prove the next target is the selected opposite-tip residue,
  and that reveal reads the saved marks with no hash.
* Count the lower setup and actual first tip once per reached
  stage. Debit one per single request, two per double tip when
  both are made, one per offer, plus the owner fixed rows,
  actual cache misses and joins. Include the owner reserve and
  optional replay as in the redesign. A terminated visit pays
  no unreached setups. At issue prove the selected openings
  and fields pass the unchanged packing checks and verifier
  for the associated key on the same h.

[Insert.first_landed](../../src/SignLogHeapInsert2752.lean) proves
the first lower tip insertion on the capped log image. The initial
heap and the state after descent give `Tip.Vacant` and show that
the parent differs from the root. The 17 store instructions take
32 cycles. The append call reloads START and returns in five more
instructions. Equal pointers let the twin test, END update and
return to seek take four more, for 26 instructions and 41 cycles
in total. `Tip.SavedAt` records the full 32-byte entry, the advanced
cursor and unchanged memory outside the entry and header word.
The call leaves `appendPC l + 4` in x1. Later appends with possible
twins require a separate scan.

The local path targets can be written as follows. Calls v is
the list of full inputs in the completed record, and TraceTo
is the path relation of VisitData.Path annotated with that list
and the real terminal or return PC. Prefix comparison uses full
requests, not their replies or projections.

```lean
theorem bounded (r : Realizes h start p v) :
    (calls v).length ≤ body v ∧ body v ≤ 8278795
theorem oneBlock (r : Realizes h start p v) :
    ∀ q ∈ calls v, q.blocks = 1
theorem payPrefix (r : Realizes h start p v)
    (run : TraceTo im h start t qs) (within : BeforeVisitExit run) :
    qs.IsPrefix (calls v)
theorem decision (r : Realizes h start p v)
    (run : TraceTo im h start t qs) (exit : FirstVisitExit run) :
    qs = calls v ∧
    match v.result with
    | .inl f => FailureAt' t p f
    | .inr bytes => Halt im t ∧ outputBytes t = bytes
```

Here start is the paying PC. End the failed prefix **before**
the bitmap or log write. End an issue at its HALT instruction.
Require existence of Realizes from every reachable Paying and
Data state, along with termination to that exit in the unlimited
model. For the bound use HT hard factors with exponents
2100739, 2210765, 1870411 and owner at most 2096726. The sum
with 154 gives the stated limit. For each terminal code prove
the correct status and all retry premises of §3. For each
closed or truncated branch retain the cost of its prefix.

In [bridge2](../../src/Uniform2752PaidBridge.lean) replace the
job's selector by select'. Compute v at the current overlay and
derive both the visit and its charge from it. Equivalently take
a tariff indexed by the fixed exterior, with a proof that the
selected body depends only on that exterior and current inputs.
An unindexed fee p a cannot be justified by averaging over fresh
table entries. Store the new answer in the tape at pos n, use
the real index and count the scan once on every branch.

[SignLogSaltFrame2752](../../src/SignLogSaltFrame2752.lean) checks the
scan on `SignerLog.image` from `Ready` at 0x1238 through the HASH reply.
With the seed retained and the tape visible, `scan_refresh` records
one query at the original index and reads back the fresh digest at 4160.
For a selected place, `selected_frame` identifies the rest of
`Loop.issuedOf` with the comparison visit's ordered calls, assuming
`RunCovers` on that visit. The trace transfer in
[Uniform2752IssuedFrame](../../src/Uniform2752IssuedFrame.lean)
preserves repeated calls and every answer.

[SignLogSaltParse2752](../../src/SignLogSaltParse2752.lean)
continues the scan through the 36 ordinary instructions after the reply.
`parse_comparison` reaches the same state at 0x12fc on both refreshes
with the original single query and a total of 66 ordinary cycles.
The parser preserves all reply memory, including the four digest words.

[SignLogSaltTarget2752](../../src/SignLogSaltTarget2752.lean)
follows both refreshes through 23 target instructions and the digest
comparisons. `target_comparison` reaches a common state with one HASH
and `101 + ticks a` ordinary cycles. The PC is 0x1364 exactly on
`Digest.pick mark a = none` and 0x1360 on a match.

The [target proof](../../src/SignGateTarget.lean) uses the scan's
register setup. When the quotient test passes, `TargetReads` requires
one lookup word and the selected token. If it fails, the machine still
performs both loads, but neither value needs a premise. A match still
has to pass the history checks before a paid visit.

[SignLogSaltHistory2752](../../src/SignLogSaltHistory2752.lean)
follows both refreshes through that decision. A target miss needs no
coordinate, bitmap or log premise and takes two more cycles. On a match
the coordinates determine a row byte. A clear row leads to a pair-bit
test. The image reads the failure-log count only if both tests pass.
Rejection restores the scan registers. Both kinds of skip advance x25
once and reach 0x1238 or, on the last salt, 0x136c. A selected place
reaches 0x13c0 with the row, pair and bit registers of `Paying`.

`history_comparison` keeps the single query on both paths.
`HistoryExit.issued` identifies it as the whole `jobPhys` trace on a skip.
On selection the rest of the model trace is the chosen visit's ordered
calls.

[SignLogSaltAttached2752](../../src/SignLogSaltAttached2752.lean)
continues the selected path for 310 ordinary instructions (424 cycles)
to the tree walk at 0x1b48. `attached_comparison` reaches the same
state on both refreshes. Only the scan HASH has been issued. The
[paid prologue](../../src/SignLogAttached2752.lean) needs the state
pointer and paid count alongside the scan and selected arguments.
The bitmap, coordinate limits and all 27 log words survive its stores.

`attached_issued` identifies the two salt words at 0x70000 and 0x70008
and the four digest words at 4160 with the salt and digest supplied to
the model's visit. Its suffix of calls still needs a machine trace
starting at the tree walk.

```lean
theorem feeSkip (none : select' mark st.1 a = none) :
    model.charge n k st a = 1 ∧ model.visit n k st a = .skip (st.1, updated)
theorem feePaid (live : Live' z h mark inv' (n+1) (k+1) st s)
    (read : a = h (SaltWire.index z h (2^25-(n+1))))
    (pick : select' mark st.1 a = some p)
    (pay : Paying s t (2^25-(n+1)) a p) :
    ∃ v, Realizes h t p v ∧ model.charge n k st a = 1 + body v ∧
      model.visit n k st a = done st.1 updated p v
theorem paidOnly : PaidOnly' z h mark inv' model
```

[The paid visit decision](../../src/SignLogVisit2752.lean)
uses the same hidden hash and history as `bridgePhys`.
`Live'.seen` shows that one tape update restores every salt answer
through the current index. It puts no constraint on later tape
entries. Under `LocalStep`, `Live'.selected_visit` identifies the
decision with the visit on the actual hash. A failed visit prepends
its stage and keeps the updated tape. A successful one issues.

`paid_of_visits` reduces the machine obligation to these two
outcomes. It still needs locality, a fee covering the salt, and the
execution from the paying PC with the remaining allowance. It
does not derive the visit fee from an average.

Bind model to the hidden hash of h and matching input. For
feeSkip require the same live counters and actual read, or prove
the overlay identity for arbitrary tape answers. updated is the
single Function.update of st.2. Use paidOnly with the original
quantifiers and select', im, inv' substituted. Compose feePaid
and the charged path using §3 at every miss. On issue after' is
False and Piece closes. No equality between a table-averaged
debit and the physical charge is needed.

## 5. Cuts and resampling supplied to the budget writer

From the initialized root, [RootPath.first_hash](../../src/SignLogRootPath2752.lean)
reaches the first lower HASH on `SignerLog.image` in 193 ordinary
instructions on HT0 and HT2, or 211 on HT1. The [seek proof](../../src/SignLogRootSeek2752.lean)
checks both layouts against the installed [capped windows](../../src/SignLogHeapSeek2752.lean).
The first descent branches before the call at instruction 38.
The [packet proof](../../src/SignLogPacket2752.lean) uses the saved
tree index and all nine limbs of the first three records to identify
the exact eight input words. It also checks which memory locations
remain unchanged during packet preparation and the reply. This result
assumes room, links, inactive cursors and the packet data at root
entry. It stops before the HASH itself.

The first cut below is needed on both images. For the old one
it supplies the exact lower count in [Owner order](FSOwnerOrder2752.md).
For the new one it supplies the setup component of feePaid.
Read FirstTip as the launch-to-first-tip relation *before the
first tip HASH*, for the actual request and table.

[TreeCall.to_leaves](../../src/SignLogLowerCall2752.lean) takes five
ordinary instructions from each lower call to its leaf builder on
`SignerLog.image`. Starting just after the caller's JAL takes four.
[TreeCall.start](../../src/SignLogLowerFrameUncapped2752.lean) takes ten more
from the builder's return to the start of heap initialization.
These two intervals make no HASH calls. The loaded counter is 1,328,199
on HT2, 1,090,041 on HT1 and 1,100,000 on HT0. Only the first two
agree with the original port setup.

The return condition follows from the builder's return PC, stack and
protected memory. The resulting frame retains the caller link, tree
index, position at 4320, bitmaps and all 27 log words. The leaf run
itself, heap initialization and descent still require separate execution
proofs to get from the caller to the first tip.

```lean
theorem fullBuild (req : Request' A old d p n b l s)
    (run : FirstTip im h l s u qs) :
    ∃ x t k c, LowerFrames.Leaf' l (resultPC l) s x ∧
      Exact' h x t k c (LowerLeaf.All.blocks l) ∧
      Built' l h x t ∧ c ≤ LowerLeaf.All.cycleBound l ∧
      qs.length = LowerLeaf.All.blocks l
theorem ownerSites (r : OwnerTrace im h start exit pcs) :
    ∀ pc ∈ pcs, IsHashCall im pc →
      pc ∈ [0x6b54,0x6c04,0x6c68,0x70a4,0x7110,0x6fbc,
            0x7934,0x8118,0x897c,0x2130]
theorem lowerApart (r : ReachedUpper im h p qs) :
    ∀ q ∈ qs, q ∉ ownerRegion p
theorem priorApart (r : ReadyHistory h fs) (hp : ¬ excluded fs p) :
    Disjoint (locked fs) (ownerRegion p)
```

[SignerLog.Leaf.build](../../src/SignLogLeafBuild2752.lean) proves the
leaf-builder part of `fullBuild` on `SignerLog.image`. It starts at the
builder entry with x2 equal to 0x18d0. The return through x1 preserves
the link, stack pointer and [protected memory](../../src/LowerLeafRanges.lean),
including both bitmaps, the log and the saved caller words at 0xb2000
and 0xb2008. The group cuts retain the triples and selected marks.

| Layer | Entry PC | One-block HASH calls | Cycle bound including HASH |
|---|---|---|---|
| HT2 | 0x5420 | 570,411 | 124,854,769 |
| HT1 | 0x491c | 917,683 | 211,107,625 |
| HT0 | 0x3e08 | 570,411 | 124,854,726 |

The [instruction check](../../src/SignLogLeafWindow2752.lean) covers the
builder and its helper. The [step proof](../../src/SignLogLeafSteps2752.lean)
uses a zero link on the installed image to rule out a fetch after the
return. It restores the caller's link throughout the new run and tracks
the helper's return through x31. `Trace.prefix` keeps the queries in order.
`Trace.fixed` exposes their cost to a paid continuation. The launch before
builder entry and the descent from its return to the first tip remain
separate from this proof.

The counts and bounds come from
[All.build and prices](../../src/LowerLeafBridge.lean). To complete
`fullBuild`, identify the builder segment of the given run and show
the launch and initialization on either side cost zero HASH.
The second tip call belongs to search. For truncated
prefixes only claim an upper bound up to the executed cut.
In ownerSites start at 0x69cc and end at the current failure
join or terminal instruction. IsHashCall excludes HALT.
Prove using the reachable control graph with link and return
invariants, including callbacks and the packer. In particular
neither 0x268c nor 0x2c54 is an owner offer. The lowerApart
set consists of full oracle inputs including the callback channel,
not RAM indices. Check the actual header disjointness in
[Owner coupling §1](FSOwnerCoupling2752.md), then use
fresh_positions and upper_unique and the fact that every previous
owner position in a live history ended in a failed attempt.

[SignLogTracePrefix2752](../../src/SignLogTracePrefix2752.lean)
compares cuts on a fixed image, hash function and starting state.
The shorter query list is a prefix of the longer one, even with
different stopping predicates and weakened bounds. `TEnd.contains`
and `TEnd.blocks_le` give the prefix and actual block bound against
either HALT. `TPrefix.eq_calls` identifies the trace of a mirror at
equal query counts. This requires equality of list lengths, which
does not follow from equality of block allowances.

For a failed record at p with first failed judge index i, lock
exactly the blocks at indices 3 down through i, in addition to
common data and earlier locks. In particular do not lock lower
unreached searches. Keep the digest tape separately. Supply
[RunJobAvg](../../src/Uniform2752FreshVisitAvg2.lean) with job'
and this locked function. For each live cell prove seed_locked,
safe, grow, ready_next, ready_length, move_covers and fresh_covers
with these choices. Require ReadyHistory to include actual
earlier exits, their successful prefix links and the retained
table agreement underlying those exits. A length bound on a
list of arbitrary alleged failures is insufficient.

Let r be the number of leading locked stages at an eligible p.
Then r ≤ 3 and the remaining fresh tail starts at i = 3−r.
The following are the required pointwise and expectation forms,
using body without the one scan charge. Yᵢ(w,u) uses the true
width factor in the redesign recurrence in place of Z.
Here E is the uniform mean over the unretained blocks at fixed
ready history and digest. R is blockRate BUDGET_SIGN.

```lean
theorem replay (j : Fin 4) (seen : j.val > i) :
    stage v j = some (priorSuccess j) ∧ debit v j ≤ hard j
theorem stagePrice (fresh : freshStage i) (x u : ℝ)
    (hx : 1 ≤ x) (hu : 1 ≤ u) :
    E (fun v => R ^ debit v i * (if missed v i then u else x))
      ≤ successFactor i w * x + failFactor i w * u
theorem paidPrice (eligible : select' mark fs a = some p) (hu : 1 ≤ u) :
    E (fun v => R ^ body v * (if isRetry v then u else 1))
      ≤ Y i w u * repeatedFactors i
```

Take replay under the corresponding selected digest and fixed
prior agreement. stagePrice is conditional on reaching that
stage with its actual input, before exposing its fresh block.
Use the new two-prefix bound at indices 0 and 1, the strict fresh
laws at 2 and 3. The owner factor includes the fixed build.
Use one-block admissibility and the exact screened offer count
for every carry. RepeatedFactors is the product of Hₖ at k > i.
The successful prior record fixes the choice, but all of its
physical calls are charged again. Integrate the fresh continuations
from owner outwards with terminal x = z₇, then the deterministic
prefix. This supplies paidPrice without assuming independence
of the selected nonce and carry.

Replace the binary fresh/old split in
[DigestStep.Plan.Budget](../../src/Uniform2752DigestStep.lean)
by this four-case estimate and skip. The history union estimates
use the three address projections with factors m₂,m₁,m₀.
Price the whole scan by zr times the skip contribution and paid
mean. Apply the resampling identity on each actual prefix cell.
The table pointwise fee bound and the conditional average are
different statements. A pointwise bound by the mean is unnecessary.

## 6. Outputs and checks

Target the following results for the **same** im, h and driver.

```lean
theorem dominates (sk : SecretKey) (m : Message) (h : Hash) :
    (evalWithAnswerFn h (sub.run .sign (sk,m))).compressions ≤
      PaidSign.count z h (2^25) 26 model
theorem goodExit (good : evalWithAnswerFn h (lost sk) = false) :
    (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
      exhausted (driver job' m z (2^25) h) (2^25) 26 [] (fun _ => ()) = true
theorem room : plan.cycles (2^25) 26 < CYCLE_LIMIT
```

Take z = initialState sub .sign (sk,m). For dominates use
paidOnly, the setup comparison including one seed and
[Marked](../../src/SignGatePaid.lean) with the new selector.
Supply the fixed finite domain and average moment separately
to [AverageSign](../../src/SignAverageMoment.lean). For goodExit
also supply the key-event coverage of setup, absence of other
rejects and the strict cycle bound. Use the form of
[Ends](../../src/SignVisitPrefix.lean) with the actual x25 scan
index, x26 limit at scan and memory PAID, transferring through
reload on retry. The specialized x18,x19,x20 assignment in
[Counter](../../src/SignCounterSteps.lean) is unsuitable here.
One can prove goodExit directly by induction on remaining
scans with the memory count. The 170 scan and 13 append
instructions are ordinary costs. Recompute ordinary bounds
for the larger pair loops, completion, filtering, callbacks
and setup as well. The block moment alone cannot prove room.
For security separately supply correct issued bytes and the
first-present argument with the revised recorded zeros.

Run from the repository root

    python3 -I -B docs/reduction/scripts/fs_owner_layout.py

The proposed code SHA-256 is
`955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5`.
There are 54 changed old words including the six local-refusal
branches. The checker compares HASH and HALT locations, the
unchanged payload, status-4 returns at all six sites and 936
synthetic log paths, including the 26th slot. It also checks
the old owner loss calculations. These tests do not establish
the reachability, execution or distribution lemmas.
