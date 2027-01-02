# A5 statement sheet for the installed traversal

Pinned to 2a90ec48e for SignLogHeapSearchDet2752 and the indexed
signer. Use SignLogInstalledGridA5Trace2752 for the budgets and
case analysis. This is a set of proposed Lean types on paper.
Each name ending in Goal defines the proposition to prove, with
the intended theorem name obtained by dropping Goal. Definitions
are part of the proposed interface. No declarations here have
been elaborated or built.

## 1. Miss discriminator and heap permissions

Work alongside SignLogHeapSearchDet2752. Import SignLogTarget2752
for permissions. Keep the context and opens from SearchDet.

```lean
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open scoped Classical
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages (permitted)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)

def judgeIndex : Layer → ℕ
  | .ht2 => 3
  | .ht1 => 2
  | .ht0 => 1

def treeNumber (p : Place) : Layer → ℕ
  | .ht2 => p.2.2.2.val
  | .ht1 => p.2.2.1.val + 512 * p.2.2.2.val
  | .ht0 => p.2.1.val + 1024 * (p.2.2.1.val + 512 * p.2.2.2.val)

def heapAllowed (p : Place) (l : Layer) (zs : List Query) : Prop :=
  ∀ q ∈ zs, permitted (SignerLog.Scan.TargetStages.addr (judgeIndex l) p) q

def phaseAllowedGoal : Prop :=
  ∀ (p : Place) (l : Layer) (I : Inputs) (h : Hash) (c : Config)
    (s : MachineState),
    I.tree.toNat = treeNumber p l →
    PhaseReal l I (RootHit l I) c s →
    heapAllowed p l (queries l I h c)

def taggedEnd (l : Layer) (I : Inputs) (H : Heap) (t : MachineState) : Prop :=
  (H.active ≠ 1 ∧ Realizes l I H t ∧ t.pc = LogHeads.missPC l) ∨
  RootHit l I H t

def taggedReal (l : Layer) (I : Inputs) (Inv : Heap → Ledger → Prop)
    (c : Config) (s : MachineState) : Prop :=
  Real l I (RootHit l I) Inv c s ∧
  (c.phase = .stopped → taggedEnd l I c.H s)

def taggedStepGoal : Prop :=
  ∀ (l : Layer) (I : Inputs) (h : Hash) (Inv : Heap → Ledger → Prop)
    (c : Config) (s : MachineState),
    Books l Inv → Real l I (RootHit l I) Inv c s →
    c.phase ≠ .stopped →
    let d := succ l I h c
    ∃ t k, taggedReal l I Inv d t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (queries l I h c) ∧
      k + c.L.steps ≤ d.L.steps

def taggedSearchGoal : Prop :=
  ∀ (l : Layer) (I : Inputs) (h : Hash) (Inv : Heap → Ledger → Prop)
    (H : Heap) (L : Ledger) (s : MachineState),
    Books l Inv → AtSeek l I H s → Inv H L → Shape l H none →
    let c : Config := ⟨H,.seek,L⟩
    ∃ n t k, ((succ l I h)^[n] c).phase = .stopped ∧
      (∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped) ∧
      taggedReal l I Inv ((succ l I h)^[n] c) t ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k (trail l I h c n) ∧
      k + L.steps ≤ ((succ l I h)^[n] c).L.steps ∧
      ∀ p : Place, I.tree.toNat = treeNumber p l →
        heapAllowed p l (trail l I h c n)

end Alias29.U2752.LogHeap.Logical.Traverse
```

* **phaseAllowed** is by cases on c.phase. At tip use the seekCase
  equation to select the leaf arm of LowerFrames.header. In
  tipWordsH the nonce and high limbs do not affect the low 16
  bits. For the second call the cleared upper bits and addition
  of 2048 give kind 9. MatchAt.join selects the other arm in
  pairWord and gives kind 2. All three have I.tree in word one.
  Expand query_word, classifyQuery, kindRow, htOfKind and treeAddr
  as in A5Trace §2. Every other queries list is empty. No
  randomness or equality of unrelated memories is required.
* **taggedStep** opens det_seek_step and det_match_step at their
  stopped returns. In full, substituting H.active=1 into seekCase
  contradicts full. In the failed Fresh arm use MatchAt.two.
  Both retain H. In det_root_row_step and det_root_resume_step
  keep the RootHit already constructed. In every other case
  unfold succ to contradict the stopped premise or retain that
  same root hit. The physical witness must be the one supplying
  the prefix. This does not follow from weakening Det afterwards.
* **taggedSearch** needs one finite induction. Obtain n and the
  first-stop equations from search_det, dropping its endpoint
  witnesses. For every m≤n construct the prefix to iterate m
  with taggedReal, accumulated steps and heapAllowed on trail m.
  At m=0 the phase is seek. At a successor use minimality,
  phaseAllowed, taggedStep, Prefix.trans and TracePrefix.trans.
  The trail snoc equation follows by induction on m generalizing
  c from its defining cons equation. Use List.mem_append for the
  permission. At n retain all projections. Applying this twice
  gives the same n by minimality in both directions, hence the
  same final heap. A mixed outcome contradicts RootHit.act.
  This avoids changing the old PhaseReal for other clients.
  The step inequality still needs the independent ledger upper
  bound of A5Trace §3.

## 2. Per-query permission up to termination

The rest of this note uses a single namespace. Import the modules
containing choice_pair, paid_search, PairedStop.choice, owner_cut,
IndexedBootPaths, IndexedReports, IndexedPaths, PathCalls,
SignHeadEarlier, SignHeadTopInputs and the preceding declarations.

```lean
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Alias29.U2752.Signer.Scan
open Attached (Layer lower markValue revealSteps advanceCost)
open Attached.Route (Request Following Handed HeadTrail row HeadFrame)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752
open Uniform2752.Asked (calls)
open Issue (Prefix TracePrefix Endpoint Ready treeRun ownerStop haltRun)
open Alias29.Contest.SaltWire (Salt)
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.LogCap (HasCounts)
open Alias29.U2752.LogHeap.Logical.Traverse (judgeIndex)
noncomputable section

def good (h : Hash) (C : MachineState → Prop) (a : Addr)
    (s t : MachineState) (e : ℕ) : Prop :=
  Prefix image h C s t e ∧
  ∃ zs, TracePrefix h C s t e zs ∧ ∀ q ∈ zs, permitted a q

def goodTransGoal : Prop :=
  ∀ h C a s t u i j, good h C a s t i → good h C a t u j →
    good h C a s u (i+j)

def finished (h : Hash) (C : MachineState → Prop) (a : Addr)
    (s : MachineState) : Prop :=
  ∃ t e, good h C a s t e ∧ Endpoint image C t ∧ e ≤ CYCLE_LIMIT

def goodFinishGoal : Prop :=
  ∀ h C a s, finished h C a s →
    Clean h a (selfRunUntil image C CYCLE_LIMIT s)
```

**goodTrans** concatenates the lists on the same two lengths.
**goodFinish** takes residual fuel CYCLE_LIMIT−e and splits on
Endpoint. A true cut and an output ECALL with x5=1 both have
empty calls. Unfold selfRunUntil at zero and successor fuel.
Use calls_pure and calls_bind. An intermediate result PC is
insufficient for this lemma. The concrete producers are lowerBody
and ownerBody below. Each must carry good at the original segment
length. Use the builder induction on group, leaf, chain and round,
then taggedSearch at each seek, followed by the callback singleton
and the smaller remaining offer count. For the owner use RingRows,
clear, menu, offer and the selected or retry suffix. The addresses
are the ones in A5Trace §2. A common list alone does not imply
good.

## 3. The launch and the three Ready relations

Bundle *one* payment, including its earlier scan. This ensures that
the owner proof can call paid_search on the same d and invoke
HeadTrail.sources with the same AttachedEntry. Only use the actual
startup value for v. The history at a stage is an existential over
the previous completed stages, ending at this very request.

```lean
structure Paid where
  sk : SecretKey
  m : Message
  h : Hash
  roots : Node × Node
  tree : MachineState
  fs : Uniform2752.Loop.History Place
  i : ℕ
  j : ℕ
  old : MachineState
  t : MachineState
  p : Place
  top : evalWithAnswerFn h (root scanFull sk) = some roots
  returned : LogCap.BootProof.Returned sk m h roots tree
  front : OwnerStartup sk m h
  started : Started sk m h (evalWithAnswerFn h (startup sk m))
  scan : LogCap.ScanAt (LogCap.tailEntry sk m) tree h
    (Signer.TopTokens.mark roots) fs i j old
  selected : Uniform2752.GiveUp.Phys.selectPhys (Signer.TopTokens.mark roots)
    fs (LogCap.answer (LogCap.tailEntry sk m) h i) = some p
  paying : Paying old t i (LogCap.answer (LogCap.tailEntry sk m) h i) p

def Paid.entry (x : Paid) := LogCap.tailEntry x.sk x.m
def Paid.v (x : Paid) := evalWithAnswerFn x.h (startup x.sk x.m)
def Paid.a (x : Paid) := LogCap.answer x.entry x.h x.i
def Paid.r (x : Paid) := LogCap.saltAt x.entry x.h x.i
def Paid.n (x : Paid) := 2^25 - (x.i+1)
def Paid.k (x : Paid) := 26 - (x.j+1)

structure Launch (x : Paid) (d w : MachineState) : Prop where
  decode : Steps image x.t 310 424 d
  hit : AttachedEntry x.entry x.h x.old d x.n x.k x.a x.p
  table : PathData.Table d
  top : HT3.Output x.p.2.2.2.val d w
  frame : HT3.PathFrame d w
  request : Request retryExtra x.old d x.p x.n x.k .ht2 w
  counts : HasCounts w
  pads : PathWire.ZeroPads x.old
  blank : HeadTrail.Blank d
  other : HeadTrail.other x.p d < 2^62 * 190214365
  nonce : (HT3.nonceValue d x.p.2.2.2.val).toNat < Wire.leafNonceR 3
  label : HT3.label d x.p.2.2.2.val < 131 * 2^120

def launchGoal : Prop :=
  ∀ x : Paid, ∃ d w z c, Steps image x.t z c w ∧ z ≤ 5833 ∧
    c ≤ 6058 ∧ Launch x d w

def wireIndex : Layer → Fin 4
  | .ht2 => 2
  | .ht1 => 1
  | .ht0 => 0

def sourceBounds (p : Place) (l : Layer) (s : MachineState)
    (pairs : Lower.Pairs) : Prop :=
  (Lower.nonce s (Lower.chosen (lower l) (row p l) 0 pairs)).toNat <
    Wire.leafNonceR (wireIndex l) ∧
  Lower.label (lower l) (row p l) pairs s <
    131 * 2^HeadTrail.width (wireIndex l) ∧
  ∀ j, j < Attached.count l →
    (OwnerCodec.bytes (markValue l s j)).toNat < 2^121 * 131

def handedStep (x : Paid) (d : MachineState) (l : Layer)
    (s : MachineState) (y : ℕ) (u z : MachineState) : Prop :=
  readTarget u = y ∧ HasCounts u ∧
  Prefix image x.h (PathWindow.nextStop l) u z
    (revealSteps l + advanceCost l) ∧
  LowerFrame u z ∧ Following retryExtra x.old d x.p x.n x.k l z ∧
  readTarget z = y ∧ HasCounts z ∧
  ∃ stage : PathWire.Stage x.p (lower l) s z,
    stage.last = u ∧ Handed l stage ∧
    sourceBounds x.p l stage.first stage.pairs

def priorTo (x : Paid) (d w : MachineState) : Layer → MachineState → Prop
  | .ht2, s => s = w
  | .ht1, s => ∃ y u, handedStep x d .ht2 w y u s
  | .ht0, s => ∃ y u z y' u',
      handedStep x d .ht2 w y u z ∧ handedStep x d .ht1 z y' u' s

def nextReady (x : Paid) (d w : MachineState) (l : Layer) : Ready :=
  fun y u => ∃ s z, priorTo x d w l s ∧ handedStep x d l s y u z

def historyGoal : Prop :=
  ∀ (x : Paid) (d w : MachineState), Launch x d w →
    ∀ y u, nextReady x d w .ht0 y u →
    ∃ z, Prefix image x.h ownerStop u z
        (revealSteps .ht0 + advanceCost .ht0) ∧
      LowerFrame u z ∧ Attached.Route.Ring retryExtra x.old d x.p x.n x.k z ∧
      readTarget z = y ∧ HasCounts z ∧
      ∃ pr : PathWire.Prior x.p d z,
        pr.call2 = w ∧ pr.ring = z ∧ HeadTrail pr ∧ HeadTrail.Inputs pr ∧
        ∀ l, ∀ j, j < Attached.count l →
          (OwnerCodec.bytes (markValue l (pr.first (lower l)) j)).toNat <
            2^121 * 131
```

**launch** refines ScanAt.launch at the actual paid request. Keep scan.attached, ht3_run, initial_request,
ht2_counts_word and the decoder equations. Use Carry.stored,
Carry.pads and Carry.path for the header and table. Retain the
top leaf and opposite bounds in the actual decoded data. Use
HeadTrail.other_eq_opposite and the four-index calculation of
inputs_of_ht2. Its AtHT2 hypothesis must be furnished or its
fixed bounds proved from the stored data. A bare HT3.Output
is insufficient. The two old fields for nonce and label are
indexed by 3, not by the judge index of a lower call.

**history** opens the three handedStep witnesses. Assemble Prior
with call2=w, call1 and call0 from priorTo, ring=z, the three
stages, and the reflexive final Span. Use Launch.table, top and
frame. Assemble HeadTrail with the three Handed proofs and
reflexive HeadFrame. Use the four cases of HeadTrail.nonces and
labels for Inputs. The mark bounds are at the respective
stage.first states. They transfer by HeadTrail.move and
HeadTrail.earlier_of_bounds after guard and sibling bounds have
been obtained. No new induction here.

**Correction to SignLogAtRequest §5.1.** Use fieldOf and markBase
from SignHeadReveals and SignPathDispatch. In execution order
the actual ranges are HT2 112–133, HT1 91–111 and HT0 69–90.
Indeed (markBase−0x70000)/24 gives 112,91,69. They have lengths
22,21,22. Do not assign increasing slot numbers to execution order.

### Lower producer and its exact entry

Keep x0 (the preceding stop) separate from s (the next request).
Using an explicit entry relation avoids quantifying over unrelated
states satisfying a bare Request. In the following types y is the
incoming target, not the target selected by this stage.

```lean
def incoming (x : Paid) (d w : MachineState) : Layer → Ready
  | .ht2 => fun y u => y = 0 ∧ u = w
  | .ht1 => nextReady x d w .ht2
  | .ht0 => nextReady x d w .ht1

def baseAt (p : Place) : Layer → Place
  | .ht2 => (0,0,0,p.2.2.2)
  | .ht1 => (0,0,p.2.2)
  | .ht0 => (0,p.2)

def chosenAt (p : Place) : Layer → Place
  | .ht2 => (0,0,p.2.2)
  | .ht1 => (0,p.2)
  | .ht0 => p

def allowance : Layer → ℕ
  | .ht2 => 721000000
  | .ht1 => 698000567
  | .ht0 => 674000346

def lowerBodyGoal : Prop :=
  ∀ (x : Paid) (d w : MachineState), Launch x d w →
    ∀ l y x0, incoming x d w l y x0 →
      finished x.h (stop l) (addr (judgeIndex l) x.p)
        (start x.v (baseAt x.p l) y l) ∧
      Compare x.h x.v x0 l y (baseAt x.p l) (chosenAt x.p l)
        (nextReady x d w l) (allowance l) ∧
      HasCounts (treeRun x.h x0 l).1
```

**lowerBody** first unpacks incoming. At HT2 the request is
Launch.request. Otherwise destruct nextReady and take its z for s.
The same witnesses give priorTo at s, the input table, the prefix
from x0 and readTarget. Apply the strengthened physical and model
report construction of A5Trace §3. Use request_room for each
execution. For the first conjunct retain the actual base trace
through after_dispatch or stopped_zero. For Compare use the proof
of compare_report, opening PathWindow.report_cut before it forgets
the intermediate states. Keep cut_framed's HT3.PathFrame, its
Lower.Output and the Span through suffix. In the Stage constructor
take first equal to the reported state and last equal to the
TreePath endpoint. Rewrite row and cursor by the coordinate
identities for PathWire. Preserve the head and path intervals
from the request to first. Obtain the table, nonce and label
bounds from the retained selected slots, and markValue bounds
from the builder. These are additional obligations on the
builder and heap induction, not fields of Report. Construct
handedStep at the physical pass endpoint. For the counts use
handoff_tables and the frame at the intermediate reveal stop.
On miss use report_miss with the unchanged memory of stopped_zero.
Prefix.finish identifies treeRun on either branch. The final
conjunct is intentionally unconditional since both paths preserve
the counts. Use Issue.Pass.transfer on Compare.pass to obtain
the next Ready at the selected target.

## 4. Count frame on the failed physical owner

```lean
open Issue.Opening (Typed)

def countFrame (s t : MachineState) : Prop :=
  ∀ x : Word, CountCell x → t.getMem x = s.getMem x

def countTransGoal : Prop :=
  ∀ s t u, countFrame s t → countFrame t u → countFrame s u

def countsGoal : Prop :=
  ∀ s t, HasCounts s → countFrame s t → HasCounts t

def ownerCutGoal : Prop :=
  ∀ (h : Hash) (s : MachineState) (k : ℕ), RetryCut s .owner k →
    ∃ t, Prefix image h ownerStop s t (k-45) ∧
      TracePrefix h ownerStop s t (k-45) [] ∧
      t.pc = 0x8ce8 ∧ t.getReg .x2 = s.getReg .x2 ∧
      LowerFrame s t ∧ countFrame s t

def packedGoal : Prop :=
  ∀ (h : Hash) (s : MachineState), Typed s →
    ∃ t n, Prefix image h ownerStop s t n ∧
      TracePrefix h ownerStop s t n [] ∧
      Endpoint image ownerStop t ∧ issued t = true ∧ n ≤ 84845

def pairedCounted (h : Hash) (p : Place) (s t : MachineState) (b : ℕ) : Prop :=
  ∃ u w i j, Prefix image h ownerStop s u i ∧ good h ownerStop (.leaf p) t w j ∧
    ((Typed u ∧ Typed w ∧ i+84845 ≤ b ∧ j+84845 ≤ CYCLE_LIMIT) ∨
      ∃ k l, RetryCut u .owner k ∧ RetryCut w .owner l ∧
        u.getReg .x2 = 0x18d0 ∧ LowerFrame s u ∧ countFrame s u ∧
        i+(k-45) ≤ b ∧ j+(l-45) ≤ CYCLE_LIMIT)

def ownerPairGoal : Prop :=
  ∀ (x : Paid) (d w : MachineState), Launch x d w →
    ∀ y u, nextReady x d w .ht0 y u →
    ∃ s, Prefix image x.h ownerStop u s 359 ∧ LowerFrame u s ∧
      HasCounts s ∧ Attached.Route.Ring retryExtra x.old d x.p x.n x.k s ∧
      readTarget s = y ∧
      pairedCounted x.h x.p s (ownerStart x.v x.r x.a x.p y) 700000000

def ownerBodyGoal : Prop :=
  ∀ (x : Paid) (d w : MachineState), Launch x d w →
    ∀ y u, nextReady x d w .ht0 y u →
      finished x.h ownerStop (.leaf x.p) (ownerStart x.v x.r x.a x.p y) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
        Succeeds image x.h u (700000359+1)) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = none →
        Miss u (haltRun x.h u).1 .owner (haltRun x.h u).2.steps 700000359 ∧
        HasCounts (haltRun x.h u).1)
```

* **countTrans** composes the two equalities in reverse order at
  each x. **counts** is allCounts.preserve as in carry_handoff.
* **ownerCut** repeats owner_cut by cases. For handler take refl.
  For zero use owner_height then miss. For refused prepend
  refusal_return to miss. Keep the ordinary trace at each of the
  0, 4 or 9 instructions using TracePrefix.ordinary and trans.
  At these endpoints the memory equations reduce by reflexivity.
* **packed** repeats Typed.path with log_layout. Keep empty traces
  in dispatch and transport for selected, OwnerCodec.assembled,
  PackValid.body, PackTail.transfer and accept. Lift ordinary
  steps with their same no-stop checks, through 0x74ac in at most
  84842 steps. Append packed_on with tail_code, retaining the
  three ordinary steps. Use packed_fetch and x5=1 as in
  OwnerChoice.selected. Stop before executing the output ECALL.
* **ownerPair** uses history, HeadTrail.salt.read, selectPhys_some
  and paid_search with x.front, x.scan, x.paying and Launch.decode.
  Keep the isolated owner_jump. Use HeadTrail.move, then
  HeadTrail.earlier_of_bounds, HeadTrail.sources and SavedSlots.typed
  on the physical side and Prepared.typed on the isolated side.
  Strengthen the paired traversal induction of A5Trace §5 from
  InitialPair. Thread countFrame from the physical ring at each
  recursive call and good from the isolated jump. On each physical
  store use CountCell.bounds and the corresponding range lemma in
  §5, including the cache insertion, menu miss and rejected offer
  arms. In the callback specialize Away on the same count word.
  Compose with countTrans. On each model query use §2 and goodTrans.
  On selection return the two Typed witnesses. On failure retain
  the frame through the last retry cut. Neither PairedStop nor
  LowerFrame by itself provides the new frame.
* **ownerBody** forgets the extra fields for PairedStop.choice
  and repeats After.choice with the specific s from ownerPair.
  For finished append packed or ownerCut to the right good prefix.
  On model failure exclude the typed case by Typed.end_at as in
  OwnerChoice.selected. In the remaining case use ownerCut on the
  left. Prepend the 359 steps and the left prefix to this very
  cut. Apply owner_miss and rewrite the actual haltRun by
  Issue.owner_result at 0x8ce8. Apply counts from s with countTrans
  through this cut. Taking a fresh existential endpoint from
  OwnerChoice without proving it equal would lose the frame.

## 5. Consumer

```lean
def selectedGoal : Prop :=
  ∀ (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node)
    (tree : MachineState),
    evalWithAnswerFn h (root scanFull sk) = some p →
    LogCap.BootProof.Returned sk m h p tree →
    OwnerStartup sk m h → Started sk m h (evalWithAnswerFn h (startup sk m)) →
    LogCap.SelectedPaths (LogCap.tailEntry sk m) tree
      (evalWithAnswerFn h (startup sk m)) h (Signer.TopTokens.mark p)

end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
```

**selected** introduces the scan, selection and payment, constructs
Paid and applies launch. For Reached use lowerBody at (0,w),
then Issue.Pass.transfer under each preceding true flag to supply
the next incoming, finally ownerBody. Use goodFinish, Issue.clean_tree
and calls_bind with calls_pure for the pure result wrappers.
Use the same Compare projections and ownerBody implications for
choice_pair as in A5Trace §6. Split runPrefix by the first failed
stage to use the corresponding treeRun counts or the owner failure
conjunct. Take b=2794000000 and use the launch steps for ExitLink.
No induction on histories is needed here. SelectedPaths.paid
supplies the paid argument of BootProof.paths.
