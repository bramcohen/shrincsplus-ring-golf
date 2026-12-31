# Raw calls on a successful sign at 2,752 bytes

This is a paper port of [row F](LeanRemaining2752.md#honest-input-and-call-floors)
at `a1c1d8375`. It supplies the argument for the signing term of
[LaunchPrice §2](Uniform2754WorkerThreeLaunchPrice.md#21-how-many-actions-fit)
and [ReaderPath §2](ReaderPath2752.md#2-one-path-cover). The proposed
Lean declarations below have not been elaborated. The two main port
obligations are the counted HT3 tree in §3 and the successful control
path in §4. The latter uses the image argument in
[SignerVisit §§2–5](Uniform2754WorkerThreeSignerVisit.md).

## 1. Statement and retained premise

Put the following theorem in `SignCallFloor2752.lean`. The Boolean
premise is written with its coercion to a proposition made explicit.

```lean
namespace Alias29.U2752
open ShrincsGolf OracleComp Alias29.Contest

theorem successful_sign_calls (sk : SecretKey) (m : Message) (h : Hash)
    (ok : (evalWithAnswerFn h
      (machinePrograms images2752 .sign (sk, m))).isSome = true) :
    3217187 ≤ calls h (machinePrograms images2752 .sign (sk, m))

end Alias29.U2752
```

Use the **destination** hash h, secret sk and actual message m.
On a retained draw [PlayerGuards §2](PlayerGuards2752.md#2-the-exact-sign-condition)
gives an equality to `some b` at each message. Rewriting by that
equality gives `ok` by reflexivity. Equivalently start with the
all-message test on this very draw. Apply
[`every_true_iff`](../../src/EveryMessageUniv.lean) at m, then take
projection `.2.1` of
[`honest_success_iff_exec`](../../src/HonestSuccessExec.lean).
This gives a successful signing exit. No probability conditioning
or assertion about the service's reply is needed.

Indeed [`machinePrograms`](../../src/Alias29ColumnContest.lean)
maps the output projection over the submitted run. Apply
`evalWithAnswerFn_map` and [`run_output_isSome_iff`](../../src/RunOutputFailure.lean)
to pass between `ok` and that exit in either direction. On the cost
side, `Alias29.Contest.calls_map` followed by
[`Uniform2752.FloorBridge.run_calls`](../../src/Uniform2752FloorBridge.lean)
identifies the right hand side with the calls of
`Riscv.execute Signer.image CYCLE_LIMIT z`, for
`z = initialState images2752 .sign (sk, m)`. The lemma
`FloorBridge.machine_calls` itself specializes to key generation.

**Stop at the first ring fill.** A successful run gets through
at least one visit with three selected lower trees. In the first such
visit charge the full leaf builds and the fixed ring, before the
owner decision. Even a subsequent owner miss leaves these calls
in the execution. This shortens the required path proof.

| Disjoint interval | Credited raw calls |
|---|---:|
| Loaded signer through the HT3 leaf return at `0x5818` | 380,723 |
| HT2 leaf build | 570,411 |
| HT1 leaf build | 917,683 |
| HT0 leaf build | 570,411 |
| Fixed ring, rows 45 down to 2 | ≥ 780,143 |
| Total | ≥ 3,219,371 |

The excess over 3,217,187 is **2,184**. The first tip and parent
seek, scan and seed calls, all searches, intervening retries and
the entire continuation after the fill receive zero credit here.
The key-generation floor in row G remains a separate charge.

## 2. Carry calls and states through the same cuts

Suggested imports are `Uniform2752KeygenFloor`, `HT3LaunchImageCalls`,
`SignPadsLaunch`, `LowerLeafBridge`, `LowerLeafExactRing`, `SignVisitLower`,
`EvaluatedExecuteStable`, `RunOutputFailure`, `EveryMessageUniv`
and `HonestSuccessExec`. Add the counted tree of §3 and the route
imports of §4 as those proofs become available.

```lean
namespace Alias29.U2752.SignCallFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest
open LeafMark (Runs)
open KeygenFloor (PrefixCalls)

def Span (h : Hash) (s t : MachineState) (n : ℕ) : Prop :=
  ∃ i j b a : ℕ, Runs .sign h s t i j b ∧
    PrefixCalls .sign h s t i a ∧ n ≤ a

variable {h : Hash} {s t u : MachineState} {n m : ℕ}

theorem Span.trans (x : Span h s t n) (y : Span h t u m) :
    Span h s u (n + m) := by
  obtain ⟨i,j,b,a,r,p,l⟩ := x
  obtain ⟨k,c,d,e,v,q,f⟩ := y
  exact ⟨i+k,j+c,b+d,a+e,LeafAll.join r v,p.trans q,Nat.add_le_add l f⟩

theorem Span.le_calls (x : Span h s t n) (fuel : ℕ)
    (win : (evalWithAnswerFn h
      (Riscv.execute Signer.image fuel s)).exit = .success) :
    n ≤ calls h (Riscv.execute Signer.image fuel s) := by
  obtain ⟨i,j,b,a,r,p,l⟩ := x
  have live : (evalWithAnswerFn h
      (Riscv.execute Signer.image i s)).exit = .unfinished := by
    have e := r 0
    rw [Nat.zero_add] at e
    exact congrArg Execution.exit e
  have fit : i ≤ fuel := by
    by_contra bad
    have e := evaluated_execute_stable Signer.image h fuel s (i-fuel)
      (by rw [win]; decide)
    rw [show fuel + (i-fuel) = i by omega] at e
    rw [e, win] at live
    contradiction
  have count := p (fuel-i)
  rw [Nat.sub_add_cancel fit] at count
  exact l.trans ((Nat.le_add_left _ _).trans count.symm.le)
```

[Runs](../../src/LeafMarkPlain.lean) fixes the state, instruction
length, cycles and compressions under h at every remaining fuel.
[PrefixCalls](../../src/Uniform2752KeygenFloor.lean) fixes the call
increment at that same instruction length. Keeping both lets
[`evaluated_execute_stable`](../../src/EvaluatedExecuteStable.lean)
rule out a successful exit before the cut. For a suffix argument
apply `r (fuel-i)` at the resulting fit and project `Execution.exit`.
Charging preserves the exit, so the reached state has a successful
continuation at the remaining fuel. The same stability argument
excludes a successful run if a longer run is known to fail.

### Filling the two fields

For any given `r : Runs .sign h s t i j b`, set a to
`calls h (Riscv.execute Signer.image i s)`. Then
`PrefixCalls .sign h s t i a` follows by taking lengths in
[`HT3.Launch.Group.CallTrace.of_run r`](../../src/HT3LaunchImageCalls.lean).
Its `path fuel` gives the prefix list followed by the suffix list.
Use `List.length_append` and commute the two summands. The bridge
from [`Asked.calls`](../../src/Uniform2752AskedReads.lean) to the
natural count is the `length_calls` induction in
[KeygenPrefixPort](KeygenPrefixPort2752.md#exact-simulation-cut).
Each query adds one even if its address is repeated. Thus any
such run gives a span of credit zero, and a count proved at the
single fuel i gives credit up to a. There is no equality assumed
between b and a.

Copy the private `length_calls` proof into this namespace if it has
not been exported. The conversion then reads as follows.

```lean
theorem of_run {i j b : ℕ} (r : Runs .sign h s t i j b)
    (low : n ≤ calls h (Riscv.execute Signer.image i s)) : Span h s t n := by
  refine ⟨i,j,b,_,r,?_,low⟩
  intro fuel
  have e := congrArg List.length ((HT3.Launch.Group.CallTrace.of_run r).path fuel)
  simp only [List.length_append, length_calls] at e
  exact e.trans (Nat.add_comm _ _)
```

For [`RingRows.Run`](../../src/SignRingRun2752.lean), the following
conversion gives *all* its calls. Ordinary steps use
[`LeafAll.steps`](../../src/LeafAllChain.lean) and
`PrefixCalls.ordinary`. In the hash case the `one` proof gives the
compression field. The executed HASH itself gives the single call
via `PrefixCalls.call`.

```lean
theorem of_ring (r : Signer.Scan.RingRows.Run h s t n) : Span h s t n := by
  induction r with
  | steps st =>
    exact ⟨_,_,0,0,LeafAll.steps (m := .sign) st,PrefixCalls.ordinary st,le_rfl⟩
  | hash op mode valid one =>
    refine ⟨1,ORACLE_QUERY_RISCV_CYCLES,1,1,?_,
      PrefixCalls.call op mode valid,le_rfl⟩
    intro fuel
    change evalWithAnswerFn h (Riscv.execute Signer.image (fuel+1) _) = _
    rw [evaluated_hash_step h fuel op mode valid,one,Nat.mul_one]
  | trans _ _ left right => exact left.trans right

end Alias29.U2752.SignCallFloor
```

## 3. Count the retained launch

Use [`HT3.Launch.loaded_signer_leaves`](../../src/SignPadsLaunch.lean)
at sk, m, h. Keep **one witness** w for the first parent seek,
including `First`, `Retained.Range`, the workspace, the pads and
`LeafReturn`. In `LeafReturn.trace` the cut at t with PC `0x5818`
has the following two consecutive runs, with i and j local to the
second run.

```lean
Runs .sign h z t 31165291 88986556 380723
Runs .sign h t w i j 1
```

The first run also retains the mark range `0 389340`. Mark indices
count a different set of operations. The second run carries the
tip, storage and scans up to w. Give that run zero credit by §2.

Here is the raw count for the first run. Use the proposed
[`Counted.treeSeg`](KeygenPrefixPort2752.md#reuse-the-two-inductions)
with **mode `.sign`**. Both transformed inductions are generic
in mode. Only that part of the keygen plan is shared. In
[BranchChains](../../src/Uniform2752BranchChains.lean) each plain
or folding HASH site supplies `blocks` to `CSeg.call_then`.
In [BranchTree](../../src/Uniform2752BranchTree.lean) the PRF
cut retains `c.calls = b` in `CSeg.of_sim` at `partSeg`.
The [35 groups](../../src/TreeLeafSetup2752.lean) cover 412 leaves
with [one extra PRF call per group](../../src/TreeLeafPrf2752.lean).
The [22 chain lengths](../../src/LeafMarkStore.lean) sum to
41 + 21 · 42 = 923 per leaf. This gives
`447 + 412 * 923 = 380723`. The conversion and control
instructions consume no HASH calls. The following is the proposed
specialization. Reopen `Alias29.U2752.SignCallFloor` with the
opens of §2 and `open KeygenFloor` for `Counted`.

```lean
theorem leaf_count (sk : SecretKey) (m : Message) (h : Hash) :
    let z := initialState images2752 .sign (sk, m)
    calls h (Riscv.execute Signer.image 31165291 z) = 380723 := by
  intro z
  let s := Signer.Entry.treeState z
  obtain ⟨start,inv⟩ := Signer.Entry.start sk m
  have key : readBuffer s 0 32 = sk := (Prod.mk.inj (show
    (readBuffer z 0 32, readBuffer z 48 32) = (sk,m) from
      (Signer.Entry.initial sk m).inputs)).1
  obtain ⟨v,entry,out⟩ := TopCall.signer.call inv.pc
  obtain ⟨u,_,tree⟩ := Counted.treeSeg .sign out.pc
    ((out.regs _ (by decide)).trans inv.index) (out.seed key) h
  have a : PrefixCalls .sign h z s 4 0 := PrefixCalls.ordinary start
  have b : PrefixCalls .sign h s v 4 0 := PrefixCalls.ordinary entry
  have p : PrefixCalls .sign h z u 31165291 380723 :=
    (a.trans b).trans tree
  have e := p 0
  rw [Nat.zero_add] at e
  exact e.trans (by rw [Riscv.execute, calls_pure, Nat.zero_add])
```

Indeed [the loader](../../src/SignEntry2752.lean) and
[the call prologue](../../src/TopCall2752.lean) take four steps
each, followed by [`treeSteps .sign`](../../src/LeafTreeRun.lean)
of 31,165,283. The later
[`signer_split`](../../src/LeafRunSplit2752.lean) is nine steps
further on at `AtPorts`.

Evaluating at zero remaining fuel is important. The left side
of `leaf_count` is exactly the prefix at length 31,165,291 in
`CallTrace.of_run` for the *retained* t. Thus §2 gives
`Span h z t 380723` using t from `LeafReturn.trace`, without
substituting u from the counting proof for t. Compose with the
zero-credit span to w. This proves the following proposed lemma.

```lean
theorem launch_span {sk : SecretKey} {m : Message} {h : Hash}
    {w : MachineState} {i j : ℕ}
    (r : HT3.Launch.LeafReturn sk h
      (initialState images2752 .sign (sk, m)) w i j) :
    Span h (initialState images2752 .sign (sk, m)) w 380723 := by
  obtain ⟨v,t,a,b,_,_,_,first,next,_⟩ := r.trace
  have x := of_run first (leaf_count sk m h).symm.le
  have y := of_run next (Nat.zero_le _)
  exact x.trans y
```

## 4. Extract a path to the first fill

Here is a proposed interface isolating the remaining control-flow
proof. A leg records the exact leaf build between two actual
intervals. On HT2 its entry interval includes all earlier skips
and paid misses. On the other legs start at the preceding handoff.
Put these declarations in the same namespace and opens as §2.

```lean
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (height)
open Uniform2752.Digest (Place)

def Leg (h : Hash) (l : Layer) (s t : MachineState) : Prop :=
  ∃ a b : MachineState, ∃ i j : ℕ, Span h s a 0 ∧
    LowerLeaf.Exact h a b i j (LowerLeaf.All.blocks l) ∧ Span h b t 0

def Filled (h : Hash) (w : MachineState) : Prop :=
  ∃ x y s t : MachineState, ∃ p : Place,
    Leg h .ht2 w x ∧ Leg h .ht1 x y ∧ Leg h .ht0 y s ∧
    Signer.Scan.RingRows.Run h s t
      (Signer.Scan.RingRows.price (height p).value.toNat 44)

theorem retained_fill (sk : SecretKey) (m : Message) (h : Hash)
    (win : (images2752.exec h .sign (sk, m)).exit = .success) :
    let z := initialState images2752 .sign (sk, m)
    ∃ w i j, HT3.Launch.LeafReturn sk h z w i j ∧ Filled h w
```

The following proof works up to the first ring entry on a successful
continuation. At every boundary keep an actual run from the preceding
boundary, and use §2 to transfer success to its suffix. An upper
budget or a [`FixedSegment`](../../src/VerificationFixedHash.lean)
alone is insufficient. Its `closed` constructor permits a terminal
path, including a successful one. Record the reached state or exhibit
the failing exit.

### From the launch to a paid selection

1. Keep the w and the accompanying data of §3. Apply
   [SignerVisit §§2–3](Uniform2754WorkerThreeSignerVisit.md#3-induction-at-the-scan)
   at that first parent seek. The root traversal preserves the saved
   return link and caller workspace. On return at `0x1010` the zero
   result entails [`Entry.failure`](../../src/SignEntry2752.lean),
   impossible by stability. The selected pair supplies `Chosen`.
   Use `Entry.selected` and [`Chosen.execute`](../../src/SignSelectedSetup.lean)
   through the seed call to the live scan at `0x1238`. Retain the
   saved tree, both count tables, the ROM and menu inputs alongside
   the history invariant, as in [`VisitData.Data`](../../src/SignVisitRoute.lean).
2. Induct on the positive remaining scan count `2^25−i` with
   `26−r` paid slots left, r the number of earlier paid misses.
   Start at i = r = 0. Take the actual digest answer specified by
   [`Ready.compare`](../../src/SignGateRoute.lean). Keep the
   memory equality from `Ready.route` in that proof for
   [`Live.history`](../../src/SignHistoryPath.lean). Use the two
   cases in [`Live.step`](../../src/SignGatePaid.lean). If the digest
   misses, `Ready.skip` at `0x1364` increments i and `Live.more`
   restores the invariant, or [`Scan.failure`](../../src/SignGateBranch.lean)
   at `0x136c` excludes exhaustion. Otherwise keep the jump from
   `0x1360` to `0x1378` and apply `Live.history`. A blocked history
   advances i alone, via `restore_steps` at `0x1220` and
   [`Live.markedNext`](../../src/SignReject.lean). At exhaustion
   use `Live.history_failure`. The remaining case gives `Paying`
   at `0x13c0` and the selected p.
3. [`begin_requests_framed`](../../src/SignMenuRoutePath.lean)
   runs the decoder through `0x1b48` and the selected HT3 path.
   Keep the [`HT3.Output`](../../src/SignHT3Path.lean) and actual
   request. With base B = `0x18d0`, the target at B+32 is the
   opposite label modulo 55,304, the pad at B+40 is zero and
   the cursor at B+56 is current. The selected top nonce and
   quotient have already been stored. This starts the next induction.

### Lower builds, carries and misses

Use [`Request` and `Report`](../../src/SignMenuRoute2752.lean)
at the following [call boundaries](../../src/SignAttachedResult.lean).
PCs are hexadecimal. The tree index is the packed place at 4320
shifted right by the indicated amount. The last column is the
[divisor](../../src/SignLowerPick.lean) for the *outgoing* target.

| Layer | Entry | Return | Miss | Shift | Divisor |
|---|---|---|---|---:|---:|
| HT2 | 4d18 | 1c88 | 142c | 28 | 55,713 |
| HT1 | 41ec | 1e10 | 143c | 19 | 55,563 |
| HT0 | 3748 | 1f74 | 1450 | 9 | 54,398 |

At each layer replay the proof of
[`LowerCall.initial`](../../src/SignRouteTree.lean). Call
`LowerFrames.entry req.pc` and rewrite by `req.link`. At the
resulting a apply [`LowerCall.leaves_exact`](../../src/LowerLeafBridge.lean)
with h, `req.base` and this entry. Save its `Exact` witness to b
**before** weakening to the `Leaves` budget. Feed its very same
`LeafReturn` and `Loaded` through `LowerFrames.startup` and
`Initial.of_ready`. Use the resulting state for the first descent,
the search and its callbacks. In the proof of `LowerCall.run`
retain the run from `loop` separately. The two sides of the leaf
cut then have the following form.

* Up to a, compose the incoming span with the ordinary prologue.
* From b, compose the ordinary startup, the search run and, on
  selection, the ordinary path to the next entry. Use `of_ring`
  for a `RingRows.Run` and weaken the credit to zero by replacing
  its last inequality. A search proof that gives only the
  continuation state and a cost cap must also retain its execution.

The required search facts are the live frame, finite return and
selected pointers of [SignerVisit §§4.1–4.2](Uniform2754WorkerThreeSignerVisit.md#42-top-path-and-the-three-lower-ht-calls),
using [Selection](Uniform2754WorkerThreeSelection.md) and
[UpperInputs](Uniform2754WorkerThreeUpperInputs.md). The Lean route
through [`Tip.include_first`](../../src/SignRouteTipBegin.lean)
still needs the later `Search` invariant for reached requests.
It must cover declines and resumed passes. The frame keeps the
incoming target at B+32 available for the callbacks and preserves
the scan counters, bitmap, decoder fields and higher marks needed
on return. Follow the three branches of
[`Report.finish`](../../src/SignMenuRoutePaid.lean) with the actual
execution evidence retained.

* **Stop, result 4.** Use `Attached.stopped_failure`. Stability
  contradicts the successful suffix.
* **Miss, result 0.** Use `Attached.missed` and
  [SignerVisit §5.1](Uniform2754WorkerThreeSignerVisit.md#51-miss-and-retry).
  HT2 marks the row, HT1 the pair, HT0 leaves the bitmap alone.
  The paid count is now r+1 and the saved index i+1.
  Retain the steps from [`FailureAt.run`](../../src/SignHistoryRetry.lean).
  [`slot_failure` and `retry_failure`](../../src/SignRejectRetry.lean)
  exclude exhaustion. Otherwise keep `retry_steps` and use
  `ResumeData.live` with the memory argument inside
  [`Live.failed_memory`](../../src/SignMemoryRetry.lean), before
  weakening to `Piece`. Recur at i+1,r+1. Keep the entire
  missed interval at zero credit and discard any provisional leg
  from that visit. The next selection starts its own HT2 leg.
* **Selected, result 1.** Keep both witnesses in
  [`Report.path`](../../src/SignMenuRoutePath.lean). The
  [`Handoff`](../../src/SignPathHandoff.lean) contains the strip,
  quotient, nonce, marks and the new remainder at B+32. The
  `Following` field uses this same endpoint as the next request
  for HT1, then HT0, then the ring at `0x69cc`. Keep the HT0 carry
  through ring entry. These are three consecutive selected calls
  at the same p. No choice from an earlier miss supplies a field.

Each return to a scan decreases the scan count, and each skipped
or exhausted exit above has been accounted for. Thus success forces
a first ring entry. For this visit the three saved legs compose
from w. Apply [`Ring.seek`](../../src/SignMenuRoutePath.lean) at
this ring entry and h, and retain the returned `RingRows.Run`.
Its endpoint is the first owner seek. This gives `Filled h w`
and completes the paper proof of `retained_fill`. The control
argument ends here, before any claim about which owner is selected.


## 5. Close the floor

In a leg use [`Exact.ring`](../../src/LowerLeafExactRing.lean) on
the saved leaf run, then §2. For the last interval the same
conversion from `RingRows.Run` applies directly.

```lean
theorem Leg.span {h : Hash} {l : Layer} {s t : MachineState}
    (leg : Leg h l s t) : Span h s t (LowerLeaf.All.blocks l) := by
  obtain ⟨a,b,i,j,start,run,finish⟩ := leg
  simpa only [Nat.zero_add,Nat.add_zero] using
    (start.trans (of_ring run.ring)).trans finish

theorem fill_floor (p : Place) :
    780143 ≤ Signer.Scan.RingRows.price (height p).value.toNat 44 := by
  have e := Signer.Scan.VisitData.menu_price p
  unfold Signer.Scan.VisitData.menuPrice at e
  cases h : height p <;> simp only [h] at e <;> omega
```

Check the constants by projection and by expanding the definitions.

* [`LowerLeaf.All.prices`](../../src/LowerLeafBridge.lean) gives
  the pair of blocks and cycle bound at each layer. Take the first
  projection. Expanding [`groupBlocks`](../../src/LowerLeafGroupSpec.lean)
  gives one call per group plus one per leaf for the
  [PRF](../../src/LowerLeafSetup.lean) and
  [`chains * (width−1)`](../../src/LowerLeafChain.lean) calls per
  leaf for the chains. The last group is short in every layer.
  HT2 and HT0 each give `43 + 512 + 512·21·53 = 570411`.
  HT1 gives `83 + 992 + 992·22·42 = 917683`.
* [`menu_price`](../../src/SignVisitLower.lean) includes a further
  49. Remove it. Equivalently expand [`price`](../../src/SignRingToMenu.lean)
  as the sum of [`min (2^(d+j+1)) 2049`](../../src/SignRingColumns2752.lean)
  times [`1 + cap j`](../../src/Uniform2754CallsTrace.lean) over
  j = 2,…,45. The [loaded caps](../../src/SignRingCaps2752.lean)
  cover j < 45. Row 45 uses the fixed 35. The sums at d = 4,5,6
  are 780143, 793974 and 807293. No owner-search charge is needed.

The extra 2,184 calls relative to [LaunchPrice §2.1](Uniform2754WorkerThreeLaunchPrice.md#21-how-many-actions-fit)
are the 2,185 lower PRF calls less one omitted HT3 call. The floor
used by the reader stays unchanged. Use the following proof body for
§1 with `open SignCallFloor` and the machine opens of §2.

```lean
by
  let z := initialState images2752 .sign (sk, m)
  have success : (images2752.exec h .sign (sk,m)).exit = .success := by
    apply (images2752.run_output_isSome_iff h .sign (sk,m)).mp
    simpa only [machinePrograms,evalWithAnswerFn_map] using ok
  obtain ⟨w,i,j,launch,filled⟩ := retained_fill sk m h success
  obtain ⟨x,y,s,t,p,e2,e1,e0,fill⟩ := filled
  have start := launch_span (sk := sk) (m := m) launch
  have path := (((start.trans e2.span).trans e1.span).trans e0.span).trans
    (of_ring fill)
  have bound := path.le_calls CYCLE_LIMIT success
  have b2 : LowerLeaf.All.blocks .ht2 = 570411 :=
    congrArg Prod.fst (LowerLeaf.All.prices .ht2)
  have b1 : LowerLeaf.All.blocks .ht1 = 917683 :=
    congrArg Prod.fst (LowerLeaf.All.prices .ht1)
  have b0 : LowerLeaf.All.blocks .ht0 = 570411 :=
    congrArg Prod.fst (LowerLeaf.All.prices .ht0)
  rw [b2,b1,b0] at bound
  unfold machinePrograms
  rw [calls_map,Uniform2752.FloorBridge.run_calls]
  change 3217187 ≤ calls h (Riscv.execute Signer.image CYCLE_LIMIT z)
  refine le_trans ?_ bound
  have := fill_floor p
  omega
```

## 6. Count each occurrence on the reader's path

Fix the destination, coins and key on one retained win. Use §1
at every m by `All`. With row G and the successful key output,
the weaker bounds 3 and 1 already suffice for
[`under_exact`](../../src/Uniform2754TransportBottomDriverUnderExact.lean).
Thus the capped player keeps the same win and cost. Apply
[`compile_eq`](../../src/Uniform2754TransportBottomDriverExact.lean)
to that player. It separates the keygen charge from the cost of the
actual [`Raw.eval`](../../src/Uniform2754TransportBottomDriverRaw.lean).

Repeat the induction of `count_steps` in the same file as
`compile_eq`, replacing event-list length by the sum of weights
1 on `.read` and 3217187 on `.issue`.

* At `.done` both sides are zero.
* At `.ask q next` take the induction hypothesis at `h q` and
  add one. This includes the reads in `finish` by `hash_eval`.
* At `.sign m next` take the induction hypothesis at the actual
  `evalWithAnswerFn h (pg .sign (sk,m))` with
  `pg = machinePrograms images2752`. Add §1. The raw cost adds the entire call count on
  **each** occurrence. Neither the message nor any query needs
  to be fresh.

Let a count player asks, v verifier reads and r signing commands.
With the independent 380724 keygen floor, the induction gives

    380724 + a + v + 3217187 r ≤ Q.

For B = 26 · 119808 = 3115008 and N = Q−6 it follows that

    a + v + (B+1) r ≤ Q − 380724 − 102178 r < N.

The first inequality above ensures the subtractions fit. This pays
for B inserted asks at 255 and one sign per occurrence, with the
four initial positions outside N. The separate bound r ≤ 2^40 comes
from [`underCap`](../../src/Uniform2754TransportBottomDriverUnderCap.lean)
and [`Raw.Safe`](../../src/Uniform2754TransportBottomDriverLimitedSafe.lean).
The call floor applies to the actual retained execution. It imposes
no lower bound on a failed signing invocation.
