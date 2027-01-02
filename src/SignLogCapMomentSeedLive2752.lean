import SignLogCapMomentSeedPrefix2752
import SignLogCapMomentFreshClass2752
import SignLogCapMomentTopTrace2752
import SignLogCapMomentUnread2752
import SignLogCapMomentKeyTree2752
import SignLogCapVisit2752
import SignLogPhysicalBoot2752
import SignLogSelectedTrace2752

/-! Seed visibility in the installed live prefix. See FreshSeedPrefixPath2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open SignerLog (image sub)
open Signer.Scan (TFixed)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages (startup)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2752.Asked (calls)
open KeygenPath (selfRunUntil)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

theorem live_scan {D : Finset Query} (s : Submission) (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark)
    (i : ℕ) (j : Level) (x : Sample D) (live : liveAt s sk tree mark i x = some j) :
    let n := cutTime s sk (readyOf s sk tree mark) i x
    n ≤ CYCLE_LIMIT ∧ runOpen s sk x n ∧ LogCap.scanStop (runState s sk x n) := by
  let ready := readyOf s sk tree mark
  have status := Cuts.segment_status (L := CYCLE_LIMIT) ready
    (runOpen s sk) (runState s sk) x i j live
  obtain ⟨n, cut, time, _⟩ := Cuts.status_some status
  have htime : cutTime s sk ready i x = n := time
  have spec := Cuts.cutAt_spec cut
  change cutTime s sk ready i x ≤ CYCLE_LIMIT ∧ runOpen s sk x (cutTime s sk ready i x) ∧
    LogCap.scanStop (runState s sk x (cutTime s sk ready i x))
  rw [htime]
  obtain ⟨_, scan⟩ := spec.2.2
  exact ⟨spec.1.le, spec.2.1, scan.pc⟩

theorem live_root_selected {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree : Sample D → MachineState) (mark : Sample D → Mark)
    (i : ℕ) (j : Level) (g : D → BitVec 256)
    (live : liveAt sub sk tree mark i (m, g) = some j) :
    ∃ p, evalWithAnswerFn (hashOf ((m, g) : Sample D)) (Top.root Top.scanFull sk) = some p := by
  let x : Sample D := (m, g)
  let h := hashOf x
  change ∃ p, evalWithAnswerFn h (topTree sk) = some p
  cases selected : evalWithAnswerFn h (topTree sk) with
  | some p => exact ⟨p, by first | rfl | exact selected⟩
  | none =>
    exfalso
    obtain ⟨t, n, pc, _, _, path, miss, _, _⟩ := top_call_trace_with_boot sk m h
    obtain ⟨u, haltPC, tail, endpoint⟩ := LogCap.BootProof.miss_halt (h := h) pc (miss selected)
    have pre : Prefix image h either (LogCap.tailEntry sk m) t (4 + n) :=
      ((LogCap.BootProof.enter_quiet sk m).sound h).1.trans path.observed
    let fuel := max CYCLE_LIMIT (4 + n + 4)
    have finalState : (evalWithAnswerFn h
        (selfRunUntil image either fuel (LogCap.tailEntry sk m))).1 = u :=
      congrArg Prod.fst ((pre.trans tail).finish endpoint (Nat.le_max_right _ _))
    let T := cutTime sub sk (readyOf sub sk tree mark) i x
    have info := live_scan sub sk tree mark i j x live
    have room : T ≤ fuel := info.1.trans (Nat.le_max_left _ _)
    have reaches := (stopped_calls_prefix h image either T fuel (LogCap.tailEntry sk m)
      room info.2.1 (Or.inr info.2.2)).1
    rw [finalState] at reaches
    have away : ¬ either u := by
      unfold either
      rw [haltPC]
      decide
    exact away reaches

theorem seedSeen_on_live {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (i : ℕ) (j : Level) (g : D → BitVec 256)
    (live : liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
      (keyedView mark0 (Top.root Top.scanFull sk)) i (m, g) = some j) :
    FreshCut.SeedSeen sk (Top.root Top.scanFull sk) m tree0 mark0 i g := by
  let top := Top.root Top.scanFull sk
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  let x : Sample D := (m, g)
  let h := hashOf x
  let z := LogCap.tailEntry sk m
  let seed := SaltWire.seed z
  obtain ⟨p, picked⟩ := live_root_selected sk m tree mark i j g live
  obtain ⟨_, n, pc, _, _, topPath, _, boot, _⟩ := top_call_trace_with_boot sk m h
  obtain ⟨hit, u, k, bootTrace⟩ := boot p picked
  have enterTrace := ((LogCap.BootProof.enter_quiet sk m).sound h).2
  have leaveTrace := ((LogCap.BootProof.leave_quiet pc hit).sound h).2
  let total := 4 + n + 1 + k
  have traced : TracePrefix h either z u total
      ((([] ++ calls h (topTree sk)) ++ []) ++ [seed]) :=
    ((enterTrace.trans topPath.trace).trans leaveTrace).trans bootTrace
  let fuel := max CYCLE_LIMIT total
  have listed : seed ∈ ((([] ++ calls h (topTree sk)) ++ []) ++ [seed]) := by simp
  have seen : seed ∈ calls h (selfRunUntil image either fuel z) :=
    traced.contains (Nat.le_max_right CYCLE_LIMIT total) seed listed
  let T := cutTime sub sk (readyOf sub sk tree mark) i x
  have info := live_scan sub sk tree mark i j x live
  have room : T ≤ fuel := info.1.trans (Nat.le_max_left CYCLE_LIMIT total)
  have trace := stopped_calls_prefix h image either T fuel z room info.2.1 (Or.inr info.2.2)
  exact Or.inr (Or.inl (trace.2.subset seen))

/-- Replay the precise steps and requests of a stopped prefix at its elapsed fuel. -/
theorem fixed_of_trace_prefix {h : Hash} {stop : MachineState → Prop}
    {s t : MachineState} {n : ℕ} {qs : List Query}
    (pre : Prefix image h stop s t n) (trace : TracePrefix h stop s t n qs) :
    let r := evalWithAnswerFn h (Riscv.execute image n s)
    r.state = t ∧ r.exit = .unfinished ∧ calls h (Riscv.execute image n s) = qs := by
  dsimp only
  induction n generalizing s qs with
  | zero =>
    have hs := pre.zero
    subst t
    rw [evaluated_execute_zero]
    exact ⟨rfl, rfl, trace.zero.symm⟩
  | succ n ih =>
    obtain ⟨go, ins, op, kind⟩ := pre.split
    rcases kind with ⟨rfl, mode, valid⟩ | ⟨u, step⟩
    · have tail := (TracePrefix.hash (h := h) go op mode valid).cancel trace
      obtain ⟨state, halt, queried⟩ := ih ((Prefix.hash go op mode valid).cancel pre) tail.2
      rw [evaluated_hash_step h n op mode valid]
      refine ⟨state, halt, ?_⟩
      rw [execute_hash n op mode valid, calls_query_bind, calls_map, queried]
      exact tail.1.symm
    · have tail := (TracePrefix.ordinary (h := h) go op step).cancel trace
      obtain ⟨state, halt, queried⟩ := ih ((Prefix.ordinary go op step).cancel pre) tail.2
      rw [evaluated_ordinary_step h n op step, execute_ordinary n op step, calls_map]
      exact ⟨state, halt, queried.trans (by simpa only [List.nil_append] using tail.1.symm)⟩

/-- The exact first ready prefix, with the query tags and its boot-state identity. -/
theorem installed_first_scan_trace {D : Finset Query} (sk : SecretKey) (m : Message)
    (i : ℕ) (j : Level) (g : D → BitVec 256)
    (live : liveAt sub sk (treeK sk) (markK sk) i ((m, g) : Sample D) = some j) :
    ∃ (p : Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node) (T : ℕ),
      evalWithAnswerFn (hashOf ((m, g) : Sample D)) (topTree sk) = some p ∧
      runOpen sub sk ((m, g) : Sample D) T ∧
      readyOf sub sk (treeK sk) (markK sk) ((m, g) : Sample D) 0 0
        (runState sub sk ((m, g) : Sample D) T) ∧
      (T < CYCLE_LIMIT → runState sub sk ((m, g) : Sample D) T =
        evalWithAnswerFn (hashOf ((m, g) : Sample D)) (startup sk m)) ∧
      ∀ q ∈ callsG sk m g T, q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3 := by
  let x : Sample D := (m, g)
  let h := hashOf x
  let z := LogCap.tailEntry sk m
  obtain ⟨p, picked⟩ := live_root_selected sk m (treeK sk) (markK sk) i j g live
  change evalWithAnswerFn h (topTree sk) = some p at picked
  obtain ⟨t, n, pc, topEq, _, topPath, _, boot, _⟩ := top_call_trace_with_boot_frame sk m h
  obtain ⟨hit, u, k, bootRun, bootTrace, frame, span⟩ := boot p picked
  have enter := (LogCap.BootProof.enter_quiet sk m).sound h
  have leave := (LogCap.BootProof.leave_quiet pc hit).sound h
  let total := 4 + n + 1 + k
  let queries := ((([] ++ calls h (topTree sk)) ++ []) ++ [SaltWire.seed z])
  have pre : Prefix image h either z u total := ((enter.1.trans topPath.observed).trans leave.1).trans bootRun
  have traced : TracePrefix h either z u total queries :=
    ((enter.2.trans topPath.trace).trans leave.2).trans bootTrace
  have stop : LogCap.bootStop u := frame.pc
  have endpoint := pre.finish (.inl (Or.inl stop)) (le_refl total)
  have traceEq := traced.finish (Steps.refl u) (Or.inl stop) (le_refl total)
  obtain ⟨preScan, traceScan⟩ := SignerLog.Scan.TargetStages.Issue.less_stops h
    (early := either) (later := LogCap.scanStop) (fun _ => Or.inr) total z
  have stateEq : (evalWithAnswerFn h (selfRunUntil image either total z)).1 = u :=
    congrArg Prod.fst endpoint
  have stepsEq : (evalWithAnswerFn h (selfRunUntil image either total z)).2.steps = total :=
    congrArg Prod.snd endpoint
  rw [stateEq, stepsEq] at preScan traceScan
  change calls h (selfRunUntil image either total z) = queries at traceEq
  rw [traceEq] at traceScan
  obtain ⟨resume, quiet⟩ := LogCap.scan_suffix h frame.pc frame.state frame.counter frame.paid
  let T := total + 33
  have run := fixed_of_trace_prefix (preScan.trans resume) (traceScan.trans quiet)
  have tags : ∀ q ∈ callsG sk m g T,
      q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3 := by
    intro q hq
    have listed : callsG sk m g T = queries ++ [] := run.2.2
    have hmem : q ∈ queries ++ [] := by rw [← listed]; exact hq
    simp only [queries, List.nil_append, List.append_nil, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with top | seed
    · right
      have packet := (Top.root_scanFull_tree sk).mem (Uniform2752.Asked.calls_subset_footprint _ _ _ top)
      intro tagEq
      simp [TreeQuery.tag, tagEq] at packet
    · exact Or.inl seed
  have treeEq : treeK sk x = t := (keyed_top_state sk x).trans topEq.symm
  have markEq : markK sk x = Signer.TopTokens.mark p := by rw [markK_eq, picked]
  obtain ⟨l, r⟩ := Top.root_small h sk picked
  have ready : LogCap.Ready z t h (Signer.TopTokens.mark p) 0 0 (LogCap.firstScan u) :=
    LogCap.boot_ready frame.state frame.counter frame.paid
      ⟨frame.bitmap, SignerLog.Scan.logInv_nil frame.log⟩
      ⟨frame.saved, frame.table, frame.tokens.tokens, frame.path, frame.high, frame.seed, frame.counts,
        ⟨p, ⟨rfl, frame.identity⟩, frame.tokens, Top.quotient_lt l, Top.quotient_lt r⟩, span.pads⟩
  have fixedState : runState sub sk x T = LogCap.firstScan u := run.1
  refine ⟨p,T,picked,run.2.1,?_,?_,tags⟩
  · change LogCap.Ready z (treeK sk x) h (markK sk x) 0 0 (runState sub sk x T)
    rw [treeEq,markEq,fixedState]
    exact ready
  · intro room
    have bootAtFull := pre.finish (.inl (Or.inl stop)) (show total ≤ CYCLE_LIMIT by
      change total + 33 < CYCLE_LIMIT at room
      omega)
    have state : (evalWithAnswerFn h (LogCap.bothRun sk m)).1 = u :=
      congrArg Prod.fst bootAtFull
    have ticks : (evalWithAnswerFn h (LogCap.bothRun sk m)).2.steps = total :=
      congrArg Prod.snd bootAtFull
    have first := LogCap.startup_eq_first (h := h) (sk := sk) (m := m)
      (by rw [state]; exact stop) (by rw [ticks]; exact room.le)
      (by rw [state]; exact frame.state) (by rw [state]; exact frame.counter)
      (by rw [state]; exact frame.paid)
    exact fixedState.trans ((congrArg LogCap.firstScan state).symm.trans first.symm)

/-- The live installed signer issues only tree packets and its seed before the first scan cut. -/
theorem entryGap_installed {D : Finset Query} (sk : SecretKey) (m : Message)
    (i : ℕ) (j : Level) (g : D → BitVec 256)
    (live : liveAt sub sk (treeK sk) (markK sk) i ((m, g) : Sample D) = some j) :
    EntryGap sk (topTree sk) m (treeF sk) (markF sk) g := by
  obtain ⟨_,T,_,openAt,ready,_,tags⟩ := installed_first_scan_trace sk m i j g live
  by_cases room : T < CYCLE_LIMIT
  · exact entryGap_of_ready_prefix sk (topTree sk) m (treeF sk) (markF sk) g T room openAt ready tags
  · intro n j cut q hq
    have le : n ≤ T := (Cuts.cutAt_spec cut).1.le.trans (Nat.le_of_not_gt room)
    exact tags q ((calls_execute_mono (hashOf ((m, g) : Sample D)) image
      (LogCap.tailEntry sk m) le).subset hq)

theorem ordinary_prefix {h : Hash} {s t : MachineState} {n c : ℕ}
    (steps : Steps image s n c t) :
    Prefix image h (fun _ => False) s t n ∧ TracePrefix h (fun _ => False) s t n [] := by
  induction steps with
  | refl => exact ⟨.refl, .refl⟩
  | @step s u t ins n c op act _ ih =>
    rw [Nat.add_comm n 1]
    exact ⟨(Prefix.ordinary (h := h) not_false op act).trans ih.1,
      (TracePrefix.ordinary (h := h) not_false op act).trans ih.2⟩

/-- Read a traced fixed segment as ordinary and hash prefixes of the installed run. -/
theorem fixed_segment_trace {h : Hash} {post : MachineState → Prop}
    {s : MachineState} {qs : List Query} {b o : ℕ} (run : TFixed image h post s qs b o) :
    ∃ t n, post t ∧ Prefix image h (fun _ => False) s t n ∧
      TracePrefix h (fun _ => False) s t n qs := by
  induction run with
  | next atEnd => exact ⟨_, 0, atEnd, .refl, .refl⟩
  | steps step _ ih =>
    obtain ⟨t, n, atEnd, pre, trace⟩ := ih
    have quiet := ordinary_prefix (h := h) step
    exact ⟨t, _, atEnd, quiet.1.trans pre, quiet.2.trans trace⟩
  | hash op _ ih =>
    have input := op.input
    subst input
    obtain ⟨t, n, atEnd, pre, trace⟩ := ih
    exact ⟨t, 1 + n, atEnd, (Prefix.hash not_false op.op op.mode op.valid).trans pre,
      (TracePrefix.hash not_false op.op op.mode op.valid).trans trace⟩
  | weaken _ _ _ ih => exact ih

/-- Across a skipped scan, the current scan request is the only possible new request. -/
theorem next_cut_calls_of_skip {D : Finset Query} (sk : SecretKey) (m : Message)
    {α : Type} (top : OracleComp HashSpec α)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (g : D → BitVec 256) {k n j n' j' : ℕ} {fs : History Place}
    (cut : cutsG sk top m tree0 mark0 g k = some (n, j))
    (next : cutsG sk top m tree0 mark0 g (k + 1) = some (n', j'))
    (scan : LogCap.ScanAt (entryOf sub sk ((m, g) : Sample D))
      (keyedView tree0 top ((m, g) : Sample D)) (hashOf ((m, g) : Sample D))
      (keyedView mark0 top ((m, g) : Sample D)) fs k j
      (runState sub sk ((m, g) : Sample D) n))
    (skip : SignerLog.History.select' (keyedView mark0 top ((m, g) : Sample D)) fs
      (hashOf ((m, g) : Sample D) (scanQuery sub sk k ((m, g) : Sample D))) = none) :
    ∀ q ∈ callsG sk m g n', q ∈ callsG sk m g n ∨ q = scanQuery sub sk k ((m, g) : Sample D) := by
  let x : Sample D := (m, g)
  let h := hashOf x
  let z := entryOf sub sk x
  obtain ⟨t, len, atCut, suffix, suffixTrace⟩ :=
    fixed_segment_trace (scan.skip_trace LogCap.installed.back skip)
  have nonzero : len ≠ 0 := by
    intro zero
    rw [zero] at suffixTrace
    exact List.cons_ne_nil _ _ suffixTrace.zero
  have safe : SignerLog.HT3Clear.SafeFetch image (fun _ => False) h z n :=
    fun _ _ _ op => ⟨not_false, op⟩
  obtain ⟨pre, preTrace⟩ := SignerLog.HT3Clear.transported safe (Cuts.cutAt_spec cut).2.1
  have run := fixed_of_trace_prefix (pre.trans suffix) (preTrace.trans suffixTrace)
  obtain ⟨_, ready'⟩ := (Cuts.cutAt_spec next).2.2
  have ordered : j ≤ j' := by rcases Cuts.next_count cut next with eq | eq <;> omega
  have active : LogCap.Active (k + 1) j := by
    have later := ready'.live
    unfold LogCap.Active at later ⊢
    exact ⟨ordered.trans_lt later.1, (Nat.add_le_add_left (Nat.mul_le_mul_left _ ordered) _).trans_lt later.2⟩
  have ready : rdy sk top m tree0 mark0 g (k + 1) j (runState sub sk x (n + len)) := by
    have state : runState sub sk x (n + len) = t := run.1
    rw [state]
    exact atCut.resolve_right fun endAt => endAt.1 active
  have le : n' ≤ n + len := by
    by_cases room : n + len < CYCLE_LIMIT
    · exact Cuts.next_le cut next (by omega) room run.2.1 (Or.inl ready)
    · exact (Cuts.cutAt_spec next).1.le.trans (Nat.le_of_not_gt room)
  have eq : callsG sk m g (n + len) = callsG sk m g n ++ [scanQuery sub sk k x] := run.2.2
  intro q hq
  have mem : q ∈ callsG sk m g (n + len) := (calls_execute_mono h image z le).subset hq
  rwa [eq, List.mem_append, List.mem_singleton] at mem

/-- The skip classification of the live trace gives the corresponding transition gap. -/
theorem stepAt_of_live_skip {D : Finset Query} (sk : SecretKey) (m : Message)
    {α : Type} (top : OracleComp HashSpec α)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (g : D → BitVec 256) {k : ℕ} {j : Level}
    (live : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) k ((m, g) : Sample D) = some j)
    (skip : kindAt sub sk (keyedView tree0 top) (keyedView mark0 top) k ((m, g) : Sample D) = .skip) :
    StepAt sk top m tree0 mark0 g k := by
  let x : Sample D := (m, g)
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  have hkind : physKind sub sk tree mark k x = .skip := by
    change kindAt sub sk tree mark k x = .skip at skip
    unfold kindAt at skip
    cases h : physKind sub sk tree mark k x <;> simp [h] at skip ⊢
  have selector := (SignerLog.History.kind_skip (mark x) (fsAt sub sk tree mark k x)
    (scanReply sub sk k x)).mp hkind
  intro n j₀ n' j' cut next q hq
  have known := cutAt_of_live sk tree mark live
  have eq := Prod.mk.inj (Option.some.inj (cut.symm.trans known))
  have scan : LogCap.ScanAt (entryOf sub sk x) (tree x) (hashOf x) (mark x)
      (fsAt sub sk tree mark k x) k j₀ (runState sub sk x n) := by
    rw [eq.1, eq.2]
    exact fsAt_scanAt sub sk tree mark live
  rcases next_cut_calls_of_skip sk m top tree0 mark0 g cut next scan selector q hq with old | current
  · exact Or.inl old
  · exact Or.inr (Or.inr (Or.inr current))

#print axioms live_scan
#print axioms live_root_selected
#print axioms seedSeen_on_live
#print axioms fixed_of_trace_prefix
#print axioms installed_first_scan_trace
#print axioms entryGap_installed
#print axioms ordinary_prefix
#print axioms fixed_segment_trace
#print axioms next_cut_calls_of_skip
#print axioms stepAt_of_live_skip

end
end Alias29.U2752.LogCap.Price
