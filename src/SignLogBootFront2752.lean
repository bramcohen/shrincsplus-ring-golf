import SignLogBothStops2752
import SignLogBootCover2752
import SignLogSlice2752

/-! See docs/reduction/SignLogBootFront2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Alias29.U2752.Top (root scanFull)
open Alias29.Images.FieldTree (Node)
open Uniform2752.Asked (calls calls_bind calls_pure)
open Uniform2752.Digest (Mark)
open PathWindow (slice slice_at slice_run)
open Issue (Prefix TracePrefix observe less_stops)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def scanStop (s : MachineState) := s.pc = 0x1238
def bootStop (s : MachineState) := s.pc = 0x11cc

variable {s : MachineState} {sk : SecretKey} {m : Message} {h : Hash}
  {a : ℕ} {tree : MachineState} {μ : Mark}

theorem scan_suffix (h : Hash) (pc : s.pc = 0x11cc) (state : s.getReg .x2 = 0x18d0)
    (ix : s.getMem 0x18d0 = 0) :
    Prefix image h scanStop s (firstScan s) 28 ∧
      TracePrefix h scanStop s (firstScan s) 28 [] := by
  have ok : resume.res.obligs s := by
    change accessValid (s.getReg .x2 + 0) 8 = true ∧
      accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [state]
    decide
  have code : CodeAt image 0x11cc resumeCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have first : Steps (slice 0x11cc resumeCode) s 21 21 (resumed s) :=
    symRun_sound resume (slice_at (by decide) (by decide) (by decide)) s pc ok
  have next : Steps (slice 0x1220 restoreCode) (resumed s) 6 6 (restored (resumed s)) :=
    symRun_sound restore (slice_at (by decide) (by decide) (by decide)) _ rfl True.intro
  have p := (slice_run (cut := scanStop) code (by
    intro u _ hi e
    rw [show u.pc = 0x1238 from e] at hi
    exact absurd hi (by decide)) first).2.sound h
  have q := (slice_run (cut := scanStop) restore_at' (by
    intro u _ hi e
    rw [show u.pc = 0x1238 from e] at hi
    exact absurd hi (by decide)) next).2.sound h
  let v := restored (resumed s)
  have vp : v.pc = 0x1368 := rfl
  have go : ¬ scanStop v := by unfold scanStop; rw [vp]; decide
  have op : fetch image v = some (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) :=
    (CodeAt.fetch_at exit_at' 2 _ rfl v vp).trans rfl
  have lt : (v.getReg .x25).ult (v.getReg .x26) = true := by
    change (s.getMem (s.getReg .x2)).ult (2^25) = true
    rw [state,ix]
    decide
  have last : ordinaryStep v (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) =
      some (firstScan s) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,lt,vp,
      firstScan,tested] <;> rfl
  exact ⟨(p.1.trans q.1).trans (.ordinary go op last),
    (p.2.trans q.2).trans (.ordinary go op last)⟩

def bothRun (sk : SecretKey) (m : Message) :=
  selfRunUntil image (fun u => bootStop u ∨ scanStop u) CYCLE_LIMIT (tailEntry sk m)

theorem boot_before_scan (order : bootStop (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps ≤ CYCLE_LIMIT) :
    (bootRun sk m h).1 = (evalWithAnswerFn h (bothRun sk m)).1 ∧
    (bootRun sk m h).2.steps = (evalWithAnswerFn h (bothRun sk m)).2.steps := by
  have p := (less_stops h (early := fun u => bootStop u ∨ scanStop u)
    (later := bootStop) (fun _ => Or.inl) CYCLE_LIMIT (tailEntry sk m)).1
  have e := p.finish (.inl order) room
  exact Prod.mk.inj e

theorem startup_first (order : bootStop (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps + 28 ≤ CYCLE_LIMIT)
    (state : (bootRun sk m h).1.getReg .x2 = 0x18d0)
    (ix : (bootRun sk m h).1.getMem 0x18d0 = 0) :
    evalWithAnswerFn h (startup sk m) = firstScan (bootRun sk m h).1 ∧
    frontSteps sk m h = (bootRun sk m h).2.steps + 28 ∧
    calls h (startup sk m) = calls h (bothRun sk m) := by
  obtain ⟨same,cost⟩ := boot_before_scan order (by omega)
  have pc : bootStop (bootRun sk m h).1 := same.symm ▸ order
  obtain ⟨r,z⟩ := scan_suffix h pc state ix
  have first := less_stops h (early := fun u => bootStop u ∨ scanStop u)
    (later := scanStop) (fun _ => Or.inr) CYCLE_LIMIT (tailEntry sk m)
  change Prefix image h scanStop (tailEntry sk m) (evalWithAnswerFn h (bothRun sk m)).1
    (evalWithAnswerFn h (bothRun sk m)).2.steps ∧
    TracePrefix h scanStop (tailEntry sk m) (evalWithAnswerFn h (bothRun sk m)).1
    (evalWithAnswerFn h (bothRun sk m)).2.steps (calls h (bothRun sk m)) at first
  rw [← same,← cost] at first
  rw [← cost] at room
  have last : scanStop (firstScan (bootRun sk m h).1) := rfl
  have eq := (first.1.trans r).finish (.inl last) room
  have trace := (first.2.trans z).finish (.refl _) last room
  rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure,calls_bind,calls_pure,List.append_nil]
  rw [List.append_nil] at trace
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq,trace⟩

theorem boot_front (order : bootStop (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps + 28 ≤ CYCLE_LIMIT)
    (cap : (bootRun sk m h).2.steps + 28 ≤ a)
    (commonCalls : ∀ q ∈ calls h (bothRun sk m), common q)
    (gate : evalWithAnswerFn h (markedLost sk μ) = false)
    (frame : BootFrame (tailEntry sk m) h (scanMemory (tailEntry sk m) h tree) (bootRun sk m h).1)
    (tokens : ∀ pair, evalWithAnswerFn h (root scanFull sk) = some pair →
      Signer.TopTokens.Stored (bootRun sk m h).1 pair) :
    Front sk m h μ (scanMemory (tailEntry sk m) h tree) (firstScan (bootRun sk m h).1) a := by
  obtain ⟨eq,steps,trace⟩ := startup_first order room frame.state frame.counter
  obtain ⟨pair,hit,mark⟩ := marked_pair sk μ h gate
  refine ⟨⟨?_,eq⟩,steps.trans_le cap,records_withMemory _ _ _,?_⟩
  · rw [trace]
    exact commonCalls
  · rw [← mark]
    exact frame.live (tokens pair hit)

end
end Alias29.U2752.SignerLog.Scan.TargetStages
