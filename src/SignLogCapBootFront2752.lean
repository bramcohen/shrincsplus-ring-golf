import SignLogCapInstalled2752
import SignLogCapRestore2752
import SignLogBothStops2752
import SignLogLinear2752

namespace Alias29.U2752.LogCap
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest
open SignerLog (image)
open Uniform2752.Digest (Mark)
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s entry tree : MachineState} {h : Hash} {mark : Mark}

def firstScan (s : MachineState) := (Signer.Scan.restored (resumed s)).setPC 0x1238

theorem boot_steps (pc : s.pc = 0x11cc) (base : s.getReg .x2 = 0x18d0)
    (ix : s.getMem 0x18d0 = 0) (paid : s.getMem 0x18d8 = 0) :
    Steps image s 33 33 (firstScan s) := by
  exact resume_steps (i := 0) (j := 0) installed pc base (by decide) (by decide) ix (by rw [paid]; rfl)

theorem first_mem (s : MachineState) (x : Word)
    (hx : x.toNat < 4096 ∨ 4160 ≤ x.toNat) : (firstScan s).getMem x = s.getMem x := by
  change (Signer.Scan.tested (Signer.Scan.resumed s) 0).getMem x = _
  exact Signer.Scan.resumed_mem s 0 x hx

theorem boot_ready (base : s.getReg .x2 = 0x18d0)
    (ix : s.getMem 0x18d0 = 0) (paid : s.getMem 0x18d8 = 0)
    (both : SignerLog.Scan.Both [] s) (d : Carry entry tree h mark s) :
    Ready entry tree h mark 0 0 (firstScan s) := by
  have data : Carry entry tree h mark (firstScan s) :=
    d.transfer fun x hx => first_mem s x (by have := hx.away; omega)
  refine ⟨[],by unfold Active; decide,le_rfl,rfl,?_,?_,?_,?_,?_,?_,rfl,?_,
    ⟨base,rfl,rfl,rfl,rfl,rfl,rfl,rfl,data.table,data.tokens⟩,data⟩
  · have msg := d.saved.message
    exact ⟨rfl,msg 48 (by decide),msg 56 (by decide),msg 64 (by decide),msg 72 (by decide),rfl⟩
  · change s.getMem (s.getReg .x2 + 16) = _
    rw [base]
    exact d.saved.lo
  · change s.getMem (s.getReg .x2 + 24) = _
    rw [base]
    exact d.saved.hi
  · change s.getMem (s.getReg .x2) = _
    rw [base,ix] <;> rfl
  · exact returned_limit (j := 0) (s := called s) base (by
      change (s.getMem 0x18d8).toNat = 0
      rw [paid]
      rfl) (by decide)
  · rw [first_mem _ _ (by decide),paid] <;> rfl
  · exact both.frame fun x hx => first_mem s x (.inr (by have := history_band hx; omega))

theorem boot_cut (pc : s.pc = 0x11cc) (base : s.getReg .x2 = 0x18d0)
    (ix : s.getMem 0x18d0 = 0) (paid : s.getMem 0x18d8 = 0)
    (both : SignerLog.Scan.Both [] s) (d : Carry entry tree h mark s) :
    FixedSegment image h (Ready entry tree h mark 0 0) s 0 33 :=
  .steps (boot_steps pc base ix paid) (.next (boot_ready base ix paid both d))
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752.Asked (calls calls_bind calls_pure)
open Signer.Scan (restoreCode restore restored exitCode)
open SignerLog (image sub)
open SignerLog.Scan.PathWindow (slice slice_at slice_run)
open SignerLog.Scan.TargetStages (startup)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix less_stops)
open scoped Classical
noncomputable section

def scanStop (s : MachineState) := s.pc = 0x1238
def bootStop (s : MachineState) := s.pc = 0x11cc

variable {s : MachineState} {sk : SecretKey} {m : Message} {h : Hash}

private theorem part {p : Word} {xs : List (BitVec 32)} {s t : MachineState} {n : Nat}
    (h : Hash) (code : CodeAt image p xs)
    (away : p.toNat + 4 * xs.length ≤ 0x1238 ∨ 0x1238 < p.toNat)
    (run : Steps (slice p xs) s n n t) :
    Prefix image h scanStop s t n ∧ TracePrefix h scanStop s t n [] := by
  refine (slice_run (cut := scanStop) code ?_ run).2.sound h
  intro u lo hi eq
  rw [show u.pc = 0x1238 from eq,show (0x1238 : Word).toNat = 0x1238 from rfl] at lo hi
  omega

private theorem start_call (pc : s.pc = 0x11cc) (base : s.getReg .x2 = 0x18d0) :
    Steps (slice 0x11cc beforeCode) s 4 4 (called s) := by
  have site : CodeAt (slice 0x11cc beforeCode) 0x11cc beforeCode :=
    slice_at (by decide) (by decide) (by decide)
  have ok : front.obligs s := by
    change accessValid (s.getReg .x2 + 0) 8 = true ∧
      accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [base]
    decide
  let v := front.toState s
  have run : Steps (slice 0x11cc beforeCode) s 3 3 v := symRun_sound front_run site s pc ok
  have op : fetch (slice 0x11cc beforeCode) v = some (.base (.JAL .x3 0x29fc)) :=
    (CodeAt.fetch_at site 3 _ rfl v rfl).trans rfl
  exact run.trans (.step op rfl (.refl _))

theorem scan_suffix (h : Hash) (pc : s.pc = 0x11cc) (state : s.getReg .x2 = 0x18d0)
    (ix : s.getMem 0x18d0 = 0) (paid : s.getMem 0x18d8 = 0) :
    Prefix image h scanStop s (firstScan s) 33 ∧ TracePrefix h scanStop s (firstScan s) 33 [] := by
  have a := part h installed.before (by decide) (start_call pc state)
  have b := part h installed.work (by decide) (helper_steps (s := called s)
    (slice_at (by decide) (by decide) (by decide)) rfl state rfl)
  have tail : Steps (slice 0x11dc suffixCode) (returned (called s)) 17 17 (resumed s) :=
    symRun_sound suffix_run (slice_at (by decide) (by decide) (by decide)) _ rfl True.intro
  have c := part h installed.afterCall (by decide) tail
  have back : Steps (slice 0x1220 restoreCode) (resumed s) 6 6 (restored (resumed s)) :=
    symRun_sound restore (slice_at (by decide) (by decide) (by decide)) _ rfl True.intro
  have d := part h installed.back (by decide) back
  have count : (restored (resumed s)).getReg .x25 = BitVec.ofNat 64 0 := by
    change s.getMem (s.getReg .x2) = _
    rw [state,ix] <;> rfl
  have bound : (restored (resumed s)).getReg .x26 = limit 0 :=
    returned_limit (s := called s) (j := 0) state (congrArg BitVec.toNat paid) (by decide)
  have last : Steps (slice 0x1360 exitCode) (restored (resumed s)) 1 1 (firstScan s) :=
    guard_step (i := 0) (j := 0) (slice_at (by decide) (by decide) (by decide)) rfl
      (by decide) (by decide) count bound
  have e := part h installed.exit (by decide) last
  exact ⟨(((a.1.trans b.1).trans c.1).trans d.1).trans e.1,
    (((a.2.trans b.2).trans c.2).trans d.2).trans e.2⟩

def tailEntry (sk : SecretKey) (m : Message) := initialState sub .sign (sk,m)

def bootRun (sk : SecretKey) (m : Message) (h : Hash) :=
  evalWithAnswerFn h (selfRunUntil image bootStop CYCLE_LIMIT (tailEntry sk m))

def frontSteps (sk : SecretKey) (m : Message) (h : Hash) :=
  (evalWithAnswerFn h (selfRunUntil image scanStop CYCLE_LIMIT (tailEntry sk m))).2.steps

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

theorem startup_first_with_path (order : bootStop (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ CYCLE_LIMIT)
    (state : (bootRun sk m h).1.getReg .x2 = 0x18d0)
    (ix : (bootRun sk m h).1.getMem 0x18d0 = 0)
    (paid : (bootRun sk m h).1.getMem 0x18d8 = 0) :
    evalWithAnswerFn h (startup sk m) = firstScan (bootRun sk m h).1 ∧
    frontSteps sk m h = (bootRun sk m h).2.steps + 33 ∧
    calls h (startup sk m) = calls h (bothRun sk m) ∧
    Prefix image h scanStop (tailEntry sk m) (evalWithAnswerFn h (startup sk m)) (frontSteps sk m h) ∧
    TracePrefix h scanStop (tailEntry sk m) (evalWithAnswerFn h (startup sk m))
      (frontSteps sk m h) (calls h (startup sk m)) := by
  obtain ⟨same,cost⟩ := boot_before_scan order (by omega)
  have pc : bootStop (bootRun sk m h).1 := same.symm ▸ order
  obtain ⟨r,z⟩ := scan_suffix h pc state ix paid
  have first := less_stops h (early := fun u => bootStop u ∨ scanStop u)
    (later := scanStop) (fun _ => Or.inr) CYCLE_LIMIT (tailEntry sk m)
  change Prefix image h scanStop (tailEntry sk m) (evalWithAnswerFn h (bothRun sk m)).1
    (evalWithAnswerFn h (bothRun sk m)).2.steps ∧
    TracePrefix h scanStop (tailEntry sk m) (evalWithAnswerFn h (bothRun sk m)).1
    (evalWithAnswerFn h (bothRun sk m)).2.steps (calls h (bothRun sk m)) at first
  rw [← same,← cost] at first
  rw [← cost] at room
  have last : scanStop (firstScan (bootRun sk m h).1) := rfl
  have path := first.1.trans r
  have tape := first.2.trans z
  have eq := path.finish (.inl last) room
  have traced := tape.finish (.refl _) last room
  have state' : evalWithAnswerFn h (startup sk m) = firstScan (bootRun sk m h).1 := by
    unfold startup
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact congrArg Prod.fst eq
  have steps' : frontSteps sk m h = (bootRun sk m h).2.steps + 33 := congrArg Prod.snd eq
  have calls' : calls h (startup sk m) = calls h (bothRun sk m) := by
    unfold startup
    rw [calls_bind,calls_pure,List.append_nil]
    simpa only [List.append_nil] using traced
  refine ⟨state',steps',calls',?_,?_⟩
  · rw [state',steps']
    exact path
  · rw [state',steps',calls']
    simpa only [List.append_nil] using tape

theorem startup_first (order : bootStop (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ CYCLE_LIMIT)
    (state : (bootRun sk m h).1.getReg .x2 = 0x18d0)
    (ix : (bootRun sk m h).1.getMem 0x18d0 = 0)
    (paid : (bootRun sk m h).1.getMem 0x18d8 = 0) :
    evalWithAnswerFn h (startup sk m) = firstScan (bootRun sk m h).1 ∧
    frontSteps sk m h = (bootRun sk m h).2.steps + 33 ∧
    calls h (startup sk m) = calls h (bothRun sk m) := by
  obtain ⟨state',steps,calls,_,_⟩ := startup_first_with_path order room state ix paid
  exact ⟨state',steps,calls⟩

theorem boot_front {tree : MachineState} {mark : Uniform2752.Digest.Mark}
    (order : bootStop (evalWithAnswerFn h (bothRun sk m)).1)
    (room : (evalWithAnswerFn h (bothRun sk m)).2.steps + 33 ≤ CYCLE_LIMIT)
    (state : (bootRun sk m h).1.getReg .x2 = 0x18d0)
    (ix : (bootRun sk m h).1.getMem 0x18d0 = 0) (paid : (bootRun sk m h).1.getMem 0x18d8 = 0)
    (both : SignerLog.Scan.Both [] (bootRun sk m h).1)
    (d : Carry (tailEntry sk m) tree h mark (bootRun sk m h).1) :
    Ready (tailEntry sk m) tree h mark 0 0 (evalWithAnswerFn h (startup sk m)) ∧
    frontSteps sk m h = (bootRun sk m h).2.steps + 33 ∧
    calls h (startup sk m) = calls h (bothRun sk m) := by
  obtain ⟨eq,steps,trace⟩ := startup_first order room state ix paid
  rw [eq]
  exact ⟨boot_ready state ix paid both d,steps,trace⟩

end
end

end Alias29.U2752.LogCap
