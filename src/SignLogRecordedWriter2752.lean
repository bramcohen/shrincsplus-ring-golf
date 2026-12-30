import SignLogRecordedScan2752
import ReaderWriterMiss2752

/-! See SignLogRecordedWriter2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue.Recorded
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.LogCap (tailEntry VisitProgram answer saltAt)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Scan.TargetStages (visit startup program)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ScanKept)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
attribute [local irreducible] Alias29.Contest.SaltWire.index Alias29.Contest.SaltWire.hide

variable {sk : SecretKey} {m : Message} {h : Hash} {roots : Node × Node}
    {tree z s T : MachineState} {i j : Nat} {fs : History Place}
open Alias29.U2752.SignerLog.Reader (Plan)
open Uniform2752.Digest (pick)
open Uniform2752.PhysSelect (excluded)
open Uniform2752.GiveUp.Phys (selectPhys_some)

abbrev Records := List (Nat × Place × Stage)

structure Ledger (z : MachineState) (h : Hash) (tag : Mark) (V : VisitProgram)
    (i j : Nat) (fs : History Place) (L : Records) : Prop where
  entries : L.map Prod.snd = fs
  length : L.length = j
  before : ∀ e ∈ L, e.1 < i
  ordered : L.Pairwise fun e d => d.1 < e.1
  source : ∀ e ∈ L, pick tag (answer z h e.1) = some e.2.1 ∧
    evalWithAnswerFn h (V (saltAt z h e.1) (answer z h e.1) e.2.1) = Sum.inl e.2.2
  past : ∀ A : Plan, A.mark = tag → A.word = answer z h →
    (∀ e ∈ L, A.failed e.1 e.2.2) → A.Past i j fs

variable {tag : Mark} {V : VisitProgram} {L : Records} {p : Place} {K : Place → Bool}

theorem Trace.ledger (trace : Trace z h tag V i j fs) :
    ∃ L, Ledger z h tag V i j fs L := by
  induction trace with
  | start =>
    exact ⟨[],rfl,rfl,(fun _ mem => by cases mem),.nil,(fun _ mem => by cases mem),
      fun A _ _ _ => A.start⟩
  | skip _ miss ih =>
    obtain ⟨L,d⟩ := ih
    refine ⟨L,d.entries,d.length,fun e mem => Nat.lt_succ_of_lt (d.before e mem),
      d.ordered,d.source,?_⟩
    intro A key words all
    apply (d.past A key words all).skip
    rw [key,words]
    exact miss
  | @retry i j fs p f _ sel bad ih =>
    obtain ⟨L,d⟩ := ih
    refine ⟨(i,p,f)::L,?_,congrArg Nat.succ d.length,?_,?_,?_,?_⟩
    · rw [List.map_cons,d.entries]
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (d.before e old)
    · exact List.pairwise_cons.mpr ⟨d.before,d.ordered⟩
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨(selectPhys_some sel).1,bad⟩
      · exact d.source e old
    · intro A key words all
      have pre := d.past A key words fun e he => all e (List.mem_cons_of_mem _ he)
      refine pre.retry ?_ (all (i,p,f) (List.mem_cons_self ..))
      rw [key,words]
      exact sel

def Ledger.plan (d : Ledger z h tag V i j fs L)
    (outside : ∀ q, K q = true → ¬ excluded fs q) : Plan where
  mark := tag
  word := answer z h
  retained := K
  failed u f := ∃ q, (u,q,f) ∈ L
  excludes := by
    rintro u q f hit ⟨v,mem⟩ r same
    have eq : v = q := Option.some.inj ((d.source _ mem).1.symm.trans hit)
    subst v
    have entry : (q,f) ∈ fs := by
      rw [← d.entries]
      exact List.mem_map.mpr ⟨(u,q,f),mem,rfl⟩
    cases keep : K r with
    | false => rfl
    | true => exact (outside r keep ⟨(q,f),entry,same⟩).elim

theorem Ledger.planPast (d : Ledger z h tag V i j fs L)
    (outside : ∀ q, K q = true → ¬ excluded fs q) : (d.plan outside).Past i j fs :=
  d.past _ rfl rfl fun e mem => ⟨e.2.1,mem⟩

theorem Ledger.cells (d : Ledger z h tag V i j fs L)
    (outside : ∀ q, K q = true → ¬ excluded fs q)
    (sel : selectPhys tag fs (answer z h i) = some p) (keep : K p = true) :
    (∀ u < i, (d.plan outside).scan.cell u = none) ∧
      (d.plan outside).scan.cell i = some (answer z h i).toFin := by
  refine ⟨fun u lt => (d.plan outside).scan.absent ((d.planPast outside).missed u lt),?_⟩
  simp only [Alias29.U2752.SignerLog.Reader.Scan.cell,Plan.scan,Ledger.plan,(selectPhys_some sel).1,Option.bind_some,keep,if_true]

def WriterPrefix (z : MachineState) (h : Hash) (tag : Mark) (V : VisitProgram)
    (i j : Nat) (fs : History Place) (p : Place) : Prop :=
  ∃ (L : Records) (A : Plan), Ledger z h tag V i j fs L ∧
    A.mark = tag ∧ A.word = answer z h ∧ A.Past i j fs ∧
    (∀ u f, A.failed u f ↔ ∃ q, (u,q,f) ∈ L) ∧
    selectPhys A.mark fs (A.word i) = some p ∧ A.retained p = true ∧
    (∀ u < i, A.scan.cell u = none) ∧ A.scan.cell i = some (answer z h i).toFin

theorem Trace.writer (trace : Trace z h tag V i j fs)
    (sel : selectPhys tag fs (answer z h i) = some p) : WriterPrefix z h tag V i j fs p := by
  obtain ⟨L,d⟩ := trace.ledger
  let K := fun q : Place => decide (q = p)
  have keep : K p = true := decide_eq_true rfl
  have outside : ∀ q, K q = true → ¬ excluded fs q := by
    intro q eq
    have same : q = p := of_decide_eq_true eq
    subst q
    exact (selectPhys_some sel).2
  exact ⟨L,d.plan outside,d,rfl,rfl,d.planPast outside,fun _ _ => Iff.rfl,
    sel,keep,d.cells outside sel keep⟩

theorem SelectionAt.writer (hit : SelectionAt sk m h roots tree T) :
    let z := tailEntry sk m
    let tag := Signer.TopTokens.mark roots
    ∃ i j fs p s y, WriterPrefix z h tag (visit sk m) i j fs p ∧
      ScanKept z tree h tag fs i j s ∧ Arrived z h s ∧
      evalWithAnswerFn h (visit sk m (saltAt z h i) (answer z h i) p) = Sum.inr () ∧
      Arrived z h y ∧ SelectedAt z h m (packetKey h roots) (2^25-(i+1)) y ∧
      HaltResult z h m (packetKey h roots) (2^25-(i+1)) T := by
  obtain ⟨i,j,fs,p,s,y,trace,scan,arr,sel,yes,atY,selected,halt⟩ := hit
  exact ⟨i,j,fs,p,s,y,trace.writer sel,scan,arr,yes,atY,selected,halt⟩

#print axioms Ledger.plan
#print axioms WriterPrefix

#print axioms Trace.ledger
#print axioms Ledger.planPast
#print axioms Ledger.cells
#print axioms Trace.writer
#print axioms SelectionAt.writer
end Alias29.U2752.SignerLog.CapIssue.Recorded
end
