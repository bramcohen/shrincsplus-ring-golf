import InitialStateStackPointer
import SignVisitRun

/-! A small signing-loop fixture for fresh inputs. The first scan skips,
the second retries, the third hashes one block and issues. Varying
the initial fuel and the encoded slot limit exercises both reject edges.
This tests control flow and costs only. -/

namespace Alias29.U2752.SignLoop.Counter.VisitExample
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Issued OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SignRetry
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3600

inductive Scans where | one | two | three

def fuel : Scans → Nat
  | .one => 1
  | .two => 2
  | .three => 3

def slots (short : Bool) : Nat := if short then 1 else 2

def image (n : Scans) (short : Bool) : Image :=
  ⟨[match n with
      | .one => 0x00100993 | .two => 0x00200993 | .three => 0x00300993,
    0x02090863, 0x020a0063,                -- 4100  branch to skip, then retry
    0x00000293, 0x00000513, 0x04000593, 0x04000613,
    0x73, 0x00100293, 0x73,                -- 4124  HASH and HALT 0
    0x001a0a13, if short then 0x00000293 else 0x00100293,
    0x0142e863,                            -- 4144  reject if slots exhausted
    0x00190913, 0xfd3966e3, 0x0040006f,    -- 4148  shared index and branch back
    0x00100293, 0x00100513, 0x73], []⟩    -- 4160  HALT 1

def demo (n : Scans) (short : Bool) : Submission :=
  ⟨⟨8⟩, ⟨160,128,192,64⟩, fun
    | .sign => image n short
    | _ => ⟨[0x00100293, 0x73], []⟩⟩

def plan : Plan := ⟨⟨0,0,1,0⟩, ⟨1,3,5,4⟩⟩

inductive Phase where | first | second | third

def visit : Visit Phase Unit
  | _, _, .first, _ => .skip .second
  | _, _, .second, _ => .retry .third
  | _, _, .third, _ => .issue

private def ready (x : Phase) (s : MachineState) :=
  s.pc = 4100 ∧ s.getReg .x18 = (match x with
    | .first => 0 | .second => 1 | .third => 2) ∧
    s.getReg .x20 = (match x with | .third => 1 | _ => 0)

variable (n : Scans) (short : Bool)

private theorem code (paid : Bool) :
    Code (image n short) (if paid then 4136 else 4148) 4100 4160 .x5 (slots short) paid := by
  cases paid
  · exact ⟨by simp, ⟨rfl, 8140, rfl, rfl⟩, ⟨4, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨fun _ => ⟨by decide, rfl, ?_, ⟨16, rfl, rfl⟩⟩,
      ⟨rfl, 8140, rfl, rfl⟩, ⟨4, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
    cases short
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨0, rfl, rfl⟩

private theorem op (pc : Word) {s : MachineState} {i : Instr}
    (decode : At (image n short) pc i) (atPC : s.pc = pc) :
    fetch (image n short) s = some (.base i) :=
  decode.fetch_at atPC

private theorem first (s : MachineState) (ok : ready .first s) :
    Steps (image n short) s 1 1 (s.setPC 4148) := by
  have i : s.getReg .x18 = 0 := ok.2.1
  refine .step (i := .base (.BEQ .x18 .x0 48)) (by rw [fetch, ok.1]; rfl) ?_ (.refl _)
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ok.1, i]
  rfl

private theorem more (s : MachineState) (j : Word) (pc : s.pc = 4100)
    (i : s.getReg .x18 = j) (nz : j ≠ 0) (k : Word) (used : s.getReg .x20 = k) :
    Steps (image n short) s 2 2 (s.setPC (if k = 0 then 4136 else 4108)) := by
  have a : Steps (image n short) s 1 1 (s.setPC 4104) := by
    refine .step (i := .base (.BEQ .x18 .x0 48)) (by rw [fetch, pc]; rfl) ?_ (.refl _)
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, pc, i,
      show s.getReg .x0 = 0 by rfl, beq_iff_eq, nz, if_false]
    rfl
  refine a.trans (show Steps (image n short) (s.setPC 4104) 1 1 _ from
    .step (i := .base (.BEQ .x20 .x0 32)) (op n short 4104 rfl rfl) ?_ (.refl _))
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
    MachineState.getReg_setPC, used, show s.getReg .x0 = 0 by rfl, beq_iff_eq]
  split_ifs <;> rfl

private def prepared (s : MachineState) :=
  let t := execInstrBr (s.setPC 4108) (.ADDI .x5 .x0 0)
  let u := execInstrBr t (.ADDI .x10 .x0 0)
  let v := execInstrBr u (.ADDI .x11 .x0 64)
  execInstrBr v (.ADDI .x12 .x0 64)

private theorem bodies (h : Hash) :
    Bodies (image n short) h plan (fuel n) (slots short) visit ready := by
  intro a _ b _ x s ok _
  cases x with
  | first =>
    refine ⟨0, 1, by simp [visit, fitsPrefix, plan], .steps (first n short s ok) (.next ?_)⟩
    refine ⟨⟨rfl,rfl,rfl⟩, 4100, 4160, .x5, code n short false, ?_⟩
    intro t _ back
    exact ⟨back.pc, back.advance.1.trans (congrArg (· + 1) ok.2.1),
      back.advance.2.2.trans ok.2.2⟩
  | second =>
    have run := more n short s 1 ok.1 ok.2.1 (by decide) 0 ok.2.2
    refine ⟨0, 2, by simp [visit, fitsPrefix, plan], .steps run (.next ?_)⟩
    refine ⟨⟨rfl,rfl,rfl⟩, 4100, 4160, .x5, code n short true, ?_⟩
    intro t _ back
    exact ⟨back.pc, back.advance.1.trans (congrArg (· + 1) ok.2.1),
      back.advance.2.2.trans (congrArg (· + 1) ok.2.2)⟩
  | third =>
    have branch := more n short s 2 ok.1 ok.2.1 (by decide) 1 ok.2.2
    have prep : Steps (image n short) (s.setPC 4108) 4 4 (prepared s) :=
      .step (i := .base (.ADDI .x5 .x0 0)) (op n short 4108 rfl rfl) rfl
        (.step (i := .base (.ADDI .x10 .x0 0)) (op n short 4112 rfl rfl) rfl
          (.step (i := .base (.ADDI .x11 .x0 64)) (op n short 4116 rfl rfl) rfl
            (.step (i := .base (.ADDI .x12 .x0 64)) (op n short 4120 rfl rfl) rfl (.refl _))))
    have q : QueryAt (image n short) (hashInput (prepared s)) (prepared s) := by
      refine ⟨op n short 4124 rfl rfl, rfl, ?_, rfl⟩
      simp only [hashArgumentsValid, show (prepared s).getReg .x10 = 0#64 by rfl,
        show (prepared s).getReg .x11 = 64#64 by rfl, show (prepared s).getReg .x12 = 64#64 by rfl]
      decide
    let t := writeHash (prepared s) (h (hashInput (prepared s)))
    have endAt : Steps (image n short) t 1 1 (execInstrBr t (.ADDI .x5 .x0 1)) :=
      .step (i := .base (.ADDI .x5 .x0 1)) (op n short 4128 rfl rfl) rfl (.refl _)
    have halt : Halt (image n short) (execInstrBr t (.ADDI .x5 .x0 1)) :=
      ⟨op n short 4132 rfl rfl, rfl, rfl⟩
    have tail : Prefix (image n short) h (Halt (image n short)) t 0 1 :=
      .steps endAt (.next halt)
    have one : (hashInput (prepared s)).blocks = 1 := by
      change ((prepared s).getReg .x11).toNat / 64 - 1 + 1 = 1
      rw [show (prepared s).getReg .x11 = 64#64 by rfl]
      decide
    have paid := Prefix.hash q tail
    rw [one] at paid
    exact ⟨1, 7, by simp [visit, fitsPrefix, plan], .steps (branch.trans prep) paid⟩

theorem run (h : Hash) (sk : SecretKey) (m : Message) :
    Run ((demo n short).image .sign) h plan (fuel n) (slots short) visit .first
      (initialState (demo n short) .sign (sk,m)) := by
  refine ⟨by cases n <;> decide, by cases short <;> decide, by cases short <;> decide,
    by decide, ready, ?_, bodies n short h⟩
  let s := initialState (demo n short) .sign (sk,m)
  let i := Instr.ADDI .x19 .x0 (BitVec.ofNat 12 (fuel n))
  have loc : s.pc = 4096 := initialState_pc _ _ _
  have decode : At (image n short) 4096 i := by cases n <;> rfl
  have pre : Steps (image n short) s 1 1 (execInstrBr s i) :=
    .step (decode.fetch_at loc) rfl (.refl _)
  have index : s.getReg .x18 = 0 := initialState_getReg_other _ _ _ _ (by decide)
  have used : s.getReg .x20 = 0 := initialState_getReg_other _ _ _ _ (by decide)
  refine .steps pre (.next ⟨⟨?_, index, used⟩, index, ?_, used⟩)
  · change s.pc + 4 = _
    rw [loc]
    rfl
  · cases n <;> rfl

/-- One scan rejects after the initial skip. Two scans reject on the
retry, with both counters exhausted when short. Three scans still
reject on the last slot when short, and otherwise issue on the last scan. -/
theorem result (h : Hash) (sk : SecretKey) (m : Message) :
    let e := evalWithAnswerFn h ((demo n short).run .sign (sk,m))
    e.cycles ≤ plan.cycles (fuel n) (slots short) ∧
    (e.output = none ↔ fuel n < 3 ∨ short = true) := by
  have checked := run n short h sk m
  have room : plan.cycles (fuel n) (slots short) < CYCLE_LIMIT := by
    cases n <;> cases short <;> decide
  refine ⟨checked.cost.2, (checked.none_iff room).trans ?_⟩
  cases n <;> cases short <;> decide

#print axioms run
#print axioms result
end Alias29.U2752.SignLoop.Counter.VisitExample
