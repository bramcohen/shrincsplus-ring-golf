import SignGateHash

/-! After the digest comparisons, a match enters coordinates. On a
miss increment x25, including on the last iteration, where the unsigned
budget test falls through to the shared three-instruction reject. -/

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire.Machine
set_option autoImplicit false
set_option maxRecDepth 5000

variable {s t u entry : MachineState} {i : Nat} {h : Hash}

theorem Frame.header (f : Frame s t) (hd : Header entry s 3) : Header entry t 3 := by
  have keep (p : Word) (hp : p ≠ 4104 ∧ p ≠ 4112 ∧ p.toNat < 4160) :
      t.getMem p = s.getMem p := f.mem _ ⟨hp.1,hp.2.1,.inl hp.2.2⟩
  exact ⟨(keep _ (by decide)).trans hd.first, (keep _ (by decide)).trans hd.m0,
    (keep _ (by decide)).trans hd.m1, (keep _ (by decide)).trans hd.m2,
    (keep _ (by decide)).trans hd.m3, (keep _ (by decide)).trans hd.pad⟩

theorem Frame.setPC (f : Frame s t) (pc : Word) : Frame s (t.setPC pc) :=
  ⟨f.regs, f.mem⟩

theorem Frame.target (f : Frame s t) (regs : RegsPreserved [.x13,.x14,.x15,.x24] t u)
    (mem : ∀ p, u.getMem p = t.getMem p) : Frame s u := by
  refine ⟨?_, fun p hp => (mem p).trans (f.mem p hp)⟩
  intro r hr
  apply (regs r ?_).trans (f.regs r hr)
  cases r <;> first | decide | exact absurd hr (by decide)

theorem jump (pc : t.pc = 0x1360) :
    Steps image t 1 1 (t.setPC 0x1378) := by
  have op : fetch image t = some (.base (.JAL .x0 24)) :=
    (CodeAt.fetch_at exit_at 0 _ rfl t pc).trans rfl
  have step : ordinaryStep t (.base (.JAL .x0 24)) =
      some (t.setPC (t.pc + signExtend21 24)) := rfl
  rw [pc] at step
  exact .step op step (.refl _)

def advance (t : MachineState) (i : Nat) : MachineState :=
  (t.setReg .x25 (BitVec.ofNat 64 (i+1))).setPC (if i+1 < 2^25 then 0x1238 else 0x136c)

theorem Ready.skip (ready : Ready entry h i s) (live : i < 2^25)
    (pc : t.pc = 0x1364) (f : Frame s t) :
    Steps image t 2 2 (advance t i) := by
  let v := execInstrBr t (.ADDI .x25 .x25 1)
  have plus : fetch image t = some (.base (.ADDI .x25 .x25 1)) :=
    (CodeAt.fetch_at exit_at 1 _ rfl t pc).trans rfl
  have vp : v.pc = 0x1368 := congrArg (· + 4) pc
  have op : fetch image v = some (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) :=
    (CodeAt.fetch_at exit_at 2 _ rfl v vp).trans rfl
  have val : t.getReg .x25 + 1 = BitVec.ofNat 64 (i+1) := by
    rw [f.regs _ (by decide), ready.ix, BitVec.ofNat_add]
    rfl
  have inc : v.getReg .x25 = BitVec.ofNat 64 (i+1) := val
  have bound : v.getReg .x26 = 2^25 := (f.regs _ (by decide)).trans ready.limit
  have lt : (v.getReg .x25).ult (v.getReg .x26) = true ↔ i+1 < 2^25 := by
    rw [BitVec.ult, decide_eq_true_eq, inc, bound, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i+1 < 2^64)]
    rfl
  have step : ordinaryStep v (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) =
      some (advance t i) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt, vp,
      advance]
    by_cases go : i+1 < 2^25
    · rw [if_pos go, if_pos go, ← val]; rfl
    · rw [if_neg go, if_neg go, ← val]; rfl
  exact .step plus rfl (.step op step (.refl _))

theorem Ready.again (ready : Ready entry h i s) (more : i+1 < 2^25)
    (f : Frame s t) : Ready entry h (i+1) (advance t i) :=
  let hd := f.header ready.header
  ⟨if_pos more, ⟨hd.first,hd.m0,hd.m1,hd.m2,hd.m3,hd.pad⟩, (f.regs _ (by decide)).trans ready.lo,
    (f.regs _ (by decide)).trans ready.hi, rfl, (f.regs _ (by decide)).trans ready.limit⟩

def halt (s : MachineState) :=
  execInstrBr (execInstrBr s (.ADDI .x5 .x0 1)) (.ADDI .x10 .x0 1)

private theorem reject_steps (pc : s.pc = 0x136c) :
    Steps image s 2 2 (halt s) ∧ fetch image (halt s) = some (.base .ECALL) := by
  let u := execInstrBr s (.ADDI .x5 .x0 1)
  have first : fetch image s = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at exit_at 3 _ rfl s pc).trans rfl
  have up : u.pc = 0x1370 := congrArg (· + 4) pc
  have second : fetch image u = some (.base (.ADDI .x10 .x0 1)) :=
    (CodeAt.fetch_at exit_at 4 _ rfl u up).trans rfl
  have endpc : (halt s).pc = 0x1374 := congrArg (· + 4) up
  exact ⟨.step first rfl (.step second rfl (.refl _)),
    (CodeAt.fetch_at exit_at 5 _ rfl _ endpc).trans rfl⟩

theorem reject (pc : s.pc = 0x136c) :
    FixedSegment image h (fun _ => False) s 0 3 := by
  obtain ⟨run, last⟩ := reject_steps pc
  exact .steps run (.closed (.stop last rfl))

theorem failure (pc : s.pc = 0x136c) (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute image (fuel+3) s) =
      ⟨.failure, halt s, 3, 0⟩ := by
  obtain ⟨run, last⟩ := reject_steps pc
  rw [show fuel+3 = fuel+1+2 from rfl, run.execute, evalWithAnswerFn_map,
    execute_halt fuel last rfl]
  rfl

#print axioms Frame.header
#print axioms Frame.setPC
#print axioms Frame.target
#print axioms jump
#print axioms Ready.skip
#print axioms Ready.again
#print axioms reject
#print axioms failure
end Alias29.U2752.Signer.Scan
