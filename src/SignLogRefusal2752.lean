import SignLogSites2752

/-! The six local refusal exits of the redesigned signer. Start after the
callback restores x3, with status four in x10. The tree turns that result
into zero before returning to the caller's two tests. -/
namespace Alias29.U2752.SignerLog.Refusal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

inductive Row where
  | ht0 | ht1 | ht2 | owner4 | owner5 | owner6

def Row.stop : Row → Word
  | .ht0 => 0x3da8
  | .ht1 => 0x48bc
  | .ht2 => 0x53c0
  | .owner4 => 0x7bc8
  | .owner5 => 0x83ac
  | .owner6 => 0x8c10

def Row.control : Row → Word
  | .ht0 | .ht1 | .ht2 => 0xb2000
  | .owner4 | .owner5 | .owner6 => 0x100000

def Row.caller : Row → Word
  | .ht0 => 0x1f74
  | .ht1 => 0x1e10
  | .ht2 => 0x1c88
  | .owner4 => 0x7190
  | .owner5 => 0x7248
  | .owner6 => 0x7300

def Row.failure : Row → Word
  | .ht0 => 0x8cd8
  | .ht1 => 0x143c
  | .ht2 => 0x142c
  | .owner4 | .owner5 | .owner6 => 0x8ce8

private theorem test_at (r : Row) : CodeAt image r.stop [0xffc50493,0x04048863] := by
  cases r <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem miss_at (r : Row) :
    CodeAt image (r.stop + 84) [0x00000513,0x0001b083,0x00008067] := by
  cases r <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem caller_at (r : Row) :
    CodeAt image r.caller [0x00400313,0x00651463] ∧
      CodeAt image (r.caller + 12) [0x00051463] := by
  cases r <;> constructor <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s : MachineState}

/-- The taken branch skips twenty words from the branch PC to the local miss. -/
theorem Row.to_miss (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4) :
    Steps image s 2 2 ((s.setReg .x9 0).setPC (r.stop + 84)) := by
  let u := (s.setReg .x9 0).setPC (r.stop + 4)
  have code := test_at r
  have sub : fetch image s = some (.base (.ADDI .x9 .x10 (-4))) :=
    (CodeAt.fetch code s pc).trans rfl
  have first : ordinaryStep s (.base (.ADDI .x9 .x10 (-4))) = some u := by
    change some ((s.setReg .x9 (s.getReg .x10 + (-4#64))).setPC (s.pc+4)) = _
    rw [pc,four]
    rfl
  have test : fetch image u = some (.base (.BEQ .x9 .x0 80)) :=
    (CodeAt.fetch_at code 1 _ rfl u rfl).trans rfl
  have taken : ordinaryStep u (.base (.BEQ .x9 .x0 80)) =
      some ((s.setReg .x9 0).setPC (r.stop + 84)) := by
    change some (u.setPC (r.stop + 4 + 80)) = _
    rw [BitVec.add_assoc]
    rfl
  exact .step sub first (.step test taken (.refl _))

def returned (r : Row) (s : MachineState) : MachineState :=
  (((s.setReg .x9 0).setReg .x10 0).setReg .x1 r.caller).setPC r.caller

/-- The miss zeros x10, reloads x1 from the control block and returns.
The incoming x1 and all other memory words are unrestricted. -/
theorem Row.returns (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4)
    (base : s.getReg .x3 = r.control) (link : s.getMem r.control = r.caller) :
    Steps image s 5 5 (returned r s) := by
  let u := (s.setReg .x9 0).setPC (r.stop + 84)
  let v := (u.setReg .x10 0).setPC (r.stop + 84 + 4)
  let z := (v.setReg .x1 r.caller).setPC (r.stop + 84 + 8)
  have code := miss_at r
  have li : fetch image u = some (.base (.ADDI .x10 .x0 0)) :=
    (CodeAt.fetch code u rfl).trans rfl
  have zero : ordinaryStep u (.base (.ADDI .x10 .x0 0)) = some v := rfl
  have ld : fetch image v = some (.base (.LD .x1 .x3 0)) :=
    (CodeAt.fetch_at code 1 _ rfl v rfl).trans rfl
  have load : ordinaryStep v (.base (.LD .x1 .x3 0)) = some z := by
    rw [classify_sound (m := .load .d .x1 .x3 0#64) rfl, Micro.exec, BitVec.add_zero,
      show v.getReg .x3 = r.control from base, LoadKind.width,
      if_pos (show accessValid r.control 8 = true by cases r <;> decide), LoadKind.read,
      show v.getMem r.control = r.caller from link, show v.pc = r.stop+84+4 from rfl,
      BitVec.add_assoc]
    rfl
  have ret := Steps.of_ret code 2 rfl z rfl
  rw [show z.getReg .x1 = r.caller from rfl,
    show r.caller &&& ~~~1#64 = r.caller by cases r <;> rfl] at ret
  exact (r.to_miss pc four).trans (.step li zero (.step ld load ret))

theorem returned_frame (r : Row) (s : MachineState) :
    (returned r s).pc = r.caller ∧ (returned r s).getReg .x10 = 0 ∧
      (returned r s).getReg .x1 = r.caller ∧
      RegsPreserved [.x1,.x9,.x10] s (returned r s) ∧ (returned r s).mem = s.mem := by
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  intro reg hreg
  cases reg <;> first | rfl | exact absurd hreg (by decide)

private theorem jump (r : Row) (s : MachineState) (pc : s.pc = r.caller + 16) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = r.failure ∧ (∀ i, t.getReg i = s.getReg i) ∧
      t.mem = s.mem ∧ (∀ x, t.getMem x = s.getMem x) := by
  cases r with
  | ht0 => exact Log.to_branch s pc
  | ht1 | ht2 =>
    exact Log.site (CodeAt.of_take (by decide) (by decide) (by decide) rfl) (by decide) rfl
      ⟨rfl,rfl⟩ (fun i => by cases i <;> rfl) rfl rfl s pc
  | owner4 => exact Log.to_owner₁ s pc
  | owner5 => exact Log.to_owner₂ s pc
  | owner6 => exact Log.to_owner₃ s pc

structure Missed (r : Row) (s t : MachineState) : Prop where
  pc : t.pc = r.failure
  zero : t.getReg .x10 = 0
  link : t.getReg .x1 = r.caller
  regs : RegsPreserved [.x1,.x6,.x9,.x10] s t
  mem : t.mem = s.mem

/-- x10 is already zero when the caller compares it first with four,
then with zero. The first test skips reject and the second reaches the
row's failure jump. -/
theorem Row.dispatch (r : Row) (s : MachineState) :
    ∃ t, Steps image (returned r s) 4 4 t ∧ Missed r s t := by
  let u := ((returned r s).setReg .x6 4).setPC (r.caller + 4)
  let v := u.setPC (r.caller + 12)
  let y := v.setPC (r.caller + 16)
  obtain ⟨first,last⟩ := caller_at r
  have li : fetch image (returned r s) = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch first _ rfl).trans rfl
  have four : ordinaryStep (returned r s) (.base (.ADDI .x6 .x0 4)) = some u := rfl
  have check4 : fetch image u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at first 1 _ rfl u rfl).trans rfl
  have skip : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    change some (u.setPC (r.caller + 4 + 8)) = _
    rw [BitVec.add_assoc]
    rfl
  have check0 : fetch image v = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch last v rfl).trans rfl
  have take : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some y := by
    change some (v.setPC (r.caller + 12 + 4)) = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨t,step,pc,regs,mem,_⟩ := jump r y rfl
  refine ⟨t,.step li four (.step check4 skip (.step check0 take step)),
    pc,regs .x10,regs .x1,?_,mem⟩
  intro i hi
  rw [regs]
  cases i <;> first | rfl | exact absurd hi (by decide)

/-- All six callbacks, from the status-four cut through the local failure tests. -/
theorem Row.refused (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4)
    (base : s.getReg .x3 = r.control) (link : s.getMem r.control = r.caller) :
    ∃ t, Steps image s 9 9 t ∧ Missed r s t := by
  obtain ⟨t,tail,out⟩ := r.dispatch s
  exact ⟨t,(r.returns pc four base link).trans tail,out⟩

#print axioms Row.to_miss
#print axioms Row.returns
#print axioms returned_frame
#print axioms Row.dispatch
#print axioms Row.refused
end Alias29.U2752.SignerLog.Refusal
