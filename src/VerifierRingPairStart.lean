import VerifierRingPairSerial

/-! Execute the pair setup from PC 6756. The cap byte and column
come from the same saved word. Only x7 gets the nonce. -/
namespace Alias29.U2752.Verifier.RingPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000

abbrev startPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x9) (.c 26#64))
  let e1 : E := (.ld (.reg .x8))
  let e2 : E := (.un (.ld .hu 0) e1)
  let e3 : E := (.bin .sll e2 (.c 14#64))
  let e4 : E := (.bin .add e0 e3)
  let e5 : E := (.bin .add e4 (.c 0x100#64))
  let e6 : E := (.un (.ld .bu 5) e1)
  let e7 : E := (.bin .sll e6 (.c 8#64))
  let e8 : E := (.bin .add e5 e7)
  ⟨⟨{ RegFile.init with r6 := (.c 1#64), r7 := e8, r28 := e8, r29 := e5 }, [], [.valid ⟨(some (.reg .x8)), 5#64⟩ 1, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 0#64⟩ 2]⟩, (.ite .ne (.reg .x9) (.c 1#64) (.c 0x1a94#64) (.c 0x1a90#64)), .branch, 11, 11⟩
theorem startPair : (symRun {} (part 65 11) (pc 65) 11) = some startPair.res := by rfl
abbrev inject.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.bin .or (.reg .x7) (.reg .x30)) }, [], []⟩, (.c 0x1a94#64), .fuel, 1, 1⟩
theorem inject : (symRun {} (part 76 1) (pc 76) 1) = some inject.res := by rfl

structure Ports (s : MachineState) : Prop where
  radix : s.getReg .x3 = 131
  mode : s.getReg .x5 = 0
  input : s.getReg .x10 = 4096
  len : s.getReg .x11 = 64
  output : s.getReg .x12 = 4160
  pad : s.getMem 4112 = 0

structure Entry (s : MachineState) (i : Nat) : Prop where
  pc : s.pc = 6756
  bound : i < 45
  addr : s.getReg .x8 = Forward.slot i
  index : s.getReg .x9 = BitVec.ofNat 64 i
  ports : Ports s

def temp := [Reg.x6,.x7,.x28,.x29]

structure Marked (s t : MachineState) (i : Nat) : Prop where
  pc : t.pc = 6804
  start : t.getReg .x29 = base i (row s i)
  current : t.getReg .x28 = lane i (row s i)
  request : t.getReg .x7 = serial s i
  regs : RegsPreserved temp s t
  mem : ∀ p, t.getMem p = s.getMem p

variable {s t u : MachineState} {i : Nat}

private theorem valid (f : Entry s i) : startPair.res.obligs s := by
  have small := f.bound
  have pos := Forward.slot_nat (i := i) (by omega)
  have al : (Forward.slot i).toNat % 8 = 0 := by rw [pos]; omega
  have cap : accessValid (Forward.slot i + 5#64) 1 = true := by
    apply accessValid_of_nat <;> simp only [BitVec.toNat_add,pos,BitVec.toNat_ofNat,MEMORY_BYTES] <;>
      omega
  have half : accessValid (Forward.slot i + 0#64) 2 = true := by
    rw [BitVec.add_zero]
    apply accessValid_of_nat <;> rw [pos] <;> first | omega | unfold MEMORY_BYTES; omega
  simp only [Result.obligs,startPair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
    f.addr,cap,half,al,true_and]

private theorem one (f : Entry s i) : s.getReg .x9 = 1#64 ↔ i = 1 := by
  have := f.bound
  rw [f.index, ← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem Entry.mark (f : Entry s i) :
    ∃ t, Steps image s (11+extra i) (11+extra i) t ∧ Marked s t i := by
  have steps := run 65 11 startPair (by decide) s f.pc (valid f)
  let u := startPair.res.toState s
  have a : u.getReg .x29 = base i (row s i) := by
    change (s.getReg .x9 <<< (26 : Nat)) +
      ((extractHalfword (s.getMem (s.getReg .x8)) 0).zeroExtend 64 <<< (14 : Nat)) + 256#64 = _
    rw [f.index,f.addr]; rfl
  have b : u.getReg .x28 = lane i (row s i) := by
    change u.getReg .x29 +
      ((extractByte (s.getMem (s.getReg .x8)) 5).zeroExtend 64 <<< (8 : Nat)) = _
    rw [a,f.addr,cap_shift]; rfl
  have p : u.pc = if s.getReg .x9 = 1#64 then 6800 else 6804 := by
    simp only [u,Result.toState_pc,startPair.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    rfl
  have keep : RegsPreserved temp s u := SymState.regsPreserved rfl s _
  simp only [one f] at p
  unfold extra
  split
  next h =>
    rw [if_pos h] at p
    have e := run 76 1 inject (by decide) u p trivial
    refine ⟨_,steps.trans e,rfl,a,b,?_,?_,fun _ => rfl⟩
    · change u.getReg .x28 ||| s.getReg .x30 = _
      simp only [b,serial,if_pos h]
    · exact keep.trans (SymState.regsPreserved (clob := temp) rfl u _)
        (fun _ h => h) (fun _ h => h)
  next h =>
    rw [if_neg h] at p
    refine ⟨_,steps,p,a,b,?_,keep,fun _ => rfl⟩
    simp only [serial,if_neg h]
    exact b

#print axioms Entry.mark
end Alias29.U2752.Verifier.RingPair
