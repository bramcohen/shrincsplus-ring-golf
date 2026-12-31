import SuffixBankData

/-! §3.4. Read one digit bucket of the public word decoder. x8 points to
the table for the remaining suffix, x13 holds the sum, x14 the trial
digit and x15 the result. The guarded version skips the memory access
when the digit exceeds the sum. -/

namespace Alias29.U2752.SuffixBank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Rank.WordScan (Table build branch lookup branch_eq table_ok)
open Uniform2753.CountScreen (Digits)
set_option autoImplicit false

/-- SUB x15,x13,x14, SLLI x15,x15,3, ADD x15,x8,x15, LD x15,0(x15). -/
def load : List (BitVec 32) := [0x40e687b3, 0x00379793, 0x00f407b3, 0x0007b783]

/-- Clear x15 and branch past the four-word load on unsigned underflow. -/
def code : List (BitVec 32) := 0x00000793 :: 0x00e6ea63 :: load

abbrev loadRun.res : Result := eval% ((symRun {} load 0x1000#64 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem loadRun : (symRun {} load 0x1000#64 5) = some loadRun.res := Eq.refl (some loadRun.res)
#print axioms loadRun

structure Output (s u : MachineState) (delta value : Word) : Prop where
  pc : u.pc = s.pc + delta
  word : u.getReg .x15 = value
  regs : RegsPreserved [.x15] s u
  mem : ∀ a, u.getMem a = s.getMem a

variable {im : Image} {s : MachineState} {base : Nat} {t : Table}

/-- Four cycles suffice if the caller already knows the digit fits. -/
theorem inRange (hc : CodeAt im s.pc load) (stored : Stored s base t)
    (ptr : s.getReg .x8 = BitVec.ofNat 64 base) (small : (s.getReg .x13).toNat < 436)
    (le : s.getReg .x14 ≤ s.getReg .x13) :
    ∃ u, Steps im s 4 4 u ∧ Output s u 16#64 (branch t (s.getReg .x13) (s.getReg .x14)) := by
  let i := s.getReg .x13 - s.getReg .x14
  have hi : i.toNat < 436 := by
    unfold i
    rw [BitVec.toNat_sub_of_le le]
    omega
  have offset : i <<< (3 : Nat) = BitVec.ofNat 64 (8 * i.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, BitVec.toNat_ofNat]
  have addrEq : s.getReg .x8 + (i <<< (3 : Nat)) = BitVec.ofNat 64 (base + 8*i.toNat) := by
    rw [ptr, offset, bv_ofNat_add]
  have valid : loadRun.res.obligs s := by
    change accessValid (s.getReg .x8 + (i <<< (3 : Nat)) + 0#64) 8 = true
    rw [BitVec.add_zero, addrEq]
    exact stored.valid _ hi
  have run := symRun_reloc loadRun rfl hc s rfl valid
  rw [show loadRun.res.pc.eval s = 0x1000#64 + 16#64 by rfl, bv_reloc_pc0] at run
  refine ⟨_,run,rfl,?_,SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  change s.getMem (s.getReg .x8 + (i <<< (3 : Nat))) = _
  rw [addrEq, stored.word _ hi, branch, if_pos le, lookup, dif_pos hi]

def cost (sum digit : Word) := if digit ≤ sum then 6 else 2

theorem run (hc : CodeAt im s.pc code) (stored : Stored s base t)
    (ptr : s.getReg .x8 = BitVec.ofNat 64 base) (small : (s.getReg .x13).toNat < 436) :
    let fee := cost (s.getReg .x13) (s.getReg .x14)
    ∃ u, Steps im s fee fee u ∧ Output s u 24#64 (branch t (s.getReg .x13) (s.getReg .x14)) := by
  let v := (s.setReg .x15 0).setPC (s.pc + 4#64)
  let off := if s.getReg .x14 ≤ s.getReg .x13 then 8#64 else 24#64
  let m := v.setPC (s.pc + off)
  have op : fetch im s = some (.base (.ADDI .x15 .x0 0)) := CodeAt.fetch hc _ rfl
  have test : fetch im v = some (.base (.BLTU .x13 .x14 20)) :=
    CodeAt.fetch_at hc 1 0x00e6ea63#32 rfl v rfl
  have gate : Steps im s 2 2 m := by
    refine Steps.step (t:=v) op rfl (Steps.step test ?_ (.refl _))
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
      BitVec.ult_eq_decide, decide_eq_true_eq, show v.getReg .x13 = s.getReg .x13 by rfl,
      show v.getReg .x14 = s.getReg .x14 by rfl, show v.pc = s.pc + 4#64 by rfl, BitVec.add_assoc]
    by_cases lt : (s.getReg .x13).toNat < (s.getReg .x14).toNat
    · have bad := mt BitVec.le_def.mp (not_le.mpr lt)
      rw [if_pos lt]
      unfold m off
      rw [if_neg bad]
      rfl
    · have le := BitVec.le_def.mpr (not_lt.mp lt)
      rw [if_neg lt]
      unfold m off
      rw [if_pos le]
      rfl
  have kept : RegsPreserved [.x15] s m := by
    intro r hr
    have ne : Reg.x15 ≠ r := by simpa only [List.mem_singleton, ne_eq, eq_comm] using hr
    simp only [m, v, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ ne]
  dsimp only [cost]
  by_cases le : s.getReg .x14 ≤ s.getReg .x13
  · rw [if_pos le]
    have atLoad : CodeAt im m.pc load := by
      change CodeAt im (s.pc + off) load
      rw [show off = 8#64 from if_pos le]
      exact CodeAt.sub hc 2 4 (by decide)
    have row : Stored m base t := ⟨stored.aligned, stored.fits, stored.word⟩
    obtain ⟨u,steps,out⟩ := inRange atLoad row ptr small le
    refine ⟨u, gate.trans steps, ?_, out.word, ?_, out.mem⟩
    · rw [out.pc, show m.pc = s.pc + off from rfl, show off = 8#64 from if_pos le, BitVec.add_assoc]
      rfl
    · exact fun r hr => (out.regs r hr).trans (kept r hr)
  · rw [if_neg le, branch, if_neg le]
    exact ⟨m, gate, by change s.pc + off = _; rw [show off = 24#64 from if_neg le],
      rfl, kept, fun _ => rfl⟩

/-- One trial at an arbitrary recursive digit. The table pointer must
advance to the tail before this trial, even at the final digit. -/
theorem bucket {l : Fin 4} {r : Bool} {d n : Nat} {w : Digits (n+1)}
    (hc : CodeAt im s.pc code) (h : Present s base tables) (ref : Ref l r d w)
    (ptr : s.getReg .x8 = BitVec.ofNat 64 (addr base (slot l r (d+1))))
    (small : (s.getReg .x13).toNat < 436) :
    let fee := cost (s.getReg .x13) (s.getReg .x14)
    ∃ u, Steps im s fee fee u ∧
      Output s u 24#64 (branch (build (Fin.tail w)).table (s.getReg .x13) (s.getReg .x14)) ∧
      (u.getReg .x15).toNat =
        Uniform2752.Rank.digitBlock w (s.getReg .x13).toNat (s.getReg .x14).toNat := by
  obtain ⟨u,steps,out⟩ := run hc (h.atRef ref.tail) ptr small
  exact ⟨u, steps, out, by rw [out.word]; exact branch_eq (table_ok ref.tail.fits) _ small _⟩

#print axioms inRange
#print axioms run
#print axioms bucket
end Alias29.U2752.SuffixBank
