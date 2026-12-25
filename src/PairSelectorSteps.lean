import PairSelectorData

/-! §3.4. A reference RV64 selector for the public 72-byte pair
layout. x8 points at the current control row, x9 holds the address of
the first header and x16 counts the current round and those after it.
Only x10 changes. The four instructions cost four ordinary cycles. -/

namespace Alias29.U2752.PairSelector
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (layer)
set_option autoImplicit false

/-- ADD x10,x8,x16, LBU x10,-1(x10), SLLI x10,x10,3, ADD x10,x10,x9. -/
def choose : List (BitVec 32) := [0x01040533, 0xfff54503, 0x00351513, 0x00950533]

structure Setup (s : MachineState) (base : Nat) (l : Fin 4) (i : Fin 9) : Prop where
  cursor : s.getReg .x8 = BitVec.ofNat 64 (base + row l i)
  anchor : s.getReg .x9 = 0x3608#64
  table : Present s base

def put (s : MachineState) (v : Word) := (s.setReg .x10 v).setPC (s.pc + 4#64)
def addr (s : MachineState) := s.getReg .x8 + s.getReg .x16 + signExtend12 4095#12

def result (s : MachineState) :=
  let u := put s (s.getReg .x8 + s.getReg .x16)
  let b := (s.getByte (addr s)).zeroExtend 64
  let v := put u b
  let w := put v (b <<< 3)
  put w ((b <<< 3) + s.getReg .x9)

variable {im : Image} {s t : MachineState} {pc : Word}
  {base n : Nat} {l : Fin 4} {i : Fin 9}

private theorem run (hc : CodeAt im pc choose) (hp : s.pc = pc)
    (valid : accessValid (addr s) 1 = true) : Steps im s 4 4 (result s) := by
  let u := put s (s.getReg .x8 + s.getReg .x16)
  let b := (s.getByte (addr s)).zeroExtend 64
  let v := put u b
  let w := put v (b <<< 3)
  have first : Steps im s 1 1 u := by
    have op : fetch im s = some (.base (.ADD .x10 .x8 .x16)) :=
      (CodeAt.fetch_at hc 0 0x01040533#32 rfl s (by rw [hp]; exact (BitVec.add_zero _).symm))
    exact Steps.step op rfl (Steps.refl _)
  have second : Steps im u 1 1 v := by
    have op : fetch im u = some (.base (.LBU .x10 .x10 4095#12)) :=
      CodeAt.fetch_at hc 1 0xfff54503#32 rfl u (by change s.pc + 4#64 = _; rw [hp])
    have ok : accessValid (u.getReg .x10 + signExtend12 4095#12) 1 = true := valid
    have load := Steps.of_lbu op ok
    have at_eq : u.getReg .x10 + signExtend12 4095#12 = addr s := rfl
    have byte_eq : u.getByte (addr s) = s.getByte (addr s) := by
      simp only [u, put, MachineState.getByte, MachineState.getMem_setPC,
        MachineState.getMem_setReg]
    rw [at_eq, byte_eq] at load
    exact load
  have third : Steps im v 1 1 w := by
    have op : fetch im v = some (.base (.SLLI .x10 .x10 3)) :=
      CodeAt.fetch_at hc 2 0x00351513#32 rfl v (by
        change s.pc + 4#64 + 4#64 = _
        rw [hp, BitVec.add_assoc]
        rfl)
    exact Steps.step op rfl (Steps.refl _)
  have fourth : Steps im w 1 1 (result s) := by
    have op : fetch im w = some (.base (.ADD .x10 .x10 .x9)) :=
      CodeAt.fetch_at hc 3 0x00950533#32 rfl w (by
        change s.pc + 4#64 + 4#64 + 4#64 = _
        rw [hp, BitVec.add_assoc, BitVec.add_assoc]
        rfl)
    exact Steps.step op rfl (Steps.refl _)
  exact ((first.trans second).trans third).trans fourth

theorem Setup.addr_eq (h : Setup s base l i) (cnt : s.getReg .x16 = BitVec.ofNat 64 (n+1)) :
    addr s = BitVec.ofNat 64 (base + (row l i + n)) := by
  rw [addr, h.cursor, cnt]
  have e : BitVec.ofNat 64 (n+1) = BitVec.ofNat 64 n + 1#64 := (bv_ofNat_add _ _).symm
  rw [e, BitVec.add_assoc, BitVec.add_assoc,
    show 1#64 + signExtend12 4095#12 = 0#64 by decide, BitVec.add_zero,
    bv_ofNat_add, Nat.add_assoc]

structure Chosen (s t : MachineState) (pc : Word) (p : Nat) : Prop where
  next : t.pc = pc + 16#64
  source : t.getReg .x10 = BitVec.ofNat 64 (0x3600 + 72*p + 8)
  regs : RegsPreserved [.x10] s t
  mem : ∀ a, t.getMem a = s.getMem a

theorem dispatch (hc : CodeAt im pc choose) (hp : s.pc = pc) (h : Setup s base l i)
    (cnt : s.getReg .x16 = BitVec.ofNat 64 (n+1)) (ok : n < (layer l.val).width - 1) :
    Steps im s 4 4 (result s) ∧ Chosen s (result s) pc ((layer l.val).schedule i n) := by
  have e := h.addr_eq cnt
  have spec := h.table.address l i ok
  refine ⟨run hc hp (by rw [e]; exact spec.1), ?_, ?_, ?_, fun a => rfl⟩
  · change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = _
    simp only [hp, BitVec.add_assoc]
    rfl
  · change ((s.getByte (addr s)).zeroExtend 64 <<< 3) + s.getReg .x9 = _
    rw [e, h.anchor]
    exact spec.2
  · intro r hr
    have diff : Reg.x10 ≠ r := by simpa only [List.mem_singleton, ne_eq, eq_comm] using hr
    simp only [result, put, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ diff]

#print axioms Setup.addr_eq
#print axioms dispatch
end Alias29.U2752.PairSelector
