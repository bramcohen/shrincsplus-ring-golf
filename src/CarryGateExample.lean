import CarryGate2752

/-! Small encoded example for HT1. The signed ADDI operand for its
carry count is negative. The threshold is 7,115,953,410. -/

namespace Alias29.U2752.CarryGate.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw

def r : Ports := ⟨.x29, .x5, .x6, .x18, .x15, .x16, .x17, by decide⟩

-- LUI, ADDI, LUI, ADDI, MUL, BGEU, REMU, BNE
def image : Image := ⟨[0x0000e837, 0x90b80813, 0x0001f8b7, 0x44688893,
  0x030888b3, 0x011ef863, 0x030ef7b3, 0x01279463], []⟩

def init (qr : Word × BitVec 144) (want : Word) : MachineState :=
  let s := initialMachine.setReg .x5 (qr.2.extractLsb' 0 64)
  let s := s.setReg .x6 (qr.2.extractLsb' 64 64)
  let s := s.setReg .x29 qr.1
  let s := s.setReg .x15 0xffff
  s.setReg .x18 want

def start (x : BitVec 144) (want : Word) := init (divide 1 x) want

private theorem quotient (qr : Word × BitVec 144) (want : Word) :
    (init qr want).getReg r.q = qr.1 := rfl

private theorem rank (qr : Word × BitVec 144) (want : Word) (small : qr.2.toNat < 2^112) :
    r.index (init qr want) = qr.2.toNat := by
  change (qr.2.extractLsb' 64 64).toNat * 2^64 + (qr.2.extractLsb' 0 64).toNat = qr.2.toNat
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
  omega

private theorem fetched {s : MachineState} {i : Instruction} {im : Image}
    (pc : Word) (h : s.pc = pc) (f : fetch im (initialMachine.setPC pc) = some i) :
    fetch im s = some i := by
  rw [fetch] at f
  rw [fetch, h]
  exact f

private theorem code (x : BitVec 144) (want : Word) : r.Code 1 image (start x want) :=
  ⟨⟨fetched 0x1000 rfl rfl, fetched 0x1004 rfl rfl, fetched 0x1008 rfl rfl,
    fetched 0x100c rfl rfl, fetched 0x1010 rfl rfl⟩,
   ⟨fetched 0x1014 rfl rfl, fetched 0x1018 rfl rfl, fetched 0x101c rfl rfl⟩⟩

/-- This image exercises the gate for every HT1 draw and request,
starting with the outputs of the mathematical divider in registers. -/
theorem run (x : BitVec 144) (want : Word) :
    r.Result 1 x image (start x want) (r.after 1 (start x want)) := by
  have layer : 1 < 4 := by decide
  have bound := (Nat.mod_lt x.toNat (widths 1 layer).1).trans (widths 1 layer).2.2.2.1
  have small := (divide_eq layer x).2.trans_lt bound
  exact r.run layer x ⟨quotient (divide 1 x) want, rank (divide 1 x) want small⟩ (code x want)

def test (n : ℕ) (want : Word) (steps cycles : ℕ) (pc carry : Word) : Prop :=
  let s := start (BitVec.ofNat 144 n) want
  let u := r.after 1 s
  Steps image s steps cycles u ∧ u.pc = pc ∧ u.getReg r.carry = carry

/-- Last valid draw, a request matching only in its low 16 bits, a
different valid carry, and the first draw that skips REMU entirely. -/
theorem boundary :
    test (cutoff 1 - 1) 55562 8 14 0x1020 55562 ∧
    test (cutoff 1 - 1) (55562 + 65536) 8 14 0x1024 55562 ∧
    test (cutoff 1 - 1) 55561 8 14 0x1024 55562 ∧
    test (cutoff 1) 0 6 9 0x1024 0xffff := by
  exact ⟨⟨(run _ _).path, rfl, rfl⟩, ⟨(run _ _).path, rfl, rfl⟩,
    ⟨(run _ _).path, rfl, rfl⟩, ⟨(run _ _).path, rfl, rfl⟩⟩

#print axioms run
#print axioms boundary
end Alias29.U2752.CarryGate.Example
