import VerificationDrawCorrect

/-! An encoded test fixture for the two sides of the first quotient
boundary. Here the estimate is zero, so the first two loaded words already
contain the complete residual. This shortcut does not work in general.
All 112 unused answer bits are set. -/

namespace Alias29.U2752.DrawSteps.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw

def e : Estimate := ⟨⟨.x5, .x6, .x7, by decide⟩, .x28, .x29, .x30, by decide⟩
def c : Correct := ⟨.x29, .x6, .x5, .x13, .x14, by decide⟩

-- HASH, LD × 3, SLLI, SRLI, OR, MULHU, SRLI, BLTU × 3, ADDI.
def image : Image := ⟨[0x73, 0x00063283, 0x00863303, 0x01063383,
  0x03039e13, 0x01035e93, 0x01ceeeb3, 0x03eebeb3, 0x01fede93,
  0x00d36863, 0x0066e463, 0x00e2e463, 0x001e8e93], []⟩

def initial : MachineState :=
  let s := (initialMachine.setReg .x11 64).setReg .x12 64
  let s := s.setReg .x13 (BitVec.ofNat 64 (newNX 0 / 2^64))
  let s := s.setReg .x14 (BitVec.ofNat 64 (newNX 0))
  s.setReg .x30 (reciprocal 0)

def start (x : ℕ) := writeHash initial (BitVec.ofNat 256 (x + (2^112-1)*2^144))

set_option maxRecDepth 3000 in
private theorem fetched {s : MachineState} {i : Instruction} (pc : Word) (h : s.pc = pc)
    (f : fetch image (initialMachine.setPC pc) = some i) :
    fetch image s = some i := by
  rw [fetch] at f
  rw [fetch, h]
  exact f

private theorem path (x : ℕ) :
    let s := start x
    let t := e.after s
    Steps image s (8 + c.cost t) (11 + c.cost t) (c.finish t) := by
  have loads : e.src.Code image (start x) :=
    ⟨fetched 0x1004 rfl rfl, fetched 0x1008 rfl rfl, fetched 0x100c rfl rfl⟩
  have est : e.Code image (e.src.finish (start x)) :=
    ⟨fetched 0x1010 rfl rfl, fetched 0x1014 rfl rfl, fetched 0x1018 rfl rfl,
     fetched 0x101c rfl rfl, fetched 0x1020 rfl rfl⟩
  have corr : c.Code image (e.after (start x)) :=
    ⟨fetched 0x1024 rfl rfl, fetched 0x1028 rfl rfl, fetched 0x102c rfl rfl,
     fetched 0x1030 rfl rfl⟩
  have h := e.from_hash (l := 0) (by decide) (s := initial) rfl rfl loads est
  exact h.1.trans (c.run corr)

def test (x n cycles q : ℕ) : Prop :=
  let s := start x
  let t := e.after s
  let u := c.finish t
  Steps image s n cycles u ∧ (e.src.input t).toNat = x ∧
    (t.getReg e.q).toNat = 0 ∧ (u.getReg c.q).toNat = q ∧ u.pc = 0x1034

theorem boundary :
    test (newNX 0 - 1) 11 14 0 ∧ test (newNX 0) 12 15 1 := by
  exact ⟨⟨path _, rfl, rfl, rfl, rfl⟩, ⟨path _, rfl, rfl, rfl, rfl⟩⟩

#print axioms boundary
end Alias29.U2752.DrawSteps.Example
