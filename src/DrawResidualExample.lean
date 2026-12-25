import DrawResidualReduce

/-! Test-only programs. The test selects ADDI with immediate 0 or 1
between the two blocks to supply the quotient correction. The programs
do not decide whether to increment. -/

namespace Alias29.U2752.DrawResidual.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw

def r : Registers := ⟨.x5, .x6, .x29, .x14, .x13, .x15, .x16, .x17, by decide⟩

def image (inc : Bool) : Image := ⟨[
  0x02ee87b3, 0x02eeb833, 0x02de88b3, 0x01180833,
  0x00f2b8b3, 0x40f282b3, 0x41030333, 0x41130333, 0x000e8793,
  if inc then 0x001e8e93 else 0x000e8e93,
  0x01d78a63, 0x00e2b8b3, 0x40e282b3, 0x40d30333, 0x41130333], []⟩

def start (x : BitVec 144) : MachineState :=
  let s := initialMachine.setReg .x5 (x.extractLsb' 0 64)
  let s := s.setReg .x6 (x.extractLsb' 64 64)
  let s := s.setReg .x14 (BitVec.ofNat 64 (newNX 0))
  let s := s.setReg .x13 (BitVec.ofNat 64 (newNX 0 / 2^64))
  s.setReg .x29 (estimate 0 x)

def adjust (inc : Bool) (s : MachineState) :=
  execInstrBr s (.ADDI .x29 .x29 (if inc then 1 else 0))

private theorem fetched {s : MachineState} {i : Instruction} {im : Image}
    (pc : Word) (h : s.pc = pc) (f : fetch im (initialMachine.setPC pc) = some i) :
    fetch im s = some i := by
  rw [fetch] at f
  rw [fetch, h]
  exact f

private theorem before (x : BitVec 144) (inc : Bool) : r.Code (image inc) (start x) :=
    ⟨⟨fetched 0x1000 rfl rfl, fetched 0x1004 rfl rfl, fetched 0x1008 rfl rfl, fetched 0x100c rfl rfl⟩,
      ⟨fetched 0x1010 rfl rfl, fetched 0x1014 rfl rfl, fetched 0x1018 rfl rfl, fetched 0x101c rfl rfl⟩,
      fetched 0x1020 rfl rfl⟩

private theorem after (inc : Bool) (s : MachineState) (pc : s.pc = 0x1028) :
    r.ReduceCode (image inc) s := by
  refine ⟨fetched 0x1028 pc rfl, ⟨fetched 0x102c ?_ rfl, fetched 0x1030 ?_ rfl,
    fetched 0x1034 ?_ rfl, fetched 0x1038 ?_ rfl⟩⟩
  · change s.pc + 4 = _; rw [pc]; rfl
  · change s.pc + 4 + 4 = _; rw [pc]; rfl
  · change s.pc + 4 + 4 + 4 = _; rw [pc]; rfl
  · change s.pc + 4 + 4 + 4 + 4 = _; rw [pc]; rfl

private theorem path (x : BitVec 144) (inc : Bool)
    (hq : ((adjust inc (r.prepared (start x))).getReg r.q).toNat = x.toNat / newNX 0) :
    let s := start x
    let u := adjust inc (r.prepared s)
    Steps (image inc) s (10 + r.cost u) (19 + r.cost u) (r.finish u) ∧
      r.output (r.finish u) = divide 0 x := by
  have hx : r.input (start x) = x.toNat % 2^128 := by
    change words (x.extractLsb' 64 64) (x.extractLsb' 0 64) = _
    rw [words, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
    omega
  have hn : r.modulus (start x) = newNX 0 := by
    change words (BitVec.ofNat 64 (newNX 0 / 2^64)) (BitVec.ofNat 64 (newNX 0)) = _
    decide +kernel
  obtain ⟨steps, _, ready, _⟩ := r.prepare (l := 0) (by decide) x hx rfl hn (before x inc)
  let t := r.prepared (start x)
  have adj : Steps (image inc) t 1 1 (adjust inc t) := by
    have f : fetch (image inc) t = some (.base (.ADDI .x29 .x29 (if inc then 1 else 0))) :=
      fetched 0x1024 rfl (by cases inc <;> rfl)
    exact .step f rfl (.refl _)
  have keep (i : Reg) (h : i ≠ r.q) : (adjust inc t).getReg i = t.getReg i := by
    change i ≠ .x29 at h
    simp only [adjust, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
  obtain ⟨final, _, eq, _⟩ := r.reduce (by decide) x ready hq keep (after inc _ rfl)
  exact ⟨(steps.trans adj).trans final, eq⟩

def test (n : ℕ) (inc : Bool) (k c q b₁ b₂ : ℕ) : Prop :=
  let x := BitVec.ofNat 144 n
  let s := start x
  let t := r.prepared s
  let u := r.finish (adjust inc t)
  (Steps (image inc) s k c u ∧ r.output u = divide 0 x) ∧
    (u.getReg r.q).toNat = q ∧ (t.getReg r.tmp).toNat = b₁ ∧ (u.getReg r.tmp).toNat = b₂

def boundary := 2^32 * newNX 0
def multiple := (2^32 + 2) * newNX 0

/-- Straddle a nonzero quotient boundary, then round the second multiple
up to a full low word to force a borrow in each subtraction. -/
theorem edges :
    test (boundary - 1) false 11 20 (2^32 - 1) 0 0 ∧
    test boundary true 15 24 (2^32) 0 0 ∧
    test (multiple + (2^64 - multiple % 2^64)) true 15 24 (2^32 + 2) 1 1 := by
  exact ⟨⟨path _ false rfl, rfl, rfl, rfl⟩, ⟨path _ true rfl, rfl, rfl, rfl⟩,
    ⟨path _ true rfl, rfl, rfl, rfl⟩⟩

#print axioms edges
end Alias29.U2752.DrawResidual.Example
