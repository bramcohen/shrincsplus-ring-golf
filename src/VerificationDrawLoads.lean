import Alias29Rv
import Uniform2752DrawDiv

/-! Local RV64 contracts for the answer used by the 2,752 hypertree decoder.
The starting state is the result of HASH, so its cost is outside the
ordinary steps below. Each instruction is an explicit fetch hypothesis. -/

namespace Alias29.U2752.DrawSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen.Draw (assemble read)

variable {im : Image} {s : MachineState} {a : BitVec 256}

private theorem access (hv : hashArgumentsValid s = true) :
    accessValid (s.getReg .x12) 8 = true ∧
    accessValid (s.getReg .x12 + 8) 8 = true ∧
    accessValid (s.getReg .x12 + 16) 8 = true := by
  simp only [hashArgumentsValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq,
    MEMORY_BYTES] at hv
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq,
    MEMORY_BYTES, BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl,
    show (16 : Word).toNat = 16 from rfl]
  have room := of_decide_eq_true hv.2
  refine ⟨⟨decide_eq_true ?_, hv.1.2⟩, ?_⟩ <;> omega

/-- Read the three words needed for the draw, ignoring the fourth HASH
word. The address differences suffice even before checking alignment. -/
private theorem stored (s : MachineState) (a : BitVec 256) :
    let p := s.getReg .x12
    assemble ((writeHash s a).getMem p) ((writeHash s a).getMem (p + 8))
      ((writeHash s a).getMem (p + 16)) = read a := by
  simp only [writeHash, MachineState.getMem_setPC, MachineState.writeWords]
  generalize s.getReg .x12 = p
  have sep {i j : Word} (h : i ≠ j) : p + i ≠ p + j := by
    intro e
    apply h
    simpa using congrArg (· - p) e
  have nz {j : Word} (h : (0 : Word) ≠ j) : p ≠ p + j := by simpa using sep h
  rw [show p + 8 + 8 = p + 16 from by rw [BitVec.add_assoc]; rfl,
      show p + 16 + 8 = p + 24 from by rw [BitVec.add_assoc]; rfl]
  rw [MachineState.getMem_setMem_ne (nz (show (0 : Word) ≠ 24 by decide)),
    MachineState.getMem_setMem_ne (nz (show (0 : Word) ≠ 16 by decide)),
    MachineState.getMem_setMem_ne (nz (show (0 : Word) ≠ 8 by decide)),
    MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne (sep (show (8 : Word) ≠ 24 by decide)),
    MachineState.getMem_setMem_ne (sep (show (8 : Word) ≠ 16 by decide)),
    MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne (sep (show (16 : Word) ≠ 24 by decide)),
    MachineState.getMem_setMem_eq]
  rfl

structure Loads where
  lo : Reg
  mid : Reg
  hi : Reg
  free : [lo, mid, hi, .x12, .x0].Nodup

namespace Loads
variable (r : Loads)

def first (s : MachineState) := execInstrBr s (.LD r.lo .x12 0)
def second (s : MachineState) := execInstrBr (r.first s) (.LD r.mid .x12 8)
def finish (s : MachineState) := execInstrBr (r.second s) (.LD r.hi .x12 16)

def input (s : MachineState) := assemble (s.getReg r.lo) (s.getReg r.mid) (s.getReg r.hi)

structure Code (im : Image) (s : MachineState) : Prop where
  lo : fetch im s = some (.base (.LD r.lo .x12 0))
  mid : fetch im (r.first s) = some (.base (.LD r.mid .x12 8))
  hi : fetch im (r.second s) = some (.base (.LD r.hi .x12 16))

theorem run (hv : hashArgumentsValid s = true) (code : r.Code im (writeHash s a)) :
    let t := r.finish (writeHash s a)
    Steps im (writeHash s a) 3 3 t ∧ t.pc = (writeHash s a).pc + 12 ∧
      r.input t = read a ∧
      (∀ p, t.getMem p = (writeHash s a).getMem p) ∧
      ∀ i, i ∉ [r.lo, r.mid, r.hi] → t.getReg i = s.getReg i := by
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨lm, lh, lp, lz⟩, ⟨mh, mp, mz⟩, ⟨_, hz⟩, _⟩ := nd
  obtain ⟨h0,h1,h2⟩ := access hv
  have saved : (writeHash s a).getReg .x12 = s.getReg .x12 := rfl
  have p1 : (r.first (writeHash s a)).getReg .x12 = s.getReg .x12 := by
    simp only [first, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ lp, saved]
  have p2 : (r.second (writeHash s a)).getReg .x12 = s.getReg .x12 := by
    simp only [second, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ mp, p1]
  refine ⟨.step code.lo ?_ (.step code.mid ?_ (.step code.hi ?_ (.refl _))), ?_, ?_, ?_, ?_⟩
  · have h : memoryArgumentsValid (writeHash s a) (.LD r.lo .x12 0) = true := by
      change accessValid (s.getReg .x12 + 0#64) 8 = true
      rwa [BitVec.add_zero]
    simp only [ordinaryStep, h, if_true]
    rfl
  · have h : memoryArgumentsValid (r.first (writeHash s a)) (.LD r.mid .x12 8) = true := by
      change accessValid ((r.first (writeHash s a)).getReg .x12 + 8) 8 = true
      rwa [p1]
    simp only [ordinaryStep, h, if_true]
    rfl
  · have h : memoryArgumentsValid (r.second (writeHash s a)) (.LD r.hi .x12 16) = true := by
      change accessValid ((r.second (writeHash s a)).getReg .x12 + 16) 8 = true
      rwa [p2]
    simp only [ordinaryStep, h, if_true]
    rfl
  · change (writeHash s a).pc + 4 + 4 + 4 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · simp only [input, finish, second, first, execInstrBr, MachineState.getReg_setPC,
      MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm lh), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm lm),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm mh), MachineState.getReg_setReg_ne _ _ _ _ lp,
      MachineState.getReg_setReg_ne _ _ _ _ mp, MachineState.getReg_setReg_eq lz,
      MachineState.getReg_setReg_eq mz, MachineState.getReg_setReg_eq hz, saved,
      show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    exact stored s a
  · intro p
    simp only [finish, second, first, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp only [finish, second, first, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hi.2.2), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hi.2.1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hi.1), writeHash, MachineState.getReg_writeWords]
end Loads

#print axioms Loads.run
end Alias29.U2752.DrawSteps
