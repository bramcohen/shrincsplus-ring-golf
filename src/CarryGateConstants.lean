import Alias29Rv
import Uniform2752Draw

/-! Constants for the 2,752 draw test. Load the layer's carry count and
the common copy count with LUI and ADDI. MUL forms the 33-bit threshold
in a full word. The code and register choices are explicit hypotheses. -/

namespace Alias29.U2752.CarryGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen (newCT)
open Uniform2753.CountScreen.Rates (hits)

/-- ADDI sign-extends bit 11, so round the upper part up when it is set. -/
def upper (n : ℕ) := BitVec.ofNat 20 ((n + 2048) / 4096)
def lower (n : ℕ) := BitVec.ofNat 12 n
def literal (n : ℕ) := luiVal (upper n) + signExtend12 (lower n)

theorem constants : ∀ l < 4, (literal (newCT l)).toNat = newCT l ∧
    (literal hits * literal (newCT l)).toNat = hits * newCT l ∧
    2^32 ≤ hits * newCT l ∧ hits * newCT l < 2^33 := by
  decide +kernel

structure Ports where
  q : Reg
  lo : Reg
  hi : Reg
  want : Reg
  carry : Reg
  count : Reg
  limit : Reg
  free : [q, lo, hi, want, carry, count, limit, .x0].Nodup

namespace Ports
variable (r : Ports) {l : ℕ} {im : Image} {s : MachineState}

def put (l : ℕ) (s : MachineState) := execInstrBr s (.LUI r.count (upper (newCT l)))
def add (l : ℕ) (s : MachineState) := execInstrBr (r.put l s) (.ADDI r.count r.count (lower (newCT l)))
def putHits (l : ℕ) (s : MachineState) := execInstrBr (r.add l s) (.LUI r.limit (upper hits))
def addHits (l : ℕ) (s : MachineState) := execInstrBr (r.putHits l s) (.ADDI r.limit r.limit (lower hits))
def setup (l : ℕ) (s : MachineState) := execInstrBr (r.addHits l s) (.MUL r.limit r.limit r.count)

structure SetupCode (l : ℕ) (im : Image) (s : MachineState) : Prop where
  put : fetch im s = some (.base (.LUI r.count (upper (newCT l))))
  add : fetch im (r.put l s) = some (.base (.ADDI r.count r.count (lower (newCT l))))
  putHits : fetch im (r.add l s) = some (.base (.LUI r.limit (upper hits)))
  addHits : fetch im (r.putHits l s) = some (.base (.ADDI r.limit r.limit (lower hits)))
  setup : fetch im (r.addHits l s) = some (.base (.MUL r.limit r.limit r.count))

theorem load (hl : l < 4) (code : r.SetupCode l im s) :
    let t := r.setup l s
    Steps im s 5 8 t ∧ t.pc = s.pc + 20 ∧
    (t.getReg r.count).toNat = newCT l ∧ (t.getReg r.limit).toNat = hits * newCT l ∧
    (∀ p, t.getMem p = s.getMem p) ∧
    ∀ i, i ≠ r.count → i ≠ r.limit → t.getReg i = s.getReg i := by
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨_, _, _, _, _, ⟨cl, cz⟩, lz, _⟩ := nd
  refine ⟨.step code.put rfl (.step code.add rfl (.step code.putHits rfl
    (.step code.addHits rfl (.step code.setup rfl (.refl _))))), ?_, ?_, ?_, ?_, ?_⟩
  · change s.pc + 4 + 4 + 4 + 4 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  · simp only [setup, addHits, putHits, add, put, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm cl), MachineState.getReg_setReg_eq cz]
    exact (constants l hl).1
  · simp only [setup, addHits, putHits, add, put, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm cl), MachineState.getReg_setReg_eq cz,
      MachineState.getReg_setReg_eq lz]
    exact (constants l hl).2.1
  · intro p
    simp only [setup, addHits, putHits, add, put, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg]
  · intro i ic il
    simp only [setup, addHits, putHits, add, put, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ic), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm il)]
end Ports

#print axioms constants
#print axioms Ports.load
end Alias29.U2752.CarryGate
