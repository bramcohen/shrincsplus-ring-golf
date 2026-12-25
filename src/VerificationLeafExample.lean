import VerificationLeafRun

/-! Execute the public fourteen-word block with arbitrary contents,
including occupied padding positions and all three high bits set. -/

namespace Alias29.U2752.LeafDispatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 4000

namespace Example

def image : Image := ⟨code, []⟩

def start (p : Packet) : MachineState :=
  let t := (initialMachine.setReg .x8 (BitVec.ofNat 64 p.layer.val)).setReg .x10 4096
  let s := (t.setReg .x11 64).setReg .x12 4112
  s.writeWords 4096 [p.input 0, p.input 1, p.input 2, p.input 3,
    p.input 4, p.input 5, p.input 6, p.input 7]

theorem ready (p : Packet) : Ready image (start p) p := by
  refine ⟨CodeAt.self code (by decide), ⟨rfl,rfl,rfl,rfl⟩, rfl, ?_⟩
  intro j hj
  simp only [start, MachineState.writeWords]
  interval_cases j <;>
    repeat' first | exact MachineState.getMem_setMem_eq |
      rw [MachineState.getMem_setMem_ne (by decide)]

theorem decoded (p : Packet) :
    SimRun image (start p) p.run (total p.layer).steps
      (fun t a c => Output (start p) t a ∧ c = total p.layer) :=
  (ready p).sim

def last (i : Fin 4) : Packet :=
  ⟨i, 0xfedcba9876543210, 4095, BitVec.allOnes 129, BitVec.allOnes 129, BitVec.allOnes 129⟩

/-- At the largest leaf index all three high bits and both trailing
words are nonzero. The repeat must clear them and keep the tree word. -/
theorem sample :
    let p := last 2
    p.input 0 = 0x7000fff2100 ∧ p.input 6 = BitVec.allOnes 64 ∧
    p.input 7 = BitVec.allOnes 64 ∧
    p.again 0 0 = 0xfff2900 ∧ p.again 0 1 = 0xfedcba9876543210 ∧
    p.again 0 6 = 0 ∧ p.again 0 7 = 0 ∧
    candidate.leaf 0 = 1 ∧ candidate.leaf 1 = 2 ∧ candidate.leaf 2 = 2 ∧ candidate.leaf 3 = 1 := by
  decide +kernel

#print axioms decoded
#print axioms sample
end Example
end Alias29.U2752.LeafDispatch
