import HT3CoeffTable

/-! The single-leaf interface for the branchwise keygen walk. The
export, dispatcher registers and price refer to the same oracle result. -/
namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark LeafAll Signer.HT3Coeff
open Signer.HT3Marks (Triple)
set_option autoImplicit false

def cost (g j : Nat) : ExecCost :=
  ⟨leafSteps .keygen g j, leafCycles .keygen g j, 923, 923⟩

structure Body (s t : MachineState) (g j : Nat) (lf : Top.Leaf) : Prop where
  pc : t.pc = nextPC .keygen g j (s.getReg .x1)
  regs : RegsPreserved leafRegs s t
  frame : ∀ p, OutsideLeaf .keygen (12*g+j) p → t.getMem p = s.getMem p
  dst : t.getReg .x3 = triples (12*g+j+1)
  leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g+j+1)
  offset : t.getReg .x27 = BitVec.ofNat 64 (j+1)
  triple : Triple t (12*g+j) (Top.triple lf)

/-- Exactly one leaf, starting after any coefficient refresh. -/
def LeafStep : Prop :=
  ∀ {s : MachineState} {g j X : Nat}, LeafAll.Entry .keygen s g j → j < LeafMark.size g →
    Table s g X → SimRun Image2752.image s
      (Top.leafMarks (12*g+j) (coefsOf (digits g) X)) (leafSteps .keygen g j)
      (fun t lf c => Body s t g j lf ∧ c = cost g j)

end Alias29.U2752.Keygen.LeafSim
