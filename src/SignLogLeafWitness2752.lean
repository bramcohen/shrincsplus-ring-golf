import SignLogLeafSteps2752
import LowerLeafGroup
import LowerLeafRanges

/-! The log leaf trace and its group witnesses. See SignLogLeafImports2752. -/
namespace Alias29.U2752.SignerLog.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerLeaf (groups Ready Group)
open LowerLeaf.All (Fixed Stored)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

inductive Trace (h : Hash) :
    MachineState → MachineState → List Query → ℕ → ℕ → Prop where
  | steps {s t k c} (run : Steps image s k c t) : Trace h s t [] k c
  | hash {q s} (op : Issued.QueryAt image q s) (one : q.blocks = 1) :
      Trace h s (writeHash s (h q)) [q] 1 0
  | trans {s t u tr xs k o j c} (first : Trace h s t tr k o) (next : Trace h t u xs j c) :
      Trace h s u (tr ++ xs) (k+j) (o+c)

def Segment (h : Hash) (s t : MachineState) : Prop := ∃ tr k o, Trace h s t tr k o

/-- The installed group witnesses use the zero link. Their actual counterparts
are the relinked states, with the same memory, inputs and outputs. -/
structure Built (l : Layer) (h : Hash) (s t : MachineState) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  fixed : Fixed s t
  cuts : ∀ g, g < groups l → ∃ a b,
    Ready l a g (s.getReg .x11) ∧ Group l h a b g (s.getReg .x11) ∧
    Segment h s (relink (s.getReg .x1) a) ∧
    Segment h (relink (s.getReg .x1) a) (relink (s.getReg .x1) b) ∧
    Segment h (relink (s.getReg .x1) b) t ∧ Fixed s a ∧ Stored l g b t

end Alias29.U2752.SignerLog.Leaf
