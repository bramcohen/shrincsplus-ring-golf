import VerifierLayerDraw2752
import VerifierWireFixed2752
import VerificationLeafRun
import HypertreeLeafAnswer
import PairWriteCode

/-! Locate the 34 setup instructions, the common leaf dispatcher
and the answer reduction in the deployed verifier. -/
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Ends src)
open LeafDispatch (Answer Ports Block)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1450000

abbrev setup.res : Result := eval% ((symRun { noAlias := true } (LayerDraw.part 649 34) 10772 34).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem setup : (symRun { noAlias := true } (LayerDraw.part 649 34) 10772 34) = some setup.res := Eq.refl (some setup.res)
#print axioms setup
abbrev finish.res : Result := eval% ((symRun {} (LayerDraw.part 697 11) 10964 11).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem finish : (symRun {} (LayerDraw.part 697 11) 10964 11) = some finish.res := Eq.refl (some finish.res)
#print axioms finish

theorem dispatch : CodeAt image 10908 LeafDispatch.code :=
  LayerDraw.partAt 683 14 (by decide)

theorem prices : setup.res.steps = 34 ∧ setup.res.cycles = 34 ∧
    finish.res.steps = 11 ∧ finish.res.cycles = 14 := by decide +kernel

def first (l : Fin 4) := (Uniform2752.CountScreen.layer l.val).plain + 6

/-- The last absorbing tier has saved three endpoints. Its high mask
is dense through the new count and zero beyond it. -/
structure Entry (s u : MachineState) (l : Fin 4) (xs : Ends) : Prop where
  pc : u.pc = 10772
  pos : u.getReg .x25 = BitVec.ofNat 64 (first l + 3)
  endpointPtr : u.getReg .x20 = src (first l) 0
  bank : PairWrite.Bank u (LayerDraw.tree s l).toNat xs (first l + 3)
  mask : (u.getReg .x24).toNat < 2^(first l + 3)
  layerWord : u.getReg .x1 = BitVec.ofNat 64 l.val
  ptr : u.getReg .x4 = LayerDraw.row l
  leaf : u.getReg .x26 = LayerDraw.leaf s l
  tree : u.getReg .x27 = LayerDraw.tree s l
  bound : (LayerDraw.leaf s l).toNat < 4096
  data : LayerDraw.Rows u

def start (u : MachineState) := setup.res.toState u

theorem Entry.steps {s u : MachineState} {l : Fin 4} {xs : Ends} (e : Entry s u l xs) :
    Steps image u 34 34 (start u) := by
  have ok : setup.res.obligs u := by
    simp only [Result.obligs,setup.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,e.layerWord,e.endpointPtr]
    rcases LayerDraw.cases4 l with rfl|rfl|rfl|rfl <;> decide +kernel
  exact symRun_sound setup (LayerDraw.partAt 649 34 (by decide)) u e.pc ok

#print axioms dispatch
#print axioms prices
#print axioms Entry.steps
end Alias29.U2752.Verifier.Leaf
