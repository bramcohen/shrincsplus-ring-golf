import ReaderInstalledDeep2752
import ReaderInstalledEquations2752

/-! See ReaderInstalledProducer2752 §30. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.ReaderService.Account (deepOperand)
open _root_.Alias29.U2752.Verifier
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.RowRead (Nodes chainLen)
open Uniform2754.Calls.Wire (Position)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def asNodes (u : Loc → Lab) (p : Position) : Nodes := fun j i k =>
  if ok : (2 ≤ j ∧ j ≤ 45) ∧ i < 2049 ∧ k < 36 then
    Unpack.node (u (p,⟨j,ok.1⟩,⟨i,ok.2.1⟩,⟨k,ok.2.2⟩)).val
  else Unpack.node 0

theorem asNodes_read (u : Loc → Lab) (p : Position) (j : Bottom.Row)
    (i : Bottom.Site) (k : Bottom.Degree) :
    asNodes u p j.val i.val k.val = Unpack.node (u (p,j,i,k)).val := by
  rw [asNodes,dif_pos (show (2 ≤ j.val ∧ j.val ≤ 45) ∧ i.val < 2049 ∧ k.val < 36 from
    ⟨j.property,i.isLt,k.isLt⟩)]
  <;> rfl

theorem chainCap (j : Bottom.Row) : chainLen j.val = (Bottom.cap j).val := by
  unfold chainLen Forward.rowCap Uniform2754.Calls.cap Bottom.cap
  split_ifs <;> first | rfl | omega

theorem formPair (p : Position) (j : Bottom.Row) (i : Bottom.Site) (lt : j.val < 45) :
    form (p,j,i,Bottom.cap j) =
      .pair (p,⟨j.val+1,by have := j.property; omega⟩,Bottom.child i false,0)
        (p,⟨j.val+1,by have := j.property; omega⟩,Bottom.child i true,0) := by
  simp [form,kind,proto,lt.ne,lt]

theorem formUnary (p : Position) (j : Bottom.Row) (i : Bottom.Site) (k : Bottom.Degree)
    (lt : k.val < (Bottom.cap j).val) :
    form (p,j,i,k) =
      .unary (p,j,i,⟨k.val+1,by have := (Bottom.cap j).isLt; omega⟩) := by
  have ne : k.val ≠ 35 := by have := (Bottom.cap j).isLt; omega
  simp [form,kind,proto,ne,lt]

#print axioms asNodes_read
#print axioms chainCap
#print axioms formPair
#print axioms formUnary
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
