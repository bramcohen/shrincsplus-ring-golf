import Uniform2752NonceDeepRows

/-! See ReaderLowValues2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan.RingRows (w)
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (initial pairQuery parentAt closeAt)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (nodeOf menuPair menuUnary)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Position)
open Bottom (Row Site Degree)

open Installed (U form proto operands reply unfoldU)
open Uniform2754.Compiler.Tape.ReaderService.Account (deepOperand)
open Uniform2754.Compiler.Tape.ReaderService (SitePlan)
variable (S : Loc → Word) (h : Hash) {p : Position} {hd : Limb}
    (head : hd.toNat = 231+p.val*2^8) (j : Bottom.Row) (i : Site)

open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (Follows capRad)

def stageNode (p : Position) (u : Loc → Lab) (j : Bottom.Row) (i : Site) (e : ℕ) : _root_.Alias29.U2752.Verifier.Unary.Node :=
  if he : e < 36 then limbs (u (p,j,i,⟨e,he⟩)) else ⟨0,0,0⟩

include head in
theorem ordinaryStepAt (e : ℕ) (lo : e < (Bottom.cap j).val)
    (away : j.val = 45 → e < 34) :
    _root_.Alias29.U2752.Verifier.Unary.decode (h (_root_.Alias29.U2752.Verifier.Unary.query hd (_root_.Alias29.U2752.Verifier.Unary.tag (w (initial i.val j.val)) e)
      (stageNode p (U S h) j i (e+1)))) 131 = stageNode p (U S h) j i e := by
  have small := (Bottom.cap j).isLt
  let d : Degree := ⟨e,by omega⟩
  have noSeed : ¬ (j.val = 45 ∧ d.val = 35) := by dsimp [d]; omega
  have noGuard : ¬ (j.val = 45 ∧ d.val = 34) := by dsimp [d]; omega
  have step := unfoldU S h (p,j,i,d)
  rw [unaryReply S h head j i d lo] at step
  simp only [deepOperand,SitePlan.outputLabel,if_neg noSeed,if_neg noGuard] at step
  rw [stageNode,dif_pos (by omega),stageNode,dif_pos (by omega),decode131]
  exact congrArg limbs step.symm

theorem rowCapAt (lt : j.val < 45) : _root_.Alias29.U2752.Verifier.Forward.rowCap j.val = (Bottom.cap j).val := by
  rw [_root_.Alias29.U2752.Verifier.Forward.rowCap,if_neg lt.ne]
  unfold Uniform2754.Calls.cap Bottom.cap
  split_ifs <;> rfl

include head in
theorem parentStepAt (lt : j.val < 45) :
    _root_.Alias29.U2752.Verifier.Unary.decode (h (pairQuery hd (w (initial i.val j.val+256*_root_.Alias29.U2752.Verifier.Forward.rowCap j.val))
      (limbs (U S h (p,nextRow j lt,Bottom.child i false,0)))
      (limbs (U S h (p,nextRow j lt,Bottom.child i true,0))))) 131 =
      stageNode p (U S h) j i (_root_.Alias29.U2752.Verifier.Forward.rowCap j.val) := by
  have step := unfoldU S h (p,j,i,Bottom.cap j)
  rw [pairReply S h head j i lt] at step
  simp only [deepOperand,SitePlan.outputLabel,lt.ne,false_and,if_false] at step
  rw [rowCapAt j lt,stageNode,dif_pos (Bottom.cap j).isLt,decode131]
  exact congrArg limbs step.symm

include head in
theorem parentFollows {s : MachineState} (lt : j.val < 45) (guard : s.getReg .x31 = 0) :
    Follows h hd (initial i.val j.val) (_root_.Alias29.U2752.Verifier.Forward.rowCap j.val) (capRad s (_root_.Alias29.U2752.Verifier.Forward.rowCap j.val))
      (stageNode p (U S h) j i) := by
  rw [rowCapAt j lt]
  intro e he
  rw [capRad,if_neg (fun bad => bad.2 guard)]
  exact ordinaryStepAt S h head j i e he (fun z => (lt.ne z).elim)

include head in
theorem seedFollows {s : MachineState} (nz : s.getReg .x31 ≠ 0) :
    Follows h hd (initial i.val 45) 35 (capRad s 35)
      (stageNode p (U S h) Bottom.row45 i) := by
  intro e he
  by_cases eq : e = 34
  · subst e
    rw [capRad,if_pos ⟨rfl,nz⟩,stageNode,dif_pos (by decide),stageNode,dif_pos (by decide),
      decode135]
    exact congrArg limbs (guardLabel S h head i).symm
  · rw [capRad,if_neg (fun bad => eq (by have := bad.1; omega))]
    exact ordinaryStepAt S h head Bottom.row45 i e he (fun _ => by omega)

#print axioms ordinaryStepAt
#print axioms rowCapAt
#print axioms parentStepAt
#print axioms parentFollows
#print axioms seedFollows
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
