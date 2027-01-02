import Uniform2752NonceDeepReply

/-! Close each ordinary unary tower by induction on its starting degree. See NonceCount2752.md. -/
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

include head in
theorem ordinaryClose (e : ℕ) (he : e < 36) (cap : e ≤ (Bottom.cap j).val)
    (away : j.val = 45 → e ≤ 34) :
    _root_.Alias29.U2752.Verifier.Unary.ordinary h hd (w (initial i.val j.val)) e
      (limbs (U S h (p,j,i,⟨e,he⟩))) = limbs (U S h (p,j,i,0)) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    let d : Degree := ⟨e,by omega⟩
    have lo : d.val < (Bottom.cap j).val := cap
    have noSeed : ¬ (j.val = 45 ∧ d.val = 35) := by dsimp [d]; omega
    have noGuard : ¬ (j.val = 45 ∧ d.val = 34) := by dsimp [d]; omega
    have step := unfoldU S h (p,j,i,d)
    rw [unaryReply S h head j i d lo] at step
    simp only [deepOperand,SitePlan.outputLabel,if_neg noSeed,if_neg noGuard] at step
    rw [_root_.Alias29.U2752.Verifier.Unary.ordinary,decode131]
    have next := ih (by omega) (by omega) (by omega)
    change _root_.Alias29.U2752.Verifier.Unary.ordinary h hd (w (initial i.val j.val)) e
      (limbs (U S h (p,j,i,d))) = _ at next
    rw [step] at next
    exact next

include head in
theorem parentClose (lt : j.val < 45) :
    parentAt h hd j.val i.val (_root_.Alias29.U2752.Verifier.Forward.rowCap j.val)
      (limbs (U S h (p,nextRow j lt,Bottom.child i false,0)),
       limbs (U S h (p,nextRow j lt,Bottom.child i true,0))) =
      limbs (U S h (p,j,i,0)) := by
  have cap : _root_.Alias29.U2752.Verifier.Forward.rowCap j.val = (Bottom.cap j).val := by
    rw [_root_.Alias29.U2752.Verifier.Forward.rowCap,if_neg lt.ne]
    unfold Uniform2754.Calls.cap Bottom.cap
    split_ifs <;> rfl
  have step := unfoldU S h (p,j,i,Bottom.cap j)
  rw [pairReply S h head j i lt] at step
  simp only [deepOperand,SitePlan.outputLabel,lt.ne,false_and,if_false] at step
  have next := ordinaryClose S h head j i _ (Bottom.cap j).isLt le_rfl (fun e => (lt.ne e).elim)
  rw [step] at next
  rw [parentAt,cap,decode131]
  exact next

#print axioms ordinaryClose
#print axioms parentClose

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
