import Uniform2752NonceDeepClose

/-! Account for the initial seed and the exceptional guard before ordinary closure. See NonceCount2752.md. -/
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

theorem seedLabel (p : Position) :
    U S h (p,Bottom.row45,i,35) = Bottom.firstWord (S (p,Bottom.row45,i,35)).toFin := by
  rw [unfoldU,reply,if_pos (seedForm i p),deepOperand,if_pos (by exact ⟨rfl,rfl⟩)]

include head in
theorem guardLabel :
    U S h (p,Bottom.row45,i,34) = Bottom.guardWord
      (h (_root_.Alias29.U2752.Verifier.Unary.query hd (_root_.Alias29.U2752.Verifier.Unary.tag (w (initial i.val 45)) 34)
        (limbs (U S h (p,Bottom.row45,i,35))))).toFin := by
  rw [unfoldU S h (p,Bottom.row45,i,34),unaryReply S h head Bottom.row45 i 34 (by decide)]
  rw [deepOperand,if_neg (fun e => (by decide : (34 : ℕ) ≠ 35) e.2),
    SitePlan.outputLabel,if_pos (by exact ⟨rfl,rfl⟩)] <;> rfl

include head in
theorem seedClose :
    closeAt h hd (w (initial i.val 45)) 135 35
      (limbs (Bottom.firstWord (S (p,Bottom.row45,i,35)).toFin)) =
      limbs (U S h (p,Bottom.row45,i,0)) := by
  have next := ordinaryClose S h head Bottom.row45 i 34 (by decide) (by decide) (fun _ => le_rfl)
  change _root_.Alias29.U2752.Verifier.Unary.ordinary h hd (w (initial i.val 45)) 34
    (limbs (U S h (p,Bottom.row45,i,34))) = _ at next
  rw [guardLabel S h head i,seedLabel S h i p] at next
  rw [show 35 = 34+1 from rfl,closeAt,decode135]
  exact next

#print axioms seedLabel
#print axioms guardLabel
#print axioms seedClose

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
