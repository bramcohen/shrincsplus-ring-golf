import Uniform2752NonceDeepAddress
import Uniform2752NonceGuardDecode

/-! Read the installed recursion at the exact physical pair and unary inputs. See NonceCount2752.md. -/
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

def nextRow (lt : j.val < 45) : Bottom.Row := ⟨j.val+1,by have := j.property; omega⟩

theorem unaryForm (p : Position) (d : Degree) (lo : d.val < (Bottom.cap j).val) :
    form (p,j,i,d) = .unary (p,j,i,⟨d.val+1,by have := (Bottom.cap j).isLt; omega⟩) := by
  have ne : ¬ (j.val = 45 ∧ d.val = 35) := by have := (Bottom.cap j).isLt; omega
  simp only [form,kind,proto,not_true_eq_false,if_false,ne,dif_pos lo]

theorem pairForm (p : Position) (lt : j.val < 45) :
    form (p,j,i,Bottom.cap j) = .pair (p,nextRow j lt,Bottom.child i false,0)
      (p,nextRow j lt,Bottom.child i true,0) := by
  unfold form kind
  rw [if_neg (fun e => e trivial),if_neg (fun e => Nat.ne_of_lt lt e.1),
    dif_neg (Nat.lt_irrefl _),dif_pos (show Bottom.cap j = Bottom.cap j ∧ j.val < 45 from ⟨rfl,lt⟩)]
  <;> rfl

theorem seedForm (p : Position) : form (p,Bottom.row45,i,35) = .seed := by
  unfold form kind
  rw [if_neg (by exact fun e => e trivial),if_pos (by exact ⟨rfl,rfl⟩)]

include head in
theorem unaryReply (d : Degree) (lo : d.val < (Bottom.cap j).val) :
    reply S h (U S h) (p,j,i,d) =
      h (_root_.Alias29.U2752.Verifier.Unary.query hd (_root_.Alias29.U2752.Verifier.Unary.tag (w (initial i.val j.val)) d.val)
        (limbs (U S h (p,j,i,⟨d.val+1,by have := (Bottom.cap j).isLt; omega⟩)))) := by
  have e := unaryForm j i p d lo
  have eq : kind (proto (U S h)) (p,j,i,d) = form (p,j,i,d) := rfl
  rw [unaryAt head j i d,reply,Installed.packet,operands,gen,eq,e]
  simp only [reduceCtorEq,if_false,proto]

include head in
theorem pairReply (lt : j.val < 45) :
    reply S h (U S h) (p,j,i,Bottom.cap j) =
      h (pairQuery hd (w (initial i.val j.val+256*(Bottom.cap j).val))
        (limbs (U S h (p,nextRow j lt,Bottom.child i false,0)))
        (limbs (U S h (p,nextRow j lt,Bottom.child i true,0)))) := by
  have e := pairForm j i p lt
  have eq : kind (proto (U S h)) (p,j,i,Bottom.cap j) = form (p,j,i,Bottom.cap j) := rfl
  rw [pairAt head j i (Bottom.cap j),reply,Installed.packet,operands,gen,eq,e]
  simp only [reduceCtorEq,if_false,proto]

#print axioms unaryForm
#print axioms pairForm
#print axioms seedForm
#print axioms unaryReply
#print axioms pairReply

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
