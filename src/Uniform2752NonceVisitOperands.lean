import Uniform2752NonceUnaryMembers

/-! Read the two ordered operands as tips of the chosen vector. See NonceCount2752.md. -/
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


open Physical (Slot nextSlot child)
open Installed (MiddleVisit Menu)
open Installed.Supplier (Var)
variable {p : P} {L : Vectors} {m : Menu Var} {g : Hash} {o : Owner p} {t : Fin 6}

theorem Vectors.operandTips (yes : L.success p) (h : t.val < 2)
    (i : Rank p t) (mem : yes.choose.2.2.present o t i) :
    let f := yes.choose.2.2.readFill o t i
    projectTriple f.left = wireLabel (Width.tip (L p) o t h i false) ∧
    projectTriple f.right = wireLabel (Width.tip (L p) o t h i true) := by
  let a : Reading p := yes.choose
  let q := a.2.1
  let z := physicalZeros a.1 q p
  have real : a.2.2.Realized a.1 q := yes.choose_spec.1
  have rank := a.2.2.readRank real.1 real.2.1 (a.2.2.realOperands real) o t i mem
  rw [AtRank,dif_pos h] at rank
  obtain ⟨_,_,f,each,left,right⟩ := rank
  have tip (b : Bool) : (f b).label q 0 = wireLabel (Width.tip (L p) o t h i b) := by
    let u := Width.child t h b
    have no : ¬ u.val < 2 := by simp only [u,Width.child]; omega
    have atQ : AtRank q z o u (branchIndex h i b) (f b) := by
      rw [AtRank,dif_neg no]
      exact each b
    have eq : vectorAt p z q o u 7 (branchIndex h i b) = L p o u 7 (branchIndex h i b) :=
      congrArg (fun v : Width.Labels (width p) Alphabet => v o u 7 (branchIndex h i b))
        yes.choose_spec.2
    refine Eq.trans ?_ (congrArg wireLabel eq)
    exact atRankValue (H := fun r => q (ringQuery r))
      (v := fun j => q (ringQuery (packets p z j))) (fun _ => rfl) (fun _ => rfl) atQ 7
  change projectTriple (a.2.2.readFill o t i).left = _ ∧
    projectTriple (a.2.2.readFill o t i).right = _
  rw [left,right]
  exact ⟨tip false,tip true⟩

#print axioms Vectors.operandTips


end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
