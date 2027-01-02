import Uniform2752NonceOwnerRank
import Uniform2752NonceCanonical
import Uniform2752NonceLeafVector

/-! See ReaderOwnerCommon2752. -/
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

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
  (Small smallWalk smallUnpack nodeOf)

theorem nodeHigh (q : Hash) (f : Fill) (e : ℕ) : (f.node q e).hi.toNat < 2 := by
  have small : Small (f.node q e) :=
    (smallWalk q f.header f.base e 7 (f.start q) (smallUnpack _)).2
  let x := f.node q e
  change (x.hi ++ (x.mid ++ x.lo)).toNat < 2^121*131 at small
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (x.mid ++ x.lo).isLt,
    Nat.shiftLeft_eq] at small
  change x.hi.toNat < 2
  omega

variable {p : P} {o : Owner p} {t : Fin 6} {m : Rank p t} {q g : Hash}
  {z y : Zeros p} {f k : Fill}

theorem rankNode (a : AtRank q z o t m f) (e : ℕ) (le : e ≤ 7) :
    projectTriple (f.node q e) = wireLabel (vectorAt p z q o t ⟨7-e,by omega⟩ m) := by
  let d : Fin 8 := ⟨7-e,by omega⟩
  have read := atRankValue (H := fun u => q (ringQuery u))
    (v := fun j => q (ringQuery (packets p z j))) (fun _ => rfl) (fun _ => rfl) a d
  rw [show 7-d.val = e by dsimp [d]; omega] at read
  exact read

theorem commonNode (a : AtRank q z o t m f) (b : AtRank g y o t m k)
    (same : ∀ d, vectorAt p z q o t d m = vectorAt p y g o t d m)
    (e : ℕ) (le : e ≤ 7) : f.node q e = k.node g e := by
  have proj := (rankNode a e le).trans
    ((congrArg wireLabel (same ⟨7-e,by omega⟩)).trans (rankNode b e le).symm)
  have eq : nodeOf (f.node q e) = nodeOf (k.node g e) :=
    (limbsUnique (nodeOf (f.node q e)) (nodeHigh q f e)).symm.trans
      ((congrArg limbs proj).trans (limbsUnique (nodeOf (k.node g e)) (nodeHigh g k e)))
  exact congrArg asTriple eq

#print axioms nodeHigh
#print axioms rankNode
#print axioms commonNode
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
