import Uniform2752NonceCanonical
import Uniform2752NonceLeafVector
import Uniform2752NonceRankFill
import SignLogA5MenuSlots2752

/-! Equal projected vectors identify each supported node. See NonceMixedRoot2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

private theorem nodeLimbs (f : Fill) (q : Hash) (e : ℕ) :
    asTriple (limbs (f.label q e)) = f.node q e := by
  have sm : Small (f.node q e) :=
    (smallWalk q f.header f.base e 7 (f.start q) (smallUnpack _)).2
  let x := f.node q e
  have high : x.hi.toNat < 2 := by
    change (x.hi ++ (x.mid ++ x.lo)).toNat < 2^121*131 at sm
    rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (x.mid ++ x.lo).isLt,
      Nat.shiftLeft_eq] at sm
    omega
  exact congrArg asTriple (limbsUnique (nodeOf x) high)

theorem mixedNode {p : P} {z w : Zeros p} {q g : Hash}
    {o : Owner p} {t : Fin 6} {i : Rank p t} {f r : Fill}
    (same : vectorAt p z q = vectorAt p w g)
    (l : AtRank q z o t i f) (u : AtRank g w o t i r)
    (e : ℕ) (he : e ≤ 7) : f.node q e = r.node g e := by
  let d : Fin 8 := ⟨7-e,by omega⟩
  have eq {a : Fill} {h : Hash} {b : Zeros p} (v : AtRank h b o t i a) :
      a.label h (7-d.val) = wireLabel (vectorAt p b h o t d i) :=
    atRankValue (H := fun j => h (ringQuery j))
      (v := fun j => h (ringQuery (packets p b j))) (fun _ => rfl) (fun _ => rfl) v d
  have val := eq l
  rw [same,← eq u,show 7-d.val = e by simp only [d]; omega] at val
  rw [← nodeLimbs f q e,← nodeLimbs r g e,val]

#print axioms nodeLimbs
#print axioms mixedNode
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
