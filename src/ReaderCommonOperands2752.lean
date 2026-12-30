import ReaderOperandBounds2752
import ReaderVerifierRelease2752

/-! Build Fields from shared machine words and literal comparisons.
See ReaderCommonOperands2752. -/
namespace Alias29.U2752.Verifier.Reference.Binding
open ShrincsGolf OracleComp
open Alias29.Images.Startup (Node)
open Uniform2752.Digest (Token)
open Uniform2752.CountScreen hiding row
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {k : Fin 4} {w v : Wire.Sig2752 k}

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (Fields)

structure Common (w v : Wire.Sig2752 k) : Prop where
  path : ∀ i, ∃ x y,
    Sibling.Good (Wire.pathMod k i) (w.path i).val x ∧
    Sibling.Good (Wire.pathMod k i) (v.path i).val y ∧ opposite w i x = opposite v i y
  leaf : ∀ l, ∃ b c x y, screen w l b = some x ∧ screen v l c = some y ∧
    BitVec.ofNat 128 (LayerFields.combined w l x) = BitVec.ofNat 128 (LayerFields.combined v l y)
  top : ∃ m n x y pk sk,
    Last.candidate w.top m x pk < 131 * 2^120 ∧ Last.candidate v.top n y sk < 131 * 2^120 ∧
    BitVec.ofNat 128 (Last.candidate w.top m x pk) = BitVec.ofNat 128 (Last.candidate v.top n y sk)

theorem Common.fields (f : Common w v)
    (salt : w.salt.val = v.salt.val) (guard : w.guard.val = v.guard.val)
    (mate : ∀ i : Fin 131, i.val < 46 → (w.marks i).val = (v.marks i).val)
    (upper : ∀ i : Fin 131, 46 ≤ i.val → (w.marks i).val = (v.marks i).val)
    (lastTip : w.lastTip.val = v.lastTip.val)
    (nonce : ∀ i, (w.leafNonce i).val = (v.leafNonce i).val)
    (ring : w.ringNonce.val = v.ringNonce.val) : Fields w v := by
  refine ⟨salt,guard,mate,upper,lastTip,nonce,ring,?_,?_,?_⟩
  · obtain ⟨m,n,x,y,p,q,hx,hy,eq⟩ := f.top
    rw [← top_value hx,eq,top_value hy]
  · intro l
    obtain ⟨b,c,x,y,hx,hy,eq⟩ := f.leaf l
    rw [← leaf_value hx,eq,leaf_value hy]
  · intro i
    obtain ⟨x,y,hx,hy,eq⟩ := f.path i
    rw [← path_value (w := w) i x hx,eq,path_value (w := v) i y hy]

#print axioms Common.fields
end Alias29.U2752.Verifier.Reference.Binding
