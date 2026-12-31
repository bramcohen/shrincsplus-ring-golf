import Uniform2752MaskLayout
namespace Alias29.U2752.OfferClass
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords PacketKind)
open Uniform2752.Reuse.Mask (Addr treeAddr)
open scoped Classical
noncomputable section
set_option autoImplicit false
structure Offer where
 layer : ℕ
 leaf : ℕ
 parent : ℕ
 deriving DecidableEq
def offerWords (w0 w1 : ℕ) : Option Offer :=
 if w0 % 256 = 4 ∧ w0 / 256 % 16 < 4 then some ⟨w0 / 256 % 16, w0 / 4096, w1⟩ else none
def offerOf (q : Query) : Option Offer :=
 if (frame q).isSome then none
 else if q.1 ≠ 0 then none
 else offerWords (unpackWord q.2 0).toNat (unpackWord q.2 1).toNat
def judgeAddr (o : Offer) : Option Addr :=
 if o.layer = 0 then
  let p := o.leaf + 512 * o.parent
  if h : p % 512 < 512 ∧ p / 512 % 1024 < 992 ∧ p / 2 ^ 28 < 412 then
   some (.leaf (⟨p % 512, h.1⟩, ⟨p / 512 % 1024, h.2.1⟩, ⟨p / 2 ^ 19 % 512, Nat.mod_lt _ (by decide)⟩,
    ⟨p / 2 ^ 28, h.2.2⟩))
  else none
 else if o.layer = 1 then treeAddr 0 (o.leaf + 1024 * o.parent)
 else if o.layer = 2 then treeAddr 1 (o.leaf + 512 * o.parent)
 else if o.layer = 3 then treeAddr 2 (o.leaf + 512 * o.parent)
 else none
end
end Alias29.U2752.OfferClass
