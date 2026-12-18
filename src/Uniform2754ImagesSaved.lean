import Uniform2754ImagesOwnerOpen
import Uniform2754ImagesArray
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans)
open Alias29.U2754.Images.Format (Sig Bytes NodeCode emit readBytes roundTrip)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
set_option exponentiation.threshold 600
def fits (v : Saved) := v.lower.val < 2^120*2*131 ∧ v.upper.val < 2^120*2*131
theorem fitsLabel (x : Ans) : (labelOf x).val < 2^120*2*131 := by
  unfold labelOf packLabel
  dsimp only
  have := (Menu.label x.toFin).1.isLt
  have := (Menu.label x.toFin).2.isLt
  omega

theorem fitsSaved {w : Width} (a : Both w) (t : Fin (rootCount w)) (b c : Bool) (d e : Fin 8) :
    fits (save a t b c d e) := ⟨fitsLabel _,fitsLabel _⟩

def install (q : Sig) (v : Saved) (f : fits v) : Sig :=
  {q with
    nonces := (q.nonces.1,q.nonces.2.1,q.nonces.2.2.1,q.nonces.2.2.2.1,v.nonce)
    nodes := (q.nodes.1,fun i => if i = 0 then ⟨v.upper.val,f.2⟩ else
      if i = 1 then ⟨v.lower.val,f.1⟩ else q.nodes.2 i)}
def unpackLabel (x : NodeCode 131) : Label := ⟨x.val,by omega⟩
def unpack (q : Sig) : Saved := ⟨q.nonces.2.2.2.2,unpackLabel (q.nodes.2 1),unpackLabel (q.nodes.2 0)⟩
theorem installed (q : Sig) (v : Saved) (f : fits v) : unpack (install q v f) = v := by
  cases v
  rfl

variable (h : Packet → Ans) (p : Position) (o : Fin 64)
def verifyTwo (b c : Bool) (x : Label × Label) (d e : Fin 8) (raw : Bytes) :=
  (readBytes raw).map (fun q => check h p o b c x d e (unpack q))

theorem deliver (q : Sig) (v : Saved) (f : fits v) (b c : Bool) (x : Label × Label) (d e : Fin 8) :
    verifyTwo h p o b c x d e (Alias29.U2754.Images.Format.emit (install q v f)) = some (check h p o b c x d e v) := by
  rw [verifyTwo,roundTrip,Option.map_some,installed]

def chosen (w : Width) (l r : Base) (k : Fin (rootCount w)) (b c : Bool) (d e : Fin 8) :=
  save (w:=w) (menu h w p (sub o 0) l,menu h w p (sub o 1) r) k b c d e

theorem chosenFits (w : Width) (l r : Base) (k : Fin (rootCount w)) (b c : Bool) (d e : Fin 8) :
    fits (chosen h p o w l r k b c d e) :=
  fitsSaved (w:=w) (menu h w p (sub o 0) l,menu h w p (sub o 1) r) k b c d e

theorem roundtrip (q : Sig) (w : Width) (l r : Base) (k : Fin (rootCount w)) (b c : Bool)
    (d e : Fin 8) (u : valid (menu h w p (sub o 0) l)) (v : valid (menu h w p (sub o 1) r)) :
    verifyTwo h p o b c (pick c (pick b (l,r))) d e
      (Alias29.U2754.Images.Format.emit (install q (chosen h p o w l r k b c d e) (chosenFits h p o w l r k b c d e))) =
      some (finish h p o (route (small w) ((menu h w p (sub o 0) l).2 0) (rootTickets w k).1)
        (route (small w) ((menu h w p (sub o 1) r).2 0) (rootTickets w k).2)) := by
  rw [deliver]
  exact congrArg some (restoreOwner h w p o l r k b c d e u v)
#print axioms roundtrip
end
end Uniform2754.Calls.Wire.Opening
