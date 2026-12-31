import Uniform2754TransportQueueSiteWire
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
open Uniform2754.Calls
noncomputable section
set_option maxHeartbeats 2200000
variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
 (x : K × Coord → Menu.Label)
def form (v : Field → Half → Menu.Label) : Read Half → Read Menu.Label
 | .quarter p i n => .quarter p i n
 | .unary p j i d z => .unary p j i d (v (.step p j i d) z)
 | .half p i l r => .half p i (v (.child p i false) l) (v (.child p i true) r)
 | .owner p o l r => .owner p o (v (.top p o false) l) (v (.top p o true) r)
variable {a x}
def ownerSlot {I : Type} : Read I → Option (Position × ℕ)
 | .quarter p i _ => some (p,i.val / 4)
 | .unary p j i _ _ => some (p, if j = 1 then i.val / 4 else i.val / 2)
 | .half p i _ _ => some (p,i.val / 2)
 | .owner .. => none
def legitimate (a : K → Accepted) (r : Read Half) : Prop :=
 (∃ o, examined a o ∧ r = w.read o) ∨
  (∀ k, ownerSlot r ≠ some (w.pos k,(w.owner k).val))
section Requested
variable {I : Type} (c : Control I S) (key : I → ℕ) (v : I → Option Menu.Label)
end Requested
variable (a x)
end
end Uniform2754.Menu.Transport.QueueSite.Layout
