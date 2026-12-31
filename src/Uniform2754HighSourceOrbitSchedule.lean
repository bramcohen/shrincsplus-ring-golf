import Uniform2754HighSourceOrbitCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 19000
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (B : Ticket → ℕ)
structure Slot where
 t : ℕ
 u : Site
def Slot.hit (v : Slot) (k : Fin 3) (a : Ticket) := (Event.path k a).site v.t=v.u
variable (x : Fin n → Key i)
abbrev Schedule (n m : ℕ) := Finset (Fin n) → Fin m.factorial → Fin n → Slot
def routeCost (c m : ℕ) (v : Schedule n m) (b : Bucket n) :=
 Masks.ind ((survivors (survivor k y) b).card=c) *
  ∑ T ∈ ((survivors (survivor k y) b)ᶜ).powersetCard m,
    ∑ l : Fin m.factorial,∏ j ∈ T,Masks.ind ((v T l j).hit k (b j))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
