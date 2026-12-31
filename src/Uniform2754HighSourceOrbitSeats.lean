import Uniform2754HighSourceOrbitPermit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable {n m : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
abbrev Seat (k : Fin 3) (y : Ticket) (n m : ℕ) :=
 Finset (Fin n) → Fin m.factorial → {v : Slot // siteEligible k y v}
def occupied (p : Ticket → Path) (c : ℕ) (v : Permit k y n m)
    (a : Seat k y n m) (b : Bucket n) (z : Ticket) :=
 Masks.ind ((survivors (survivor k y) b).card=c) *
  ∑ T ∈ ((survivors (survivor k y) b)ᶜ).powersetCard m,
    ∑ l : Fin m.factorial,Masks.ind (¬Twin.centered p (Event.path k y) z ∧
      (p z).site (a T l).val.t=(a T l).val.u) *
        ∏ j ∈ T,Masks.ind ((v.plan T l j).hit k (b j))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
