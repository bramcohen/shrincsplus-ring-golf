import SignMenuRoute2752
import SignLogCapChildPendingRoot2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Root cut and continuation". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open Uniform2752.Digest (Place)
open OwnerPath (top)
open Attached.Route (height)
set_option autoImplicit false

theorem firstHeight (p : Place) :
    top (PathWire.owner (PathWire.profile p)) = remaining (height p) 2 - 1 + 1 := by
  simp only [height,PathWire.profile,Stores.profileNumber]
  split_ifs <;> rfl

theorem routeHeight (p : Place) {j : Nat} (lo : 2 ≤ j) (hi : j < 4) :
    top (PathWire.owner (PathWire.profile p)) = remaining (height p) j - 1 + 1 := by
  rcases show j = 2 ∨ j = 3 by omega with rfl|rfl <;> exact firstHeight p

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
