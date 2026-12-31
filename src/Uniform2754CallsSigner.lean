import Uniform2754CallsHypertree
namespace Uniform2754.Calls.Hypertree
open Alias29.U2754.Digest (Answer Place)
open Digest (Mark Failure Stage Plan width)
open Retry (Attempt)
open Sharp (allowance)
open Wire (Table Unread Bases)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
structure VisitData (w : Width) (q : Wire.Place) where
 x : Table → Bases
 request : Table → Request
 extra : Table → ℕ
 upper : Table → Program
 previous : Table → Visit w
 previousFail : Table → Bool
 saved : Table → Tape 0
 available : Unread w q x
 before : Unread w q request
 within : ∀ t, extra t ≤ allowance
namespace VisitData
variable {w : Width} {q : Wire.Place} (v : VisitData w q)
end VisitData
structure State (H : Type) where
 data : H
 entry : ℕ → Failure
namespace State
variable {H : Type} (h : State H)
end State
variable {H : Type}
structure Instructions (H : Type) (addr : Place ↪ Wire.Place) where
 mark : Mark
 task : Answer → (s : Place) → VisitData (width s) (addr s)
 next : Answer → Table → Path → Stage → H
namespace Instructions
variable {addr : Place ↪ Wire.Place} (d : Instructions H addr) (j : ℕ) (h : State H)
end Instructions
variable {addr : Place ↪ Wire.Place}
end
end Uniform2754.Calls.Hypertree
