import Uniform2754ImagesMeter
import Uniform2754ImagesMaximum
namespace Uniform2754.Calls.Wire.Opening
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
variable (w : Width) (p : Place)
theorem meterExact (x : Bases) (r : Request) (t : Table) :
    (meter w p x r t).work = used w p x r t := by
  rw [measured,min_eq_left]
  exact Nat.add_le_add_right (rootCap ..) _

variable (x : Table → Bases) (r : Table → Request) (mass : Table → ℝ)
def invoice (t : Table) := meter w p (x t) (r t) t
theorem invoiceLaw (hn : ∀ t, 0 ≤ mass t) (hm : Unread w p mass)
    (hx : Unread w p x) (hr : Unread w p r) :
    Physical w p x r mass (invoice w p x r) (physicalFailure w p x r) where
  nonneg := hn
  stable := hm
  base := hx
  request := hr
  work h _ ok := by
    rw [invoice,meterExact,exactCharge _ _ _ h ok]
  loss h _ ok := by rw [physicalFailure,←identical _ _ _ _ h ok];exact id

theorem invoicePrice (hn : ∀ t, 0 ≤ mass t) (hm : Unread w p mass)
    (hx : Unread w p x) (hr : Unread w p r)
    (extra : Table → ℕ) (he : ∀ t, mass t ≠ 0 → extra t ≤ Sharp.allowance)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, mass t * payment (invoice w p x r t) (extra t) (physicalFailure w p x r t) s u) ≤
      (𝔼 t, mass t) * (Sharp.charge w u : ℝ) :=
  (invoiceLaw w p x r mass hn hm hx hr).sharp extra he hs hc hu
#print axioms meterExact
#print axioms invoicePrice
end
end Uniform2754.Calls.Wire.Opening
