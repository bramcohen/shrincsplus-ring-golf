import Uniform2754LightTicketRatio
import Uniform2754LightAutoUnits

/-! UNTESTED. Compute the invoice from the checked prefix amounts.
All 24 rational rows, their integer units and the load ceiling come
from the same source data. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 2200000

structure TicketInputs where
  first : Window → ℕ
  menus : Fin 3 → ℕ → Menu
  ordinary : Fin 3 → ℕ → Window → ℕ
  wild : Fin 3 → ℕ → ℕ → ℕ

namespace TicketInputs

def ratio (A : TicketInputs) (t : Fin 28) (b j : ℕ) : ℕ × ℕ :=
  if hj : j < 3 then
    let i : Fin 3 := ⟨j,hj⟩
    ticketRatio (Event.width i) (t.val+1) A.first (A.menus i) (A.ordinary i) (A.wild i) b
  else (0,1)

def bill (A : TicketInputs) (t : Fin 28) := autoBill (A.ratio t) (billWeight t)

def total (A : TicketInputs) (t : Fin 28) :=
  ((List.range 24).map fun j => (A.bill t (j/3) (j%3)).2).sum

def ceiling (A : TicketInputs) (t : Fin 28) := (A.total t + 10^6 - 1) / 10^6

theorem checked (A : TicketInputs) (t : Fin 28) :
    checkedUnits (A.bill t) (billWeight t) (A.ceiling t) = true := by
  refine checkedUnits_auto (A.ratio t) (billWeight t) (A.ceiling t) ?_ ?_ ?_
  · intro b j hb hj
    rw [ratio, dif_pos hj]
    exact ticketRatio_pos ⟨j,hj⟩ (t.val+1) A.first (A.menus ⟨j,hj⟩)
      (A.ordinary ⟨j,hj⟩) (A.wild ⟨j,hj⟩) b hb
  · intro j hj
    rw [billWeight, dif_pos hj]
    exact (Load.commonPrice (⟨j,hj⟩ : Fin 3) t * Load.unitCap ⟨j,hj⟩ * 10^6).den_pos
  · exact ceil_mul_ge (A.total t) (10^6) (by decide)

theorem charges (A : TicketInputs) (t : Fin 28) (i : Fin 3) (a : ℕ) (ha : a < 8) :
    ticketCharge (Event.width i) (t.val+1) A.first (A.menus i)
      (fun r => (A.bill t (7-r) i.val).1) (A.ordinary i) (A.wild i) a = true := by
  have eq : (fun r => (A.bill t (7-r) i.val).1) =
      fun r => ticketRatio (Event.width i) (t.val+1) A.first (A.menus i)
        (A.ordinary i) (A.wild i) (7-r) := by
    funext r
    change A.ratio t (7-r) i.val = _
    rw [ratio, dif_pos i.isLt]
  rw [eq]
  exact ticketCharge_ratio _ _ _ _ _ _ a ha

#print axioms checked
#print axioms charges
end TicketInputs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
