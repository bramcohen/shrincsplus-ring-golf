import Uniform2754ChainOrderedProofLateSum
import Uniform2754ChainOrderedProofLateCharge
import Uniform2754ChainOrderedProofLateSchedule

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

namespace LateSchedule

def total (L : LateSchedule) (n : ℕ) (m : Fin 9) : ℚ :=
  classCharge n (m.val+3) *
    if m.val < 2 then
      ∑ g ∈ templates 11 (m.val+3), avg (L.price g)
    else (templates 11 (m.val+3)).card * L.ceiling

theorem total_eq (L : LateSchedule) (n : ℕ) (m : Fin 9) :
    L.total n m = ∑ g ∈ templates 11 (m.val+3), charge n g * L.fee m g := by
  rw [charge_sum,total]
  by_cases h : m.val < 2 <;> simp [fee,h]

theorem physical_late (L : LateSchedule) (lo : 11 ≤ j) (hi : j ≤ 25)
    (small : m.val ≤ 5) (h : L.fitsRest k n j m) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n j m ≤
      Load.unitCap k * L.total n m := by
  rw [total_eq]
  exact late_templates (by omega) hi (by omega) (L.fee m)
    (fun g _ => L.fee_nn m g) (fun _ hg => L.rest_bound h hg)

#print axioms physical_late
end LateSchedule
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
