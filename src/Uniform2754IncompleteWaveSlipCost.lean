import Uniform2754IncompleteWaveSlipJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
namespace Scheme

theorem slipCost (S : Scheme) : priced n S := by
  induction S with
  | grant =>
    intro A E F l
    rw [slips,sum_singleton,cost,Slip.cell]
    split
    next h =>
      rw [←h.1,←h.2]
      simp [Slip.price,Slip.part,labeled,_root_.Uniform2754.IncompleteSlots.sone]
    exact zero_le
  | fail =>
    intro A E F l
    simp [slips,cost]
  | test t =>
    intro A E F l
    rw [slips,cost,sum_image (Slip.pickInj t).injOn]
    exact Slip.pickSum t A E F l
  | scale c u ih =>
    intro A E F l
    rw [slips,cost,sum_image (Slip.scaleInj c).injOn]
    refine le_trans ?_ (mul_le_mul' le_rfl (ih A E F l))
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun z _ => by
      simp only [Slip.cell,Slip.part,Slip.price]
      split
      next h => exact if_pos h
      next h => exact (if_neg h).trans (mul_zero _).symm)
  | add u v ih jh =>
    intro A E F l
    rw [slips,cost,sum_union (Slip.apart ..),sum_image (Slip.sideInj false).injOn,
      sum_image (Slip.sideInj true).injOn]
    exact add_le_add (ih A E F l) (jh A E F l)
  | join u v ih jh => exact pricedJoin ih jh
end Scheme

open _root_.Uniform2754.IncompleteSlots (groupOf)
open _root_.Uniform2754.IncompleteBlockFold (Mon)

theorem slipsLe (c : Capacity) (b q cap lo hi : ℕ) (pen : ℚ≥0) (good : Bool) (m a : ℕ)
    (v : Mon) (mem : v ∈ (groupOf c b q cap lo hi pen).mons good m a)
    (A E F : Finset (Fin n)) (he : E.card = v.e) (hf : F.card = v.j-v.e) :
    ∑ z ∈ (repairs c b q pen good m a).slips A, z.cell E F v.l ≤ repairMass v :=
  (Scheme.slipCost _ A E F v.l).trans
    (repairsLe c b q cap lo hi pen good m a v mem E F he hf testFee testFeeLe)

#print axioms slipsLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
