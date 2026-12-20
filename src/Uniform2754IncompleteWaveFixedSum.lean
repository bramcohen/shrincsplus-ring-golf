import Uniform2754IncompleteWaveFixedFee
import Uniform2754IncompleteWaveReuseSplit
import Uniform2754IncompleteWaveSlipCost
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
namespace Slip

def fixed : Slip n → Finset (Fin n) → ℚ≥0
  | .empty, _ => 1
  | .pick t X, R => t.fixedFee X R
  | .side _ u, R => u.fixed R
  | .scale c u, R => c * u.fixed R
  | .pair u v, R => u.fixed (R ∩ u.names) * v.fixed (R ∩ v.names)

theorem fixedSum (s : Slip n) (ok : s.separate) (l : ℕ) :
    ∑ R ∈ s.names.powersetCard l, s.fixed R ≤ s.price l := by
  induction s generalizing l with
  | empty =>
    by_cases h : l = 0
    · simp [h,names,fixed,price]
    rw [names,powersetCard_eq_empty.mpr (by simp; omega),sum_empty]
    exact zero_le
  | pick t X => exact Test.fixedSum t X l
  | side b u ih => exact ih ok l
  | scale c u ih =>
    simp only [names,fixed,price,←mul_sum]
    exact mul_le_mul' le_rfl (ih ok l)
  | pair u v ih jh =>
    obtain ⟨a,b,d⟩ := ok
    refine le_trans (reuseSplit u.names v.names d l u.fixed v.fixed) ?_
    rw [price]
    exact sum_le_sum fun r _ => mul_le_mul' (ih a r) (jh b (l-r))

end Slip

open _root_.Uniform2754.IncompleteSlots (groupOf)
open _root_.Uniform2754.IncompleteBlockFold (Mon)

theorem fixedSlipsLe (c : Capacity) (b q cap lo hi : ℕ) (pen : ℚ≥0) (good : Bool) (m a : ℕ)
    (v : Mon) (mem : v ∈ (groupOf c b q cap lo hi pen).mons good m a)
    (A E F : Finset (Fin n)) (he : E.card = v.e) (hf : F.card = v.j-v.e) :
    ∑ z ∈ (repairs c b q pen good m a).slips A,
      (if z.part true = E ∧ z.part false = F then
        ∑ R ∈ z.names.powersetCard v.l, z.fixed R else 0) ≤ repairMass v := by
  refine le_trans ?_ (slipsLe c b q cap lo hi pen good m a v mem A E F he hf)
  refine sum_le_sum fun z hz => ?_
  rw [Slip.cell]
  split
  · exact z.fixedSum (Scheme.available hz).2 _
  exact zero_le

#print axioms fixedSlipsLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
