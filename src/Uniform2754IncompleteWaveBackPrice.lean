import Uniform2754IncompleteWaveWidthPrice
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
theorem backPrice (inner : Bool) (B i p d : ℕ) :
    widthPrice d ≤ (unitReturn (bandWeight inner i (slotShape inner i (B+i) p).1
      (slotShape inner i (B+i) p).2.2 d) : ℚ) := by
  have bound : -1 ≤ (slotShape inner i (B+i) p).2.2 := by
    simp only [slotShape,_root_.Uniform2754.IncompleteSlots.shape]
    split <;> simp
    split <;> omega
  have le : d ≤ ((d:ℤ)+1+(slotShape inner i (B+i) p).2.2).toNat := by omega
  simp only [widthPrice,unitReturn,bandWeight]
  push_cast
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) le

#print axioms backPrice
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
