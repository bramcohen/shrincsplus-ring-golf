import Uniform2754IncompleteWaveSlice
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
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (Vec foldVal)
open _root_.Uniform2754.IncompleteRows (blocks)
open _root_.Uniform2754.IncompleteSeedForm (virt)

def shortFold (B : ℕ) : Vec Cut ℚ≥0 :=
  let z := stepBlock (blocks 32) (seed virt)
  if B = 28 then stepBlock (blocks 28) z else z

theorem shortLe (B : ℕ) (s : Cut) : shortFold B s ≤ exactFold B s := by
  unfold shortFold exactFold chain
  by_cases h : B = 28
  · simp only [if_pos h,foldVal]
    exact (stepBlockLe _ _ _).trans
      (kernel_mono (blocks 28) _ _ (stepBlockLe (blocks 32) (seed virt)) s)
  simp only [if_neg h,foldVal]
  exact stepBlockLe _ _ _

def shortBill (B I J : ℕ) :=
  (I.factorial : ℚ≥0) * J.factorial * slice (shortFold B) I J

theorem shortBillLe (B I J : ℕ) (small : I+J ≤ 28) :
    shortBill B I J ≤ bill B I J := by
  unfold shortBill bill
  refine mul_le_mul' le_rfl (le_trans ?_ (sliceLe B I J small))
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul' le_rfl (shortLe B _)

#print axioms shortBillLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
