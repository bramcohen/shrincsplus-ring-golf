import Uniform2754IncompleteTerminalStageLimits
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
namespace Terminal
open _root_.Uniform2754.IncompleteEndFold (WordBlock wordKernel)

def stepValue (B : WordBlock) (F : FoldState → ℚ≥0) (s : FoldState) :
    StepIndex → ℚ≥0
  | (m,⟨v,i,h,r,d⟩) =>
    if s.k ≤ B.cap ∧ v+h ≤ s.h ∧ r+d ≤ s.r ∧
        (B.guard = true → s.h-v-h+s.k+v ≤ B.cap) then
      B.table s.k v m i r *
        _root_.Uniform2754.IncompleteEndFold.repair B.rho B.price B.cap B.b m h d *
        F ⟨i,s.h-v-h,s.r-r-d⟩
    else 0

theorem stepSum (B : WordBlock) (F : FoldState → ℚ≥0) (s : FoldState) :
    ∑ z ∈ indices B.cap s, stepValue B F s z = wordKernel B F s := by
  simp only [indices,sum_product,sum_sigma,stepValue,wordKernel]

theorem stepEq (B : WordBlock) (F : FoldState → ℚ≥0) (s : FoldState)
    (m v i h r d : ℕ) (ok : allowedStep B.cap s v i h r d) :
    stepValue B F s (m,⟨v,i,h,r,d⟩) =
      B.table s.k v m i r *
        _root_.Uniform2754.IncompleteEndFold.repair B.rho B.price B.cap B.b m h d *
        F ⟨i,s.h-v-h,s.r-r-d⟩ := by
  rw [stepValue,if_pos ⟨ok.1,ok.2.1,ok.2.2.1,fun _ => ok.2.2.2.1⟩]

#print axioms stepSum
#print axioms stepEq
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
