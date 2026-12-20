import Uniform2754IncompleteWaveBandFee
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
open _root_.Uniform2754.IncompleteSlots (early)

def centralFee (inner : Bool) (date : ℕ) (E F : Finset (Fin n)) (l : ℕ) : ℚ≥0 :=
  if E.card = 1 ∧ F.card = 0 then
    if l = 0 then (if inner then 1/2 + 1 else 1)
    else if l = 1 then (if inner then 1/512 + 2/512 else 2⁻¹ ^ (9 - (date - 35)))
    else 0
  else 0

theorem centralFeeLe (inner : Bool) (date : ℕ) (E F : Finset (Fin n)) (l : ℕ) :
    centralFee inner date E F l ≤ labeled (early inner date) E.card F.card l := by
  unfold centralFee
  split
  next h =>
    obtain ⟨he,hf⟩ := h
    simp [labeled,he,hf,early]
    split_ifs <;> norm_num
  exact zero_le

def testFee : TestFee n
  | .band _ _ _ w m => bandFee w m
  | .central _ inner date => centralFee inner date

theorem testFeeLe (t : Test) (E F : Finset (Fin n)) (l : ℕ) :
    testFee t E F l ≤ labeled t.price E.card F.card l := by
  cases t with
  | band => exact bandFeeLe ..
  | central => exact centralFeeLe ..

#print axioms testFeeLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
