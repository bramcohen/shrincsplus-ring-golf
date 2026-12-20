import Uniform2754IncompleteWaveSlipCell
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
def Test.fixedFee (t : Test) (X R : Finset (Fin n)) : ℚ≥0 :=
  match t with
  | .band _ _ _ w m =>
    if X.card = m then (w.n : ℚ≥0)^(X.card-R.card) * unitReturn w ^ R.card else 0
  | .central _ inner date => centralFee inner date X ∅ R.card

theorem centralSum (inner : Bool) (date : ℕ) (X : Finset (Fin n)) (l : ℕ) :
    ∑ R ∈ X.powersetCard l, centralFee inner date X ∅ R.card ≤ centralFee inner date X ∅ l := by
  have same (R) (m : R ∈ X.powersetCard l) :
      centralFee inner date X ∅ R.card = centralFee inner date X ∅ l := by
    rw [(mem_powersetCard.mp m).2]
  rw [sum_congr rfl same,sum_const,card_powersetCard,nsmul_eq_mul]
  by_cases h : X.card = 1
  · rw [h]
    by_cases e : 1 < l
    · simp [Nat.choose_eq_zero_of_lt e]
    interval_cases l <;> simp
  simp [centralFee,h]

theorem Test.fixedSum (t : Test) (X : Finset (Fin n)) (l : ℕ) :
    ∑ R ∈ X.powersetCard l, t.fixedFee X R ≤ (Slip.pick t X).price l := by
  cases t with
  | central i inner date =>
    simpa [fixedFee,Slip.price,Slip.part,isEarly,testFee] using centralSum inner date X l
  | band i inner j w m =>
    by_cases h : X.card = m
    · subst m
      cases e : w.e <;> simp [fixedFee,Slip.price,Slip.part,isEarly,testFee,bandFee,e]
    simp [fixedFee,h]

#print axioms Test.fixedSum
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
