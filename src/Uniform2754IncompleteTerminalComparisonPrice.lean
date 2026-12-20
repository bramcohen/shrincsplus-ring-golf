import Uniform2754IncompleteTerminalPrefixProduct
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
open _root_.Uniform2754.IncompleteLaw (Spec)

def comparisonPrice (S : Spec) (j : ℕ) (A : Finset (Fin n)) (x : Fin n → Choice) :=
  (S.fee j : ℚ) * ∏ i ∈ A, (S.comp j (x i).2 : ℚ)

theorem comparisonEq (S : Spec) (j : ℕ) (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ)
    (K V U : Finset (Fin n)) (dis : Disjoint K V) (x : Fin n → Choice) :
    (wordFee S p b K V U j x : ℚ) =
      comparisonPrice S j (K ∪ V) x * wordBits p U b K V x := by
  have price : ((∏ i ∈ V, if i ∈ U then (p (lagAt b (x i).1)).2
      else (p (lagAt b (x i).1)).1 : ℚ≥0) : ℚ) = ∏ i ∈ V, arrivalPrice p U b x i := by
    rw [NNRat.cast_prod]
    apply prod_congr rfl
    intro i _
    unfold arrivalPrice
    split <;> rfl
  rw [wordFee,NNRat.cast_mul,price,NNRat.cast_mul,NNRat.cast_prod]
  simp only [NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_inv,NNRat.cast_ofNat,
    comparisonPrice,wordBits,bitCost,entryCost,prod_mul_distrib,prod_union dis]
  ring

theorem wordBitsNN (p : ℕ → ℚ≥0 × ℚ≥0) (U : Finset (Fin n)) (b : ℕ)
    (K V : Finset (Fin n)) (x : Fin n → Choice) :
    0 ≤ wordBits p U b K V x := by
  unfold wordBits
  apply mul_nonneg
  · exact prod_nonneg (fun _ _ => by unfold bitCost; positivity)
  apply prod_nonneg
  intro i _
  unfold entryCost arrivalPrice bitCost
  split <;> positivity

#print axioms comparisonEq
#print axioms wordBitsNN
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
