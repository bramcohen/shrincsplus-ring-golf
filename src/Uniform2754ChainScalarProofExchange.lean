import Uniform2754ChainScalarProofPhysicalEnd
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
set_option maxHeartbeats 300000
set_option maxRecDepth 3600
noncomputable section
open Short2755.Primary.RootGame.Alias29
open Contacts Paths Reentry Reentry.Paired
open scoped Classical

theorem sameSigned (b : Fin 11) (hb : b=9 ∨ b=10) (k j : ℕ) (f : ℕ → ℕ → ℚ) :
    signedEval b k j f = signedEval 9 k j f := by
  have eq (d X : ℕ) : compressed4 k j b d X = compressed4 k j 9 d X :=
    Int.ofNat_inj.mp ((same4 k j d X b hb).symm.trans (same4 k j d X 9 (.inl rfl)))
  have aux (t : Fin 11) : signedEval t k j f = sum4 k j t (fun d i => delta8 (f i) d) :=
    (sumEq4 k j t (fun d i => delta8 (f i) d)).symm
  rw [aux,aux]
  simp only [sum4,total4,read4,eq,denEq4 k j b hb,denEq4 k j 9 (.inl rfl)]

def samples (k j u v : ℕ) (m : Masks.Mask) :=
  ∑ x : Rank8 9, sample4 9 (testRank 9 x m) k j u v

def massAt (k j i : ℕ) (m : Masks.Mask) :=
  ∑ u ∈ range (k+1), ∑ v ∈ range (j+1), if u+v=i then samples k j u v m else 0

theorem massAtSum (k j : ℕ) (m : Masks.Mask) (g : ℕ → ℚ) :
    (∑ i ∈ range (k+j+1), (massAt k j i m:ℚ) * g i) =
      ∑ u ∈ range (k+1), ∑ v ∈ range (j+1), (samples k j u v m:ℚ) * g (u+v) := by
  simp only [massAt,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have := mem_range.mp hu
  have := mem_range.mp hv
  rw [sum_eq_single_of_mem (u+v) (mem_range.mpr (by omega)), if_pos rfl]
  intro i _ hi
  simp [Ne.symm hi]

theorem signedMass (k j : ℕ) (f : ℕ → ℕ → ℚ) :
    signedEval 9 k j f =
      (∑ i ∈ range (k+j+1), ∑ m : Masks.Mask, (massAt k j i m:ℚ) *
        delta8 (f i) (degree4 m)) / priceDen4 (k+j) := by
  unfold signedEval
  rw [sum_comm (s:=range (k+j+1)),sum_div]
  apply sum_congr rfl
  intro m _
  rw [massAtSum k j m (fun i => delta8 (f i) (degree4 m)),sum_div]
  apply sum_congr rfl
  intro u hu
  rw [sum_div]
  apply sum_congr rfl
  intro v hv
  rw [sampleEq4 _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hu))
    (Nat.le_of_lt_succ (mem_range.mp hv)),denEq4 _ _ 9 (.inl rfl),div_mul_eq_mul_div,samples,Nat.cast_sum]
  rfl
#print axioms signedMass
end
end Uniform2754.ChainScalarProof
