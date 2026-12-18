import Uniform2754ChainRadiusProofJointHotCore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Polynomial _root_.Uniform2754.Small.Packed
def hotBasisPoly (R D δ γ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ a ∈ range (R+1), Polynomial.C (R.descFactorial a) *
    (reversePoly (D+a) (g a) * mixPolynomial (R+D+δ+γ) δ (γ+(R-a)) f)

def hotBasisPack (R D δ γ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (B : ℕ) :=
  (∑ a ∈ range (R+1), R.descFactorial a *
    reverseTable (D+a) (g a) B * (2048*B+8)^(γ+(R-a))) *
  (∑ j ∈ range (R+D+δ+γ+1), f j * B^j) * (2048*B+1)^δ

theorem hotBasisEval (R D δ γ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (B : ℕ) :
    (hotBasisPoly R D δ γ g f).eval B = hotBasisPack R D δ γ g f B := by
  simp only [hotBasisPoly,hotBasisPack,mixPolynomial,reversePoly,reverseTable,seriesTo,stepPoly,
    eval_finsetSum,eval_mul,eval_add,eval_C,eval_pow,eval_X]
  conv_rhs => rw [mul_assoc,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  ring

theorem hotBasisCoeff (R D δ γ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    (hotBasisPoly R D δ γ g f).coeff (R+D+δ+γ) =
      ∑ a ∈ range (R+1),R.descFactorial a *
        ∑ j ∈ range (D+a+1), g a j * liftRow 8 (liftRow 1 f δ) (γ+(R-a)) j := by
  rw [hotBasisPoly,finsetSum_coeff]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [coeff_C_mul,show R+D+δ+γ=D+a+δ+(γ+(R-a)) by omega,pairCoeff]


theorem hotBasisMono {f g : ℕ → ℕ} (h : ∀ j, f j ≤ g j) (R D δ γ : ℕ) (A : ℕ → ℕ → ℕ) :
    (hotBasisPoly R D δ γ A f).coeff (R+D+δ+γ) ≤ (hotBasisPoly R D δ γ A g).coeff (R+D+δ+γ) := by
  rw [hotBasisCoeff,hotBasisCoeff]
  exact sum_le_sum fun a _ => Nat.mul_le_mul_left _ (sum_le_sum fun j _ =>
    Nat.mul_le_mul_left _ (liftMono (liftMono h 1 δ) 8 (γ+(R-a)) j))

#print axioms hotBasisMono
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
