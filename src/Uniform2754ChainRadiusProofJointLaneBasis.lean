import Uniform2754ChainRadiusProofJointLanePolynomial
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

def basisPoly (R D δ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ a ∈ range (R+1), Polynomial.C (R.descFactorial a) *
    (reversePoly (D+a) (g a) * mixPolynomial (R+D+δ) δ (R-a) f)

def basisPack (R D δ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (B : ℕ) :=
  (∑ a ∈ range (R+1), R.descFactorial a *
    reverseTable (D+a) (g a) B * (2048*B+8)^(R-a)) *
  (∑ j ∈ range (R+D+δ+1), f j * B^j) * (2048*B+1)^δ

theorem basisEval (R D δ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (B : ℕ) :
    (basisPoly R D δ g f).eval B = basisPack R D δ g f B := by
  simp only [basisPoly,basisPack,mixPolynomial,reversePoly,reverseTable,seriesTo,stepPoly,
    eval_finsetSum,eval_mul,eval_add,eval_C,eval_pow,eval_X]
  conv_rhs => rw [mul_assoc,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  ring

theorem basisCoeff (R D δ : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) :
    (basisPoly R D δ g f).coeff (R+D+δ) =
      ∑ a ∈ range (R+1),R.descFactorial a *
        ∑ j ∈ range (D+a+1), g a j * liftRow 8 (liftRow 1 f δ) (R-a) j := by
  rw [basisPoly,finsetSum_coeff]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [coeff_C_mul,show R+D+δ=D+a+δ+(R-a) by omega,pairCoeff]

def laneTickets (n b s p D : ℕ) (d : Fin 4) (l v : Mask) (a j : ℕ) :=
  integerGroup n d b (laneLimit n (s+p)) l v D j a

theorem rowPoly {n b s p D : ℕ} (hs : s+b ≤ n) (hp : p+D ≤ b)
    (d : Fin 4) (l v : Mask) (unit : ℕ) :
    rowCore n b s p D d l v unit =
      2048^(3*n)*D.factorial * (basisPoly (n-s-b) D (b-p-D)
        (laneTickets n b s p D d l v) (repeatedMix (s+p) p v unit)).coeff (n-(s+p)) := by
  rw [show n-(s+p)=n-s-b+D+(b-p-D) by omega,basisCoeff,mul_sum,rowCore]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have e : s+p+(b-p-D)+(n-s-b-a)+(D+a)=n := by omega
  rw [sharedMix e,laneTickets]
  ring

theorem packedCore {n b s p D : ℕ} (hs : s+b ≤ n) (hp : p+D ≤ b)
    (d : Fin 4) (l : Mask) (unit B : ℕ)
    (safe : ∀ v : Mask,basisPack (n-s-b) D (b-p-D)
      (laneTickets n b s p D d l v) (repeatedMix (s+p) p v unit) 1 < B) :
    directTable unit n d l s b 0 p 0 true D 0 =
      2048^(3*n)*D.factorial * ∑ v : Mask,limb B (basisPack (n-s-b) D (b-p-D)
        (laneTickets n b s p D d l v) (repeatedMix (s+p) p v unit) B) (n-(s+p)) := by
  rw [collapseCore hs hp,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have h := safe v
  rw [←basisEval] at h
  rw [rowPoly hs hp,←basisEval,polynomial_limb _ _ h]
#print axioms packedCore
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
