import Uniform2754ChainWarmProofTraceUse
import Uniform2754ChainWarmProofTraceCube16B8
import Uniform2754ChainRadiusProofJointLaneBasis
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
open Bands.Cohorts.ChainRim
open _root_.Uniform2754.Small.Packed
set_option maxHeartbeats 4800000
set_option maxRecDepth 36000
set_option exponentiation.threshold 900000

theorem liftMono {f g : ℕ → ℕ} (h : ∀ j, f j ≤ g j) (c t j : ℕ) :
    liftRow c f t j ≤ liftRow c g t j := by
  induction t generalizing j with
  | zero => exact h j
  | succ t ih =>
    rw [liftRow,liftRow]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))

theorem basisMono {f g : ℕ → ℕ} (h : ∀ j, f j ≤ g j) (R D δ : ℕ) (A : ℕ → ℕ → ℕ) :
    (basisPoly R D δ A f).coeff (R+D+δ) ≤ (basisPoly R D δ A g).coeff (R+D+δ) := by
  rw [basisCoeff,basisCoeff]
  exact sum_le_sum fun a _ => Nat.mul_le_mul_left _ (sum_le_sum fun j _ =>
    Nat.mul_le_mul_left _ (liftMono (liftMono h 1 δ) 8 (R-a) j))

def packedRank (s p : ℕ) (m : Fin 16) (j : ℕ) :=
  ∑ u ∈ range (s+p+1), WarmCore.amount (WarmCore.Cube16B8.data (s+p) p 0) (m.val*(s+p+1)+u) *
    2048^u * sleepy (bare u) (s+p-u) (s+p-u) j

theorem rankUpper (s p : ℕ) (m : Fin 16) (hsp : s+p ≤ 28) (j : ℕ) :
    repeatedMix (s+p) p (Bands.Cohorts.ChainRim.masked m) (2^500) j ≤ packedRank s p m j := by
  unfold repeatedMix packedRank
  rw [maskBack]
  refine sum_le_sum fun u hu => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  have h := Narrow.Carry.lastLayer WarmCore.Cube16B8.valid hsp (Nat.zero_le p)
    (Nat.le_of_lt_succ (mem_range.mp hu)) m
  rwa [Nat.sub_zero] at h

theorem rowUpper {n b s p D : ℕ} (hs : s+b ≤ n) (hp : p+D ≤ b) (hn : n ≤ 28)
    (d : Fin 4) (l : Mask) (m : Fin 16) (B : ℕ)
    (fit : basisPack (n-s-b) D (b-p-D) (laneTickets n b s p D d l (Bands.Cohorts.ChainRim.masked m))
        (packedRank s p m) 1 < B) :
    rowCore n b s p D d l (Bands.Cohorts.ChainRim.masked m) (2^500) ≤
      2048^(3*n)*D.factorial * limb B (basisPack (n-s-b) D (b-p-D)
        (laneTickets n b s p D d l (Bands.Cohorts.ChainRim.masked m)) (packedRank s p m) B)
          (n-(s+p)) := by
  rw [←basisEval] at fit
  rw [rowPoly hs hp,←basisEval,polynomial_limb _ _ fit,
    show n-(s+p)=n-s-b+D+(b-p-D) by omega]
  exact Nat.mul_le_mul_left _ (basisMono (rankUpper s p m (by omega)) _ _ _ _)
#print axioms rowUpper
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
