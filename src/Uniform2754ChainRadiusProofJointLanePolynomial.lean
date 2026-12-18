import Uniform2754ChainRadiusProofJointLaneLift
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

def stepPoly (c : ℕ) : ℕ[X] := Polynomial.C 2048 * Polynomial.X + Polynomial.C c

theorem stepCoeff (p : ℕ[X]) (i c : ℕ) :
    (p * stepPoly c).coeff (i+1) = 2048 * p.coeff i + c * p.coeff (i+1) := by
  rw [show p * stepPoly c = Polynomial.C 2048 * (p*Polynomial.X) + Polynomial.C c*p by unfold stepPoly;ring]
  rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_mul_X]

theorem raisedCoeff (p : ℕ[X]) (f : ℕ → ℕ) (c m t j : ℕ)
    (ok : ∀ i ≤ j+t, p.coeff (i+m) = f i) :
    (p * stepPoly c ^ t).coeff (j+m+t) = liftRow c f t j := by
  induction t generalizing j with
  | zero => rw [pow_zero,mul_one,Nat.add_zero,liftRow];exact ok j (by omega)
  | succ t ih =>
    rw [pow_succ,←mul_assoc,Nat.add_succ,stepCoeff,liftRow,ih j (fun i h => ok i (by omega))]
    rw [show j+m+t+1=j+1+m+t by omega,ih (j+1) (fun i h => ok i (by omega))]

def seriesTo (N : ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ i ∈ range (N+1),Polynomial.C (f i) * Polynomial.X^i

theorem seriesToCoeff (N : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i ≤ N) :
    (seriesTo N f).coeff i = f i := by
  simp [seriesTo,finsetSum_coeff,coeff_C_mul,coeff_X_pow,hi,eq_comm]

def mixPolynomial (N δ t : ℕ) (f : ℕ → ℕ) :=
  seriesTo N f * stepPoly 1 ^ δ * stepPoly 8 ^ t

theorem mixPolyCoeff (N δ t : ℕ) (f : ℕ → ℕ) (j : ℕ) (hj : j+δ+t ≤ N) :
    (mixPolynomial N δ t f).coeff (j+δ+t) = liftRow 8 (liftRow 1 f δ) t j := by
  apply raisedCoeff
  intro i hi
  exact raisedCoeff _ _ _ 0 δ i (fun k hk => seriesToCoeff N f k (by omega))

def reversePoly (N : ℕ) (g : ℕ → ℕ) : ℕ[X] :=
  ∑ j ∈ range (N+1),Polynomial.C (g j) * Polynomial.X^(N-j)

theorem pairCoeff (h δ t : ℕ) (g f : ℕ → ℕ) :
    (reversePoly h g * mixPolynomial (h+δ+t) δ t f).coeff (h+δ+t) =
      ∑ j ∈ range (h+1),g j * liftRow 8 (liftRow 1 f δ) t j := by
  let P := mixPolynomial (h+δ+t) δ t f
  rw [reversePoly,sum_mul,finsetSum_coeff]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show Polynomial.C (g j) * Polynomial.X^(h-j) * P = Polynomial.C (g j)*(P*Polynomial.X^(h-j)) by ring,
    coeff_C_mul,coeff_mul_X_pow',if_pos (by omega),show h+δ+t-(h-j)=j+δ+t by omega,
    mixPolyCoeff _ _ _ _ _ (by omega)]
#print axioms pairCoeff
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
