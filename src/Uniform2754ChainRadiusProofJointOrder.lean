import Uniform2754ChainRadiusProofJointReverse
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
open Polynomial

def grows (a b : ℕ[X]) : Prop := ∃ p, b = a + p

theorem growsRefl (a : ℕ[X]) : grows a a := ⟨0, by simp⟩

theorem growsMul {a b c d : ℕ[X]} (ab : grows a b) (cd : grows c d) :
    grows (a*c) (b*d) := by
  obtain ⟨p,rfl⟩ := ab
  obtain ⟨q,rfl⟩ := cd
  exact ⟨a*q + p*c + p*q,by ring⟩

theorem growsPow {a b : ℕ[X]} (ab : grows a b) (n : ℕ) :
    grows (a^n) (b^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact growsRefl _
  | succ n ih => rw [pow_succ,pow_succ];exact growsMul ih ab

theorem growsCoeff {a b : ℕ[X]} (h : grows a b) (i : ℕ) : a.coeff i ≤ b.coeff i := by
  obtain ⟨p,rfl⟩ := h
  rw [coeff_add]
  exact Nat.le_add_right ..

theorem arrange {a b c : ℕ[X]} (ab : grows a b) (ac : grows a c) (bc : grows b c)
    {o z y O Z Y : ℕ} (sum : o+z+y=O+Z+Y) (few : O ≤ o) (many : y ≤ Y) :
    grows (a^o*b^z*c^y) (a^O*b^Z*c^Y) := by
  by_cases hz : z ≤ Z
  · have h : o=O+(Z-z)+(Y-y) := by omega
    have x := growsMul (growsRefl (a^O*b^z*c^y))
      (growsMul (growsPow ab (Z-z)) (growsPow ac (Y-y)))
    have l : a^o*b^z*c^y = a^O*b^z*c^y * (a^(Z-z)*a^(Y-y)) := by rw [h,pow_add,pow_add];ring
    have r : a^O*b^Z*c^Y = a^O*b^z*c^y * (b^(Z-z)*c^(Y-y)) := by
      rw [show a^O*b^z*c^y * (b^(Z-z)*c^(Y-y))=a^O*(b^z*b^(Z-z))*(c^y*c^(Y-y)) by ring,
        ←pow_add,←pow_add,Nat.add_sub_of_le hz,Nat.add_sub_of_le many]
    rw [l,r];exact x
  have h : Y=y+(o-O)+(z-Z) := by omega
  have x := growsMul (growsRefl (a^O*b^Z*c^y))
    (growsMul (growsPow ac (o-O)) (growsPow bc (z-Z)))
  have l : a^o*b^z*c^y = a^O*b^Z*c^y * (a^(o-O)*b^(z-Z)) := by
    rw [show a^O*b^Z*c^y * (a^(o-O)*b^(z-Z))=(a^O*a^(o-O))*(b^Z*b^(z-Z))*c^y by ring,
      ←pow_add,←pow_add,Nat.add_sub_of_le few,Nat.add_sub_of_le (by omega : Z ≤ z)]
  have r : a^O*b^Z*c^Y = a^O*b^Z*c^y * (c^(o-O)*c^(z-Z)) := by rw [h,pow_add,pow_add];ring
  rw [l,r];exact x

def factorAt (p u : ℕ) : ℕ[X] :=
  Polynomial.C p * Polynomial.X + (Polynomial.C u * Polynomial.X^29 + 1)

theorem ordinary {o z y O Z Y : ℕ} (sum : o+z+y=O+Z+Y) (few : O ≤ o) (many : y ≤ Y) :
    grows (factorAt 1 1^o*factorAt 1 2^z*factorAt 2 2^y)
      (factorAt 1 1^O*factorAt 1 2^Z*factorAt 2 2^Y) := by
  apply arrange _ _ _ sum few many
  · exact ⟨Polynomial.X^29,by simp [factorAt];ring⟩
  · exact ⟨Polynomial.X+Polynomial.X^29,by simp [factorAt];ring⟩
  exact ⟨Polynomial.X,by simp [factorAt];ring⟩

def extras (f : Code → ℕ) :=
  factorAt 1 4^(f (1,0,4,0)) * factorAt 1 8^(f (1,0,8,0)) *
  factorAt 4 4^(f (4,0,4,0)) * factorAt 8 8^(f (8,0,8,0))

theorem polyOrdinary (f : Code → ℕ) :
    polyCold f =
      (factorAt 1 1^(f (1,0,1,0))*factorAt 1 2^(f (1,0,2,0))*factorAt 2 2^(f (2,0,2,0))) *
      extras f := by
  simp only [polyCold,jointSeries,coldGroups,coldCodes,List.map_cons,List.map_nil,
    groupOf,setLane,extras,factorAt,pow_one,Nat.add_zero]
  ring

#print axioms polyOrdinary
#print axioms ordinary
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
