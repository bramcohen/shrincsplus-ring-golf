import Uniform2754ChainRadiusProofJointUpper
import Uniform2754ChainRadiusProofJointOwnerGridBill22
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
open Paired.Duty
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

theorem envelopeSizes {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (ed : LatePair.decode (n-w.k-E-L) w.x
      (tierSize freq 2) (tierSize freq 3) (flags freq) = freq) :
    let f := upperProfile n d w E L (flags freq)
    mass f (fun _ => 1) = mass freq (fun _ => 1) ∧
      mass f (fun c => c.2.2.2) = mass freq (fun c => c.2.2.2) := by
  let f := upperProfile n d w E L (flags freq)
  have hot : tierSize f 1 = tierSize freq 1 :=
    Eq.trans (by simp [tierSize,mass,ten,tier,f,upperProfile,upperCold,LatePair.decode]) (congrArg (fun t => tierSize t 1) ed)
  have same (g : Code → ℕ) : mass g (fun c => c.2.2.2)=tierSize g 1 := by
    simp [mass,tierSize,ten,tier]
  change mass f _ = _ ∧ mass f _ = _
  refine ⟨?_, by rw [same,same,hot]⟩
  obtain ⟨a,b,c,e⟩ := sizes freq
  have total := P.count
  have age := P.hot
  have bound : w.x + tierSize freq 2 + tierSize freq 3 ≤ n-w.k-E-L := by omega
  have small : (flags freq 2).toNat + (flags freq 3).toNat ≤ tierSize freq 2 := by
    have p := congrFun ed (4,0,4,0)
    have q := congrFun ed (8,0,8,0)
    simp only [LatePair.decode] at p q
    omega
  have big : (flags freq 4).toNat + (flags freq 5).toNat ≤ tierSize freq 3 := by
    have p := congrFun ed (1,0,4,0)
    have q := congrFun ed (1,0,8,0)
    simp only [LatePair.decode] at p q
    omega
  have my := P.warm
  have mz := P.cold
  have fsz := sizes f
  rw [fsz.1,hot,fsz.2.2.1,fsz.2.2.2]
  simp only [f,upperProfile,upperCold,LatePair.decode]
  omega

theorem liftOwner (F : OwnerFee) (b A : ℕ) (f g : Code → ℕ)
    (hf : mass f (fun _ => 1) ≤ 28) (hg : mass g (fun _ => 1) ≤ 28)
    (mono : grows (polyCold f) (polyCold g)) (eh : hotGroups f = hotGroups g)
    (eq : quietGroups f = quietGroups g) :
    ownerPrice b A f F ≤ ownerPrice b A g F := by
  simp only [ownerPrice,eh,eq]
  refine sum_le_sum fun p _ => sum_le_sum fun t _ => sum_le_sum fun D _ =>
    sum_le_sum fun k _ => Nat.mul_le_mul_right _ ?_
  have cold (x : Code → ℕ) (h : mass x (fun _ => 1) ≤ 28) :
      laneWord (coldGroups x) 0 (p-t) (D-k) = (polyCold x).coeff (29*(D-k)+(p-t)) :=
    Nat.cast_injective (R:=ℚ) (laneCold x h _ _)
  rw [cold _ hf,cold _ hg]
  exact growsCoeff mono _

theorem envelopeValue {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible 22 0 w E L freq) (ed : LatePair.decode (22-w.k-E-L) w.x
      (tierSize freq 2) (tierSize freq 3) (flags freq) = freq)
    (W : FullGrid) (m : Mask) (s : ℕ) :
    ownedCell W freq m s ≤ ownedCell W (upperProfile 22 0 w E L (flags freq)) m s := by
  obtain ⟨eb,ea⟩ := envelopeSizes P ed
  simp only [ownedCell,eb,ea]
  split
  · have hn : mass freq (fun _ => 1) ≤ 28 := by have := P.count;omega
    apply liftOwner _ _ _ _ _ hn (eb.le.trans hn) (liftPossible P ed)
    · exact (congrArg hotGroups ed).symm.trans rfl
    exact (congrArg quietGroups ed).symm.trans rfl
  exact le_rfl

#print axioms envelopeValue
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
