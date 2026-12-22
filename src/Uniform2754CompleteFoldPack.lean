import Uniform2754CompleteNatRuns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

def rateAt (a : Rates) (c : Bool) (R : ℕ) := a c false + a c true * R

theorem foldPack (a : Rates) (c : Bool) (E : ℕ → ℕ → ℕ) (R L B n k : ℕ)
    (h : ∀ t ≤ k + n, (∑ i ∈ range L, E i t * R^i) = B * R^t) :
    (∑ i ∈ range L, foldNat a c (E i) n k * R^i) = rateAt a c R ^ n * (B * R^k) := by
  induction n generalizing k with
  | zero => simpa [foldNat] using h k (by omega)
  | succ n ih =>
    simp only [foldNat,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    rw [ih k (fun t ht => h t (by omega)),ih (k+1) (fun t ht => h t (by omega)),
      pow_succ,pow_succ,rateAt]
    ring

def pairAt (a : Rates) (u v R : ℕ) :=
  rateAt a true R ^ u * rateAt a false R ^ v

theorem pairPack (a : Rates) (u v R : ℕ) :
    (∑ i ∈ range (u+v+1), pairNat a u v (atCount i) * R^i) = pairAt a u v R := by
  have h (k : ℕ) (hk : k ≤ 0+u) :
      (∑ i ∈ range (u+v+1), foldNat a false (atCount i) v k * R^i) =
        rateAt a false R ^ v * R^k := by
    rw [foldPack a false atCount R _ 1 v k,one_mul]
    intro t ht
    have mem : t ∈ range (u+v+1) := mem_range.mpr (by omega)
    simp [atCount,ite_mul,mem]
  simpa only [pairNat,pairAt,pow_zero,mul_one] using
    foldPack a true (fun i => foldNat a false (atCount i) v)
      R (u+v+1) (rateAt a false R ^ v) u 0 h

#print axioms pairPack

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
