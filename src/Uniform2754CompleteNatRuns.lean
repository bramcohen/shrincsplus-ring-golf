import Uniform2754CompleteSideNum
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

abbrev Rates := Bool → Bool → ℕ

def foldNat (a : Rates) (c : Bool) (E : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => E
  | i+1 => fun k =>
    a c false * foldNat a c E i k + a c true * foldNat a c E i (k+1)

def pairNat (a : Rates) (u v : ℕ) (E : ℕ → ℕ) :=
  foldNat a true (foldNat a false E v) u 0

def atCount (i k : ℕ) : ℕ := if k = i then 1 else 0

theorem foldNat_eq (j : Fin 11) (D : Finset (Fin 4)) (y : RankDraw j)
    (c : Bool) (E : ℕ → ℕ) (L : ℕ) (i k : ℕ) :
    iterateRuns (quietPart j D y) c (fun t => (E t : ℚ) / L) i k =
      (foldNat (sideNum j D y) c E i k : ℚ) / ((sideDen j : ℚ)^i * L) := by
  induction i generalizing k with
  | zero => simp [iterateRuns,foldNat]
  | succ i ih =>
    rw [iterateRuns,oneStep,ih,ih,sideNum_eq,sideNum_eq,foldNat]
    simp only [Nat.cast_add,Nat.cast_mul,div_mul_div_comm,←add_div,pow_succ']
    ring

theorem pairNat_eq (j : Fin 11) (D : Finset (Fin 4)) (y : RankDraw j)
    (σ : CarrierAccept.Shape) :
    weightLists (quietPart j D y) σ =
      (pairNat (sideNum j D y) σ.1 σ.2.1 (atCount σ.2.2.1) : ℚ) /
        (sideDen j : ℚ)^(σ.1 + σ.2.1) := by
  have inner (k : ℕ) := foldNat_eq j D y false (atCount σ.2.2.1) 1 σ.2.1 k
  simp only [Nat.cast_one,div_one,mul_one] at inner
  have e : (fun t => (atCount σ.2.2.1 t : ℚ)) =
      (fun t => if t = σ.2.2.1 then (1:ℚ) else 0) := by funext t; simp [atCount]
  rw [e] at inner
  simp only [weightLists,pairNat,funext inner,pow_add]
  simpa only [Nat.cast_pow] using foldNat_eq j D y true
    (foldNat (sideNum j D y) false (atCount σ.2.2.1) σ.2.1) (sideDen j ^ σ.2.1) σ.1 0

#print axioms pairNat_eq

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
