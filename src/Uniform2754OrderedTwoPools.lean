import Uniform2754OrderedRunWeights
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.WordPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} (j : Fin 11) (Y : Fin n → Run)


open Colors CarrierFinite

open Rolling CarrierAccept
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

def twoPools (F : Run → ℚ) (k a b : ℕ) :=
  evolve F true k (fun i => evolve F false a (fun l => if i+l=b then 1 else 0) 0) 0

theorem wordSum (F : Run → ℚ) (σ : CarrierAccept.Shape) :
    ∑ W∈wordSet σ,wordProduct W F = twoPools F σ.1 σ.2.1 σ.2.2.1 := by
  rw [wordSet,sum_filter,sum_product,twoPools,←wordsSum]
  apply sum_congr rfl
  intro L _
  rw [term,←wordsSum,mul_sum]
  apply sum_congr rfl
  intro R _
  simp only [wordProduct,term]
  split <;> simp

theorem pointwise (W : RankWord) (F G : Run → ℚ) :
    wordProduct W F * wordProduct W G =
      wordProduct W (fun r => F r * G r) := by
  rw [flatten,flatten,flatten,prod_mul_distrib]

def pricedRun (z : WordAt j) (D : Finset (Fin 4)) (r : Run) :=
  oneWord j z D r * runPart r

def maskSum (σ : CarrierAccept.Shape) (E : Finset (Fin 4)) (z : WordAt j) :=
  ∑ D∈Eᶜ.powerset,(-1:ℚ)^D.card *
    twoPools (pricedRun j z (D∪E)) σ.1 σ.2.1 σ.2.2.1

theorem maskEq (σ : CarrierAccept.Shape) (E : Finset (Fin 4)) (z : WordAt j) :
    (∑ W∈wordSet σ,wordRow j W E z * wordProduct W runPart) = maskSum j σ E z := by
  simp only [wordRow,sum_mul,mul_assoc,pointwise]
  rw [sum_comm,maskSum]
  apply sum_congr rfl
  intro D _
  rw [←mul_sum,wordSum]
  rfl

#print axioms maskEq
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
