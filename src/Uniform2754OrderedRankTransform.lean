import Uniform2754OrderedRankAvoid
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

theorem expandRat (H : Fin 4 → Prop) (E : Finset (Fin 4)) :
    Contacts.Masks.ind (RankMask.accepts H Eᶜ E) =
    ∑ D∈Eᶜ.powerset,(-1:ℚ)^D.card * Contacts.Masks.ind (∀ d∈D∪E,¬H d) := by
  have h := congrArg (fun x : ℤ => (x:ℚ)) (RankMask.expand H Eᶜ E)
  have same (P : Prop) [Decidable P] : (if P then (1:ℚ) else 0) = Contacts.Masks.ind P := by
    by_cases t : P <;> simp [Contacts.Masks.ind,t]
  simpa only [same,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_one,Int.cast_zero,apply_ite (fun x : ℤ => (x:ℚ))] using h

def exactRow (E : Finset (Fin 4)) (z : WordAt j) :=
  ∑ D∈Eᶜ.powerset,(-1:ℚ)^D.card * ∏ i,oneWord j z (D∪E) (Y i)

theorem rowMean (E : Finset (Fin 4)) (z : WordAt j) :
    avg (fun x => Contacts.Masks.ind (asList E = holesRow j Y (x,z))) =
      exactRow j Y E z := by
  simp_rw [exactHoles,expandRat]
  unfold exactRow
  simp_rw [←independent j Y]
  unfold avg
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro D _
  rw [←mul_sum,mul_div_assoc]

theorem targetMean (E : Finset (Fin 4)) :
    avg (fun y => Contacts.Masks.ind (asList E = holesRow j Y y)) =
      avg (exactRow j Y E) := by
  rw [avgProd]
  rw [show exactRow j Y E = fun z => avg (fun x =>
    Contacts.Masks.ind (asList E = holesRow j Y (x,z))) from funext (fun z => (rowMean j Y E z).symm)]
  unfold avg
  rw [←sum_div,←sum_div,sum_comm,div_div,div_div,mul_comm]

#print axioms targetMean
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
