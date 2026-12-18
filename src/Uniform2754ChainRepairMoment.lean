import Uniform2754ChainRepairQuartet
import Uniform2754ChainRepairBinomial
import Uniform2754ChainRepairExactTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths
theorem foldedEq (j : Fin 11) (x : Rank8 j) (S : Set4) (f : StatePrice) (k d : ℕ) :
    foldedMasks j (vec j.val x) f k d S 0 =
      let g := rate4 j.val x (flag S)
      ∑ u∈range (k+1),∑ v∈range (d+1),
        select8 (partA8 g) (partB8 g) k u *
        select8 (partX8 g) (partY8 g) d v * offsets f 4 (u+v) S := by
  obtain ⟨a,b,c,e⟩ := columnsEqual j x S
  rw [foldedMasks,marchStep,marchStep,a,b,c,e,marching]
  refine sum_congr rfl fun u _ => ?_
  rw [marching,mul_sum]
  exact sum_congr rfl fun v _ => by simp [mul_assoc]

def momentPrice (j : Fin 11) (P : Ask) (N k d : ℕ) :=
  ∑ S : Set4,∑ u∈range (k+1),∑ v∈range (d+1),
    moment8 k d u v j (flag S) * offsets (P N (k+d)) 4 (u+v) S

theorem momentEq (j : Fin 11) (P : Ask) (N k d : ℕ) :
    uniformPrice j P N k d=momentPrice j P N k d := by
  have swap {I V : Type} [Fintype V] (D : Finset I) (g : V → I → ℚ) :
      avg (fun v => ∑ i∈D,g v i) = ∑ i∈D,avg (fun v => g v i) :=
    avgLinear D (fun i v => g v i)
  have multiple {V : Type} [Fintype V] (g : V → ℚ) (r : ℚ) :
      avg (fun v => g v * r)=avg g * r := by rw [avg,avg,←sum_mul];ring
  simp only [uniformPrice,reducedMasks,foldedEq,swap,multiple,momentPrice,moment8]
#print axioms momentEq
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

