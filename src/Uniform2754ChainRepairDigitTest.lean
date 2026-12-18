import Uniform2754ChainRepairVisitTest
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

theorem exactLine (S : Set4) (j : Fin 11) (x : Rank8 j) (k d i : ℕ) :
    many (applyOne j (vec j.val x)) (basis S (live i)) k d 0 univ =
    let g := rate4 j.val x (flag S)
    ∑ u∈range (k+1),∑ v∈range (d+1),
      select8 (partA8 g) (partB8 g) k u *
      select8 (partX8 g) (partY8 g) d v * live i (u+v) := by
  have h (b : Bool) (g : ℕ → ℚ) :
      applyOne j (vec j.val x) b (basis S g)=basis S
        (march (coefficient j (vec j.val x) b S false) (coefficient j (vec j.val x) b S true) g) :=
    applyBasis _ _ _ _ _
  obtain ⟨a,b,c,e⟩ := columnsEqual j x S
  rw [many,along _ _ _ _ (h true),along _ _ _ _ (h false),a,b,c,e]
  simp only [basis,subset_univ,if_true,marching,mul_sum,zero_add,mul_assoc]

theorem exactColumn (S : Set4) (j : Fin 11) (k d i : ℕ) :
    ticketPrice (some j) (basis S (live i)) k d =
    ∑ u∈range (k+1),∑ v∈range (d+1),moment8 k d u v j (flag S)*live i (u+v) := by
  have swap {I V : Type} [Fintype V] (D : Finset I) (g : V → I → ℚ) :
      avg (fun v => ∑ i∈D,g v i) = ∑ i∈D,avg (fun v => g v i) :=
    avgLinear D (fun i v => g v i)
  have multiple {V : Type} [Fintype V] (g : V → ℚ) (r : ℚ) :
      avg (fun v => g v * r)=avg g * r := by rw [avg,avg,←sum_mul];ring
  simp only [ticketPrice,uniformPrice,exactLine,swap,multiple,moment8]
#print axioms exactColumn

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

