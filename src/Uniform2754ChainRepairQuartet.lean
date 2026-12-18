import Uniform2754ChainRepairBasis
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
def flag (S : Set4) : Masks.Mask := fun i => decide (i∈S)

theorem halfDirect (fresh : Bool) : ∀ z∈lane fresh,directMass z 1=halfBits8 z := by
  cases fresh <;> decide +kernel

theorem packet_eq (j : Fin 11) (x : Rank8 j) (fresh : Bool) (S : Set4)
    (z : Run) (m : z∈lane fresh) :
    packet j (vec j.val x) fresh S z=rate4 j.val x (flag S) z := by
  rw [packet,halfDirect fresh z m,rateEq4,ratioEq4 _ _ ((laneTraits fresh z).mp m).1]
  apply congrArg (halfBits8 z * ·)
  apply congrArg avg
  funext y
  apply congrArg Masks.ind
  apply propext
  constructor
  · intro h i w
    exact (mem_filter.mp (h (of_decide_eq_true w))).2
  intro h i l
  exact mem_filter.mpr ⟨mem_univ _,h i (decide_eq_true l)⟩

def selected : Bool → Bool → List Run
  | false,false => still4
  | false,true => [.initial 4]
  | true,false => new4
  | true,true => thru4

theorem picked (fresh b : Bool) :
    ((lane fresh).toFinset.filter (fun z => (z.atSlot 3).live=b))=(selected fresh b).toFinset ∧
    (selected fresh b).Nodup := by cases fresh <;> cases b <;> decide +kernel

theorem column_eq (j : Fin 11) (x : Rank8 j) (fresh b : Bool) (S : Set4) :
    coefficient j (vec j.val x) fresh S b =
    ((selected fresh b).map (rate4 j.val x (flag S))).sum := by
  rw [coefficient,←sum_filter,←List.sum_toFinset _ (picked fresh b).2,←(picked fresh b).1]
  refine sum_congr rfl fun z m => ?_
  exact packet_eq j x fresh S z (List.mem_toFinset.mp (mem_filter.mp m).1)

theorem columnsEqual (j : Fin 11) (x : Rank8 j) (S : Set4) :
    let f := rate4 j.val x (flag S)
    coefficient j (vec j.val x) false S false = partA8 f ∧
    coefficient j (vec j.val x) false S true = partB8 f ∧
    coefficient j (vec j.val x) true S false = partX8 f ∧
    coefficient j (vec j.val x) true S true = partY8 f := by
  simp only [column_eq,selected,partA8,partB8,partX8,partY8,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,true_and]
#print axioms columnsEqual
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

