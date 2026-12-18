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
abbrev Chart := Set4 → ℕ → ℚ
def unveil (W : Chart) : StatePrice := fun k M => ∑ S : Set4,basis S (W S) k M
def stepChart (j : Fin 11) (x : Word4) (fresh : Bool) (W : Chart) : Chart :=
  fun S => pairStep j x fresh S (W S)

theorem addMasks (j : Fin 11) (x : Word4) (fresh : Bool) (W : Chart) :
    applyOne j x fresh (unveil W)=unveil (stepChart j x fresh W) := by
  funext k M
  have h (S : Set4) := congrFun (congrFun (applyBasis j x fresh S (W S)) k) M
  have eq : unveil (stepChart j x fresh W) k M =
      ∑ S : Set4,applyOne j x fresh (basis S (W S)) k M :=
    sum_congr rfl fun S _ => (h S).symm
  rw [eq]
  simp only [applyOne,unveil]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←mul_sum,avgLinear univ (fun S d => basis S (W S) (k+liveBit z)
      (stripMask x (vec j.val d) z M))]

theorem manyMasks (j : Fin 11) (x : Word4) (fresh : Bool) (W : Chart) (k : ℕ) :
    (applyOne j x fresh)^[k] (unveil W) = unveil ((stepChart j x fresh)^[k] W) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,addMasks]

def foldedMasks (j : Fin 11) (x : Word4) (f : StatePrice) (k d : ℕ) :=
  (stepChart j x false)^[k] ((stepChart j x true)^[d] (fun S u => offsets f 4 u S))

theorem reducedMasks (j : Fin 11) (x : Word4) (f : StatePrice) (k d : ℕ) :
    many (applyOne j x) f k d 0 univ =
    ∑ S : Set4,foldedMasks j x f k d S 0 := by
  have e : f=unveil (fun S u => offsets f 4 u S) := decompose _
  conv_lhs => rw [many,e,manyMasks,manyMasks]
  simp only [unveil,basis,subset_univ,if_true,foldedMasks]
#print axioms reducedMasks
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

