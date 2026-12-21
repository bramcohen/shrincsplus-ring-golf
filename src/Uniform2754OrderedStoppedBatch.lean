import Uniform2754OrderedStoppedOwner
import Uniform2754ChainOrderedProofPruned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired

namespace Stopping


variable {m : Fin 9} {u : Ticket}

def depthOf (L : List (Cover.Mark (Fin n))) := generation (L.map Cover.forget)

theorem bounded (v : Population k n 35 x) (e : xs ∈ batches (p:=35) v m)
    (ord : ordered 35 m) :
    depthOf xs ≤ 8 ∧ ∀ u, SamePast k 35 x u →
    (∑ d ∈ range (depthOf xs+1), finalBatch (populationBatch v xs) k
      (force 35 d (len (depthOf xs) d) u)/2^(len (depthOf xs) d)) / Fintype.card (Bucket n) ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) *
        (quoteMass (p:=35) v xs / 2^(depthOf xs)) := by
  obtain ⟨l,b,real,act⟩ := batchSpec (p:=35) (m:=m) (xs:=xs) v e
  have ne : xs ≠ [] := by intro q;rw [q,List.length_nil] at l;omega
  let z := xs.getLast ne
  have hz : xs.getLast?=some z := List.getLast?_eq_some_getLast ne
  have short : xs.length ≤ 8 := by
    change (40 ≤ 35 ∨ m.val+3 ≤ 8) at ord
    omega
  have same : depthOf xs=z.i := by
    simp only [depthOf,generation,List.getLast?_map,hz,Option.map_some,Option.getD_some]
    rfl
  rw [same]
  have depth := Cover.levels act (span_le _) _ (List.mem_of_getLast? hz)
  refine ⟨by omega,?_⟩
  intro u q
  rw [←mul_div_assoc _ (quoteMass (p:=35) v xs)]
  refine le_trans ?_ (div_le_div_of_nonneg_right (quoteBound (p:=35) (m:=m) v e) (by positivity : (0:ℚ)≤2^z.i))
  rw [div_right_comm (fullMeasureP (p:=35) v xs),fullMeasureP,hz]
  dsimp only
  refine div_le_div_of_nonneg_right ((pairPopulation q v act (span_le _) short z hz real).trans_eq ?_)
    (Nat.cast_nonneg _)
  rw [sum_div]
  apply sum_congr rfl
  intro live _
  unfold costBody
  dsimp only
  rw [show 36-((35:Fin 44).val+1)=0 by decide, show (35:Fin 44).val+1+z.i-36=z.i by
    change 36+z.i-36=z.i;omega, pow_zero,sub_self,zero_mul,add_zero,div_one]
  rw [mul_right_comm, mul_div_cancel_right₀ _ (by positivity)]
#print axioms bounded
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
