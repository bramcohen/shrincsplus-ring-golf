import Uniform2754ChainRepairExactPass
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
theorem avgTerms {I J V : Type} [Fintype V] (D : Finset I) (E : Finset J) (g : I → J → V → ℚ) :
    avg (fun v => ∑ i∈D,∑ j∈E,g i j v) = ∑ i∈D,∑ j∈E,avg (g i j) := by
  rw [avgLinear D (fun i v => ∑ j∈E,g i j v)]
  exact sum_congr rfl fun i _ => avgLinear E (g i)

theorem exactPeel (j : Fin 11) (x : Word4) (h : K⊆insert i A) (a : i∉A) (f : StatePrice) :
    precise (4*j.val) x (insert i A) K f =
      precise (4*j.val) x A (K.erase i) (applyOne j x (decide (i∉K)) f) := by
  unfold precise
  rw [localAvg i]
  apply congrArg avg
  funext v
  simp_rw [expand h a]
  let g (r : Fin n → Run) (z : Run) (b : Rank) :=
    shares (insert i A) (Function.update r i z) *
      f (final (Function.update r i z)).card (skip x
        (tagAt (4*j.val) (Function.update v i b)) (insert i A) (Function.update r i z))
  rw [avgTerms _ _ g]
  apply sum_congr rfl
  intro r m
  rw [applyOne,mul_sum]
  exact sum_congr rfl fun z _ => payOne j x a v (mem_filter.mp m).1 z f

theorem exactNil (s : ℕ) (x : Word4) (f : StatePrice) :
    precise s x (∅ : Finset (Fin n)) ∅ f=f 0 univ := by
  have no : incomingRuns (∅ : Finset (Fin n)) ∅={fun _ => Run.dark} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun a => funext fun i => out a (notMem_empty _),?_⟩
    rintro rfl
    exact complete (Subset.refl _) (by simp) (fun _ _ => rfl)
  simp [precise,no,shares,skip,final,Run.atSlot,Reentry.Event.live,avgConst]

theorem twoAverages (N : ℕ) (P : Ask) (j : Fin 11) (A K : Finset (Fin n)) :
    proposal (4*j.val) N A K P =
      avg (fun d : Rank8 j => precise (4*j.val) (vec j.val d) A K (P N A.card)) := by
  rw [proposal,avgProd,←reduced j (fun x => precise (4*j.val) x A K (P N A.card))]
  simp only [skipEq,precise]
  rfl
#print axioms exactPeel
#print axioms twoAverages
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

