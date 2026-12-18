import Uniform2754ChainRepairTariff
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

def lane (fresh : Bool) := if fresh then arrivalMenu else centeredMenu
theorem nodup (fresh : Bool) : (lane fresh).Nodup := by cases fresh <;> decide +kernel

theorem laneTraits (fresh : Bool) (z : Run) :
    z∈lane fresh ↔ z.valid ∧ z≠.dark ∧ ((z.atSlot 0).central=true ↔ fresh=false) := by
  cases fresh <;> cases z <;>
    simp [lane,centeredMenu,arrivalMenu,Run.valid,Run.atSlot,Reentry.Event.central]
  all_goals split_ifs <;> simp [Reentry.Event.central] <;> omega

theorem laneFactor (fresh : Bool) : ∀ z∈lane fresh,
    directMass z 1=((z.atom 1).copies:ℚ)/(if fresh then 32 else 16) := by
  cases fresh <;> decide +kernel

theorem laneSurvive (fresh : Bool) : ∀ z∈lane fresh,
    ((z.atSlot 3).live=true ↔ bucket z=5) := by
  cases fresh <;> decide +kernel

theorem laneSum (fresh : Bool) (f : StatePrice) (k : ℕ) (m : Finset (Fin 4)) :
    (∑ z∈(lane fresh).toFinset,
      directMass z 1 * _root_.Uniform2754.Transition.move f k m (bucket z)) =
      byRuns fresh f k m := by
  unfold byRuns
  rw [show (if fresh then arrivalMenu else centeredMenu)=lane fresh from rfl,←List.sum_toFinset _ (nodup fresh),sum_div]
  exact sum_congr rfl fun z h => by
    rw [laneFactor fresh z (List.mem_toFinset.mp h),div_mul_eq_mul_div]

theorem slots (t : r∈incomingRuns A K) (a : i∈A) :
    r i∈lane (decide (i∉K)) := by
  obtain ⟨m,k⟩ := mem_filter.mp t
  have j := traced (i:=i) m
  exact (laneTraits _ _).mpr ⟨j.1,j.2.mpr a,by simp [←k,firstTrue]⟩

theorem complete (h : K⊆A) (live : ∀ i∈A,r i∈lane (decide (i∉K)))
    (dark : ∀ i∉A,r i=.dark) : r∈incomingRuns A K := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro i
    by_cases a : i∈A
    · have p := (laneTraits _ _).mp (live i a)
      rw [if_pos a]
      exact listed4 p.1 p.2.1
    rw [if_neg a,mem_singleton,dark i a]
  ext i
  rw [firstTrue]
  by_cases a : i∈A
  · simpa using ((laneTraits _ _).mp (live i a)).2.2
  have k := mt (@h i) a
  simp [dark i a,k,Run.atSlot,Reentry.Event.central]

theorem out (t : r∈incomingRuns A K) (a : i∉A) : r i=.dark :=
  not_not.mp (mt (traced (mem_filter.mp t).1).2.mp a)
#print axioms complete
#print axioms laneSum
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

