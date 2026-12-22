import Uniform2754IncompleteD1ProbeRoute
import Uniform2754IncompleteD1ProbeFloor

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem probeFit {r : Row} {t j h : ℕ} {s : State} {v : Move} (early : t ≠ r.last)
    (mem : v ∈ uniformMoves r t s (j+h)) (m : Marks) :
    ∀ z ∈ maskRoutes (t%4) (min s.center 4) h v.check m,
      z.sort.active.length ≤ (target r t s {} v |>.reset r (t+1)).center := by
  have floor := uniformFloor early mem
  have old : v.check = .old → j+h = s.center := by
    intro eq
    by_contra ne
    obtain ⟨mode,_,move⟩ := List.mem_flatMap.mp mem
    exact oldRequires early ne move eq
  intro z hz
  have center : (target r t s {} v |>.reset r (t+1)).center = v.center := by
    unfold State.reset
    split <;> rfl
  rw [center,Marks.sort]
  dsimp only
  rw [(List.mergeSort_perm _ _).length_eq]
  obtain ⟨part,good,rfl⟩ := List.mem_map.mp hz
  have len := beq_iff_eq.mp (List.mem_filter.mp good).2
  unfold activeFloor at floor
  cases c : v.check with
  | skip | leave => simp only [routeMarks,Marks.update,len]; omega
  | join =>
    have one := floor.2 c
    simp only [routeMarks,Marks.update,List.length_cons,len]
    omega
  | old =>
    have same := old c
    simp only [routeMarks,Marks.update]
    split <;> simp only [List.length_append,List.length_map,List.length_replicate,len] <;> omega

#print axioms probeFit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
