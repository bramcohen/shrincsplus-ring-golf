import Alias29ContactsRun
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths _root_.Alias29.CDF
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace Run
variable (boost : ℕ) (r : Run)

theorem endStay (h : r.valid) :
    (r.atom boost).stay = (r.atSlot 3).live.toNat := by
  cases r <;> simp only [atom,streak,atSlot,valid] at * <;>
    (try split_ifs) <;> first | rfl | omega

theorem capTest (h : r.valid) (n : Fin 4) (c z t : ℕ) :
    (r.atSlot n.val).bid c z ≤ t ↔
      ((r.atom boost).visit=n.val → c+1 ≤ t) ∧
      (Paths.select (r.atom boost) n → z < t) := by
  cases r <;> simp only [atom,streak,atSlot,valid,Paths.select] at * <;>
    (try split_ifs) <;> simp only [Event.bid] <;> omega

end Run

variable {H A : Type} (d : H → A → Draw) (w : Path) (b : ℕ) (j : H) (x : A)
theorem modelAtom (boost : ℕ) (r : Run) (z : Fin (radix b))
    (hr : Models (d j x).path w (4*b) r)
    (hz : ∀ i : Fin 4, (d j x).digit (4*b+i.val)=vec b z i) :
    Contacts.residue d w (4*b) j x = (r.atom boost).stay ∧
    ∀ t : Quad, offer d w (4*b) (fun _ => cap b) j x ≤ t ↔
      visits b (r.atom boost) t ∧ sends b (r.atom boost) z t := by
  constructor
  · rw [Contacts.residue,r.endStay boost hr.1,← hr.2 3 (by decide),carry]
    have e := sameCenter (d j x).path w (4*b) 4
    split
    · rename_i h;rw [e.mpr h];rfl
    · rename_i h;rw [Bool.eq_false_iff.mpr (mt e.mp h)];rfl
  intro t
  change (∀ i, offer d w (4*b) (fun _ => cap b) j x i ≤ t i) ↔ _
  unfold visits sends
  rw [← forall_and]
  refine forall_congr' fun i => ?_
  rw [offered,hz i]
  change (slot _ _ _ _).bid _ _ ≤ _ ↔ _
  rw [hr.2 _ i.isLt]
  exact r.capTest boost hr.1 i _ _ _

def streaks (i : ℕ) :=
  (List.range 4).filter (fun j => decide (i ≤ j)) ++ [4]
def inRuns (i : ℕ) := Run.visit i :: Run.send i :: (streaks (i+1)).map (Run.joins i)
def activeRuns (start : ℕ) (late : Bool) :=
  ((List.range 4).filter (fun j => decide (start ≤ j) && (decide (2 ≤ j) == late))).flatMap inRuns
def rootRuns := (streaks 0).map Run.initial

theorem streakMap (i : ℕ) : (streaks i).map (Run.streak i) = aligned i := by
  unfold streaks aligned
  rw [List.map_append]
  refine congrArg₂ List.append ?_ rfl
  apply List.map_congr_left
  intro x h
  have n := List.mem_range.mp (List.mem_filter.mp h).1
  simp [Run.streak,show x ≠ 4 by omega]

theorem rootMap (boost : ℕ) : rootRuns.map (Run.atom boost) = aligned 0 := by
  rw [rootRuns,List.map_map,← streakMap]
  rfl

theorem activeMap (boost start : ℕ) (late : Bool) :
    (activeRuns start late).map (Run.atom boost) = cohort start boost late := by
  unfold activeRuns cohort
  rw [List.map_flatMap]
  have m : (fun i => (inRuns i).map (Run.atom boost)) = incoming boost := by
    funext i
    rw [inRuns,incoming,List.map_cons,List.map_cons,List.map_map,← streakMap]
    rfl
  rw [m]

#print axioms modelAtom
#print axioms activeMap
end Short2755.Primary.RootGame.Alias29.Reentry
