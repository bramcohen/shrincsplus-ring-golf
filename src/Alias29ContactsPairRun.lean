import Alias29ContactsPairSite
import Alias29ContactsSegment
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

def innerRuns (i : ℕ) (flip : Bool) : List Run :=
  if flip then .dark :: (List.range (4-i)).map (fun j => .joins i (i+1+j))
  else [.visit i,.send i]

def forcedRuns (i : ℕ) (outer flip : Bool) : List Run :=
  if outer then [.dark] else innerRuns i flip

variable {a w : Path} {s i : ℕ} {outer d : Bool}
theorem pairNoRoot (hi : i < 4)
    (e : a.site (s+i) = pairSite (w.site (s+i)) d outer) :
    (slot a w s 0).central = false := by
  apply Bool.eq_false_iff.mpr
  intro z
  have c := (sameCenter a w s 0).mp z
  rw [Nat.add_zero] at c
  exact noActivationFromCenter (unitTape a) w (h:=()) (t:=s) c i (by omega) (siteFar e)

theorem pairOnly (hi : i < 4)
    (e : a.site (s+i) = pairSite (w.site (s+i)) d outer)
    (j : ℕ) (hj : j < 4) (k : (slot a w s j).arrival=true) : j=i := by
  have u := usedFar _ _ ((arrivalEq ..).mp k)
  have v := siteFar e
  have := separated _ _ u v
  have := separated _ _ v u
  omega

theorem prescribedRun (hi : i < 4)
    (e : a.site (s+i) = pairSite (w.site (s+i)) d outer) {r : Run}
    (h : Models a w s r) :
    r ∈ forcedRuns i outer (d != w.dir (s+i)) := by
  have g := pairNoRoot hi e
  rw [h.2 0 (by decide)] at g
  have m := h.2 i hi
  rw [slot,event,e] at m
  by_cases z : r = .dark
  · subst r
    cases outer
    · rw [innerChoice] at m
      unfold forcedRuns innerRuns
      simp only [Bool.false_eq_true, if_false]
      split
      · simp
      · rename_i j
        simp [innerEvent,j,Run.atSlot] at m
        split at m <;> contradiction
    · simp [forcedRuns]
  have t : r.toll=1 := by
    cases r <;> simp [Run.toll,Run.atSlot,Event.central] at g z ⊢
    split_ifs at g <;> simp [Event.central] at g <;> omega
  have u := Run.span h.1 z
  have a' := Run.arriving h.1 t
  have j := pairOnly hi e r.first (by omega) (by rw [h.2 _ (by omega)];exact a')
  rw [j] at a'
  cases outer
  · rw [innerChoice] at m
    have v := h.1
    cases r <;> simp only [Run.toll,Run.first,Run.valid] at t j v <;> try contradiction
    all_goals subst i; simp [forcedRuns,innerRuns,innerEvent,Run.atSlot] at m ⊢
    all_goals split_ifs at m ⊢ <;> try contradiction
    all_goals simp <;> try omega
    rename_i x y _ _
    exact ⟨y-(x+1),by omega,by omega⟩
  · rw [outerSilent] at m
    rw [←m] at a'
    contradiction

theorem pairRun (hi : i < 4)
    (e : a.site (s+i) = pairSite (w.site (s+i)) d outer) :
    ∃ r ∈ forcedRuns i outer (d != w.dir (s+i)), Models a w s r := by
  obtain ⟨r,h⟩ := classify a w s
  exact ⟨r,prescribedRun hi e h,h⟩

#print axioms pairRun
end Short2755.Primary.RootGame.Alias29.Reentry
-- probe orig032 1231
