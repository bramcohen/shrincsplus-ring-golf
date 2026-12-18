import Alias29PinLongRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable {a w : Path} {u v : GuardWord}
theorem lateAlias {u v : GuardWord} (g : GuardT (endAt a u) (endAt w v)) :
    a.site 45=w.site 45 ∨ AliasSite (a.site 45) (w.site 45) := by
  have e : (endAt a u).mid=a.site 45 := (a.follows 44).symm
  have f : (endAt w v).mid=w.site 45 := (w.follows 44).symm
  rw [←e,←f]
  by_cases m : (endAt a u).mid=(endAt w v).mid
  · exact Or.inl m
  right
  rcases g with ⟨r,_⟩|⟨r,_⟩
  · exact aliasNeeded (b:=(endAt a u).v) (c:=(endAt w v).v) m r
  exact aliasNeeded (b:= !(endAt a u).v) (c:=(endAt w v).v) m r
theorem newGuard (g : GuardT (endAt a u) (endAt w v)) (ne : a.site 44 ≠ w.site 44) :
    AliasSite (a.site 44) (w.site 44) ∨ AliasSite (a.site 45) (w.site 45) := by
  rcases lateAlias g with e|e
  · rw [show 45=44+1 by decide,a.follows,w.follows] at e
    exact .inl (aliasNeeded ne e)
  exact .inr e
theorem freshQuiet {j : ℕ} (l : 8 ≤ j) (r : j ≤ 9)
    (e : AliasSite (a.site (36+j)) (w.site (36+j))) : Models8 a w .dark := by
  have z : (slot a w 36 0).central=false := by
    apply Bool.eq_false_iff.mpr
    intro q
    exact noCenterAlias ((sameCenter ..).mp q) r e
  refine ⟨trivial,fun n hn => quiet a w 36 0 8 z ?_ n (Nat.zero_le _) hn⟩
  intro i _ hi
  apply Bool.eq_false_iff.mpr
  intro q
  have d := endUnique (a:=a) (w:=w) (i:=i) (by omega) r
    (usedAlias _ _ ((arrivalEq ..).mp q)) e
  omega
theorem guardSplit (g : GuardT (endAt a u) (endAt w v)) :
    (slot a w 36 7).live=true ∨ (Models8 a w .dark ∧ a.site 44 ≠ w.site 44) := by
  rw [carry,sameCenter]
  by_cases e : a.site 44=w.site 44
  · exact .inl e
  refine .inr ⟨?_,e⟩
  rcases newGuard g e with q|q
  · exact freshQuiet (j:=8) (by decide) (by decide) q
  exact freshQuiet (j:=9) (by decide) (by decide) q
#print axioms guardSplit
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
