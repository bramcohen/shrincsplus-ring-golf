import Alias29PinQuiet
import Alias29PinHalf
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
variable {a w : Path} {i : ℕ}
theorem guardAlias {u v : GuardWord} (g : GuardT (endAt a u) (endAt w v)) :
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
theorem lastGuard (m : outerAt a w 36 i) (l : i<8) (u v : GuardWord) :
    ¬ GuardT (endAt a u) (endAt w v) := by
  intro g
  obtain ⟨j,b,_,x,c,r⟩ := m
  have k := guardAlias g
  rw [show 45=36+i+1+(8-i) by omega] at k
  rcases k with e|e
  · exact (ne_of_lt c) (returnCenter r (by omega) (by omega) e).2
  exact (ne_of_lt c) ((returnAlias r b e).resolve_right (by omega)).2
theorem lastSilent (m : outerAt a w 36 i) (l : i<8) (j : ℕ) (b : j<8) :
    event a w (36+j)=.silent := by
  obtain ⟨k,h,q,x,c,r⟩ := m
  rcases le_or_gt j i with e|e
  · exact priorSilent r h (by omega) (by omega)
  exact afterSilent r h c (by omega) (by omega)
#print axioms lastGuard
#print axioms lastSilent
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
