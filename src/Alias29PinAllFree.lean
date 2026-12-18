import Alias29PinAllGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200
variable {a w : Path} {c b : Column} {i : ℕ}
theorem allFree (m : outerAt (completePath a c) (completePath w b) 36 i) (l : i<8) :
    ¬ Affects (realize (a.site 44) c) (realize (w.site 44) b) := by
  intro h
  obtain ⟨j,k,_,x,lt,r⟩ := m
  have ne : a.site 44≠w.site 44 := by
    intro q
    rw [←unchangedSite a c (by decide : 44≤44),←unchangedSite w b (by decide : 44≤44),
      show 44=36+i+1+(7-i) by omega] at q
    exact (ne_of_lt lt) (returnCenter r (by omega) (by omega) q).2
  rcases allAlias h ne with e|⟨d,e⟩
  · rw [←unchangedSite a c (by decide : 44≤44),←unchangedSite w b (by decide : 44≤44),
      show 44=36+i+1+(7-i) by omega] at e
    exact (ne_of_lt lt) ((returnAlias r k e).resolve_right (by omega)).2
  let b' : Column := (d,b.2)
  have t : markAt (completePath a c) (completePath w b') (36+i) j x := by
    rw [markAt,extFrame _ _ (by omega)]
    rw [markAt,extFrame _ _ (by omega)] at r
    exact r
  change AliasSite (step (a.site 44) c.1) (step (w.site 44) b'.1) at e
  rw [←nextColumn,←nextColumn,show 45=36+i+1+(8-i) by omega] at e
  exact (ne_of_lt lt) ((returnAlias t k e).resolve_right (by omega)).2
#print axioms allFree
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
