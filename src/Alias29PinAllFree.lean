import Alias29PinEndWitness
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200
section
variable {a w : Path} {c b : Column} {x y : Site}
theorem allAlias (h : Affects (realize x c) (realize y b)) (ne : x≠y) :
    AliasSite x y ∨ ∃ d, AliasSite (step x c.1) (step y d) := by
  have t {d u v : Bool} (q : step (step x c.1) u = step (step y d) v) :
      AliasSite x y ∨ ∃ k, AliasSite (step x c.1) (step y k) := by
    by_cases e : step x c.1=step y d
    · exact .inl (aliasNeeded ne e)
    exact .inr ⟨d,aliasNeeded e q⟩
  rcases h with (q|⟨q,_⟩)|(q|⟨q,_⟩)|(⟨q,_⟩|⟨q,_⟩)|⟨d,q|q⟩
  · exact .inl (aliasNeeded (b:=c.1) (c:= !b.1) ne q)
  · exact .inl (aliasNeeded (b:= !c.1) (c:= !b.1) ne q)
  · exact t (d:=b.1) (u:=c.2.1) (v:= !b.2.1) q
  · exact t (d:=b.1) (u:= !c.2.1) (v:= !b.2.1) q
  · exact t (d:=b.1) (u:=c.2.1) (v:=b.2.1) q
  · exact t (d:=b.1) (u:= !c.2.1) (v:=b.2.1) q
  · exact t (d:= !b.1) (u:=false) (v:=d) q.symm
  exact t (d:= !b.1) (u:=true) (v:=d) q.symm
theorem nextColumn (a : Path) (c : Column) :
    (completePath a c).site 45=step (a.site 44) c.1 := by
  rw [extSite _ _ (by decide),extendedSite,if_neg (by decide : ¬45≤44)]
theorem allQuiet (h : Affects (realize (a.site 44) c) (realize (w.site 44) b)) (ne : a.site 44≠w.site 44) :
    Models8 a w .dark := by
  rcases allAlias h ne with z|⟨d,z⟩
  · exact freshQuiet (j:=8) (by decide) (by decide) z
  let b' : Column := (d,b.2)
  change AliasSite (step (a.site 44) c.1) (step (w.site 44) b'.1) at z
  rw [←nextColumn,←nextColumn] at z
  have f := freshQuiet (j:=9) (by decide) (by decide) z
  refine ⟨trivial,fun n hn => ?_⟩
  rw [←extSlot a w c b' hn]
  exact f.2 n hn
#print axioms allQuiet
end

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
