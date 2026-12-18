import Alias29PinEndShift
import Alias29ContactsRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {a w : Path} {t n : ℕ}
theorem farAlias (e : AliasSite (a.site t) (w.site t))
    (h : AliasSite (a.site (t+1+n)) (w.site (t+1+n))) : 9 ≤ n := by
  obtain ⟨z,r,l,u⟩ := shiftAlias e
  have g := physicalGap (unitTape a) w (t+1) n () (d:=z) r
  obtain ⟨y,m,i,j,_⟩ := gapBound (m:=2) g l u
  by_contra! b
  have q := size_mono (show n ≤ 8 by omega)
  change _ ≤ 256 at q
  exact aliasSeparated h m (by omega) (by omega)
theorem endUnique {i j : ℕ} (li : i ≤ 9) (lj : j ≤ 9)
    (e : AliasSite (a.site (36+i)) (w.site (36+i)))
    (h : AliasSite (a.site (36+j)) (w.site (36+j))) : i=j := by
  rcases lt_trichotomy i j with r|r|r
  · rw [show 36+j=36+i+1+(j-i-1) by omega] at h
    have := farAlias e h
    omega
  · exact r
  rw [show 36+i=36+j+1+(i-j-1) by omega] at e
  have := farAlias h e
  omega
theorem noCenterAlias (e : a.site t=w.site t) (l : n ≤ 9)
    (h : AliasSite (a.site (t+n)) (w.site (t+n))) : False := by
  have r : Geometry.same 0 ((a.site t).val-(w.site t).val : ℤ) := by rw [e,sub_self];rfl
  have g := physicalGap (unitTape a) w t n () (d:=0) r
  obtain ⟨y,m,i,j,_⟩ := gapBound (m:=0) g (by decide) (by decide)
  have q := size_mono l
  change _ ≤ 512 at q
  exact aliasSeparated h m (by omega) (by omega)
#print axioms endUnique
#print axioms noCenterAlias
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
