import Alias29PinNested
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
variable {a w : Path} {i j h k : ℕ} {x y : ℤ}
theorem laterOuter (m : markAt a w i j x) (l : j ≤ 8) (u : x < size j)
    (v : markAt a w (i+1+h) k y) (b : y < size k) :
    9 ≤ h+1+k ∧ (h+1+k=9 → x=0) := by
  obtain ⟨z,d,e,r⟩ := nestedCone v b
  have c := coexist (a:=a) (i:=i+1) m.2.2 r
  exact (laterMarker l m.1 m.2.1 d e c).resolve_left (fun q => (ne_of_lt u) q.2.1)
theorem guardOrient {f : FrameOf} {r s : Site} {u v : ℤ}
    (a : f.atSite h r u) (b : f.atSite h s v)
    (sup : Support ((r.val:ℤ)-s.val)) : Support (u-v) := by
  obtain ⟨z,l,e⟩ := sup
  cases c : f.reverse
  · refine ⟨z,l,?_⟩
    simp only [FrameOf.atSite,orient,c,Geometry.same,Bool.false_eq_true,↓reduceIte] at a b e ⊢
    omega
  refine ⟨-z,by omega,?_⟩
  simp only [FrameOf.atSite,orient,c,Geometry.same,↓reduceIte] at a b e ⊢
  omega
theorem laterGuard (m : markAt a w i j x) (u : x < size j) (p : j ≤ h)
    (s : Support (((a.site (i+1+h)).val:ℤ)-(w.site (i+1+h)).val)) : 8 ≤ h := by
  by_contra! bad
  obtain ⟨z,d,e,r⟩ := positionCone w i h
  have small := size_mono (show h ≤ 7 by omega)
  change size h ≤ 128 at small
  have l := m.1
  rcases p.eq_or_lt with q|q
  · subst h
    have g := guardOrient (r:=(a.site (i+1+j))) m.2.2 r s
    obtain ⟨v,hv,k⟩ := g
    unfold Geometry.same at k;omega
  obtain ⟨n,rfl⟩ : ∃ n, h=j+(n+1) := ⟨h-j-1,by omega⟩
  have v := FrameOf.advanceSite (p:=unitTape a) (a:=()) (t:=i+1) m.2.2 (n+1)
  obtain ⟨b,c,lo,hi,_,lt⟩ := enclosure v l u.le (size_pos j) (splitSize j n)
  have g := guardOrient (r:=a.site (i+1+(j+(n+1)))) (u:=b) c.symm r s
  have := supportSeparated (d:=b-z) g rfl (by omega) (by omega)
  have := lt u
  omega
#print axioms laterOuter
#print axioms laterGuard
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
