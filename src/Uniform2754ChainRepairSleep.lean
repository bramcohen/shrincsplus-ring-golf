import Uniform2754ChainRepairDawn
import Uniform2754ChainRepairExposure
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
variable {u t : ℕ}
def arrival (a w : Contacts.Path) (u : ℕ) :=
  u≤36 ∨ lit (w.site 36) 36 a u ∨
  ∃ i<36,∃ j≤8,u=i+1+j ∧ ∃ x, x<size j ∧ markAt a w i j x

theorem illuminated (p : exposedAt 36 w a t) : lit (w.site 36) 36 a t := by
  have zero (x : Site) (t : ℕ) : normal 0 36 t x=x := by
    apply Fin.ext
    simp only [normal,siteAt,Fin.val_zero,Nat.cast_zero,mul_zero,sub_zero]
    omega
  have e := normalized (a':=a) p le_rfl p.2.1 (zero _ _).symm
  rw [zero] at e
  exact e

theorem arrival.quiet (h : arrival a w u) (l : 36≤t) (p : t<u) :
    Reentry.event a w t=.silent := by
  rcases h with m|m|⟨i,hi,j,hj,rfl,x,b,g⟩
  · omega
  · by_contra bad
    obtain ⟨q,qt,qe⟩ := shows bad l (by have := m.2.1;omega)
    have := lit.unique m (illuminated qe)
    omega
  exact afterSilent g hj b (by omega) (by omega)

theorem arrival.outer {i j : ℕ} {x : ℤ} (h : arrival a w u) (l : 36≤ i) (p : i+1+j≤45)
    (m : markAt a w i j x) (lt : x<size j) : u≤ i+1+j := by
  rcases h with g|g|⟨a',ha,n,hn,rfl,y,b,e⟩
  · omega
  · exact (lit.unique g (illuminated (outerShows m l p lt))).le
  have z : markAt a w (a'+1+(i-(a'+1))) j x := by
    rwa [Nat.add_sub_of_le (by omega : a'+1≤ i)]
  have d := (laterOuter e hn b z lt).1
  omega

theorem arrival.ofHit {s : ℕ} {t : Wide.Ticket} (hi : s+4≤36)
    (e : t.keeps s a w) : arrival a w (s+t.d.val+1+t.j) := by
  obtain ⟨x,l,g,h⟩ := inGroup.hit e
  have := size_pos t.j
  exact Or.inr (Or.inr ⟨s+t.d.val,by omega,t.j,t.small,rfl,x,by omega,l,by omega,h⟩)
#print axioms arrival.quiet
#print axioms arrival.outer
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

