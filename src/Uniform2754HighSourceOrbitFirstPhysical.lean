import Uniform2754HighSourceOrbitFirstSlots
import Uniform2754HighSourceOrbitFirstAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
theorem constrained (lo : 29 ≤ n) (hi : n ≤ 73) (l : 12 ≤ t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024) :
    Survives f p t h g := by
  refine ⟨occupied f p t h g,filter_subset _ _,?_,assignSlots hg sites⟩
  have a := slotArea (f:=f) (p:=p) (t:=t) (h:=h) (g:=g)
  have b := unpaidFirst (allBooks n lo hi) lo (by omega) l r hg time sites
  unfold need
  omega

theorem physical {j : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}
    (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) (e : partialAt j 11 k n a r) :
    let f := firstFrame k r j
    let p := Event.tapes k a
    ∃ y g xs ys, Split f p (j+1) y g xs ys ∧ xs.length + ys.length ≤ n+2 ∧
      g ≤ gapLimit n (j+1+11) ∧ subQuote n (j+1) g f p y := by
  have gap : gapAt j k n a r := by
    unfold gapAt
    rw [min_eq_left (by omega : 11 ≤ 45-j)]
    exact e
  obtain ⟨_,y,g,xs,ys,s⟩ := selectGap k gap
  obtain ⟨v,_,_,roots⟩ := subFrame s 0 g le_rfl s.pos (by omega)
  refine ⟨y,g,xs,ys,s,by simpa using s.length,
    rootLimit lo (by omega) (by omega) (Or.inl hi) (by omega) roots,?_⟩
  intro o w ol wl ow
  obtain ⟨z,rev,x,m⟩ := subFrame s o w ol wl ow
  refine ⟨z,rev,x,?_⟩
  intro h time small
  exact ⟨constrained lo hi (by omega) m wl time small,
    forest lo (by omega) (by omega) (Or.inl hi) m wl h time small⟩
#print axioms physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
