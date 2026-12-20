import Uniform2754IncompleteWaveTestMass
import Uniform2754IncompleteWaveSilent
import Uniform2754IncompleteWavePickPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
variable {k : Fin 3} {B i d : ℕ} {r : Ticket} {b : Bucket n} {j : Fin n}
variable {bs : List Bool} {inner : Bool} {y : ℤ} {l : Leg n} {t : Test} {X : Finset (Fin n)}

theorem markerAt (lo : 1 ≤ i)
    (site : siteAt (Event.tapes k b) (Event.path k r) B i inner d y j) :
    Partial.markAt (Event.path k (b j)) (Event.path k r) (B+i-1) d y := by
  rw [Partial.markAt,show B+i-1+1=B+i by omega]
  exact site.2.1

theorem quietTurn (stop : B ≤ 32) (eq : bs = readBits r B (46-B))
    (phy : l.Physical k r b B) (ok : eligibleSlot l.u.M l.u.good i true)
    (hit : Partial.markAt (Event.path k (b j)) (Event.path k r) (B+i-1) 0 1) :
    Event.turn (b j) (B+i-1+1+0) = turnAt B (origin bs) (B+i-1+1+0) := by
  obtain ⟨lo,_,fail,g⟩ := ok
  obtain ⟨flag,small⟩ := g rfl
  have quiet := silentOfClear phy.seen.model phy.valid.stage.bound
    (phy.valid.stage.flag.mp flag) _ fail (by omega) j
  rw [show B+(i-1)+1 = B+i-1+1 by omega] at quiet
  have tr := targetTracks k r (B:=B) (by omega)
  rw [eq,tr.dir (by simp only [origin]; omega) (by omega)]
  exact innerTurn hit quiet

theorem testSnap (stop : B ≤ 32) (eq : bs = readBits r B (46-B))
    (phy : l.Physical k r b B) (sel : l.z.Selected j t X) :
    t.snap k B bs (snapshotRole k B t.delay r (b j)) := by
  have rate := sel.fits _ (l.u.rated phy.valid.choice)
  have hit := sel.fits _ phy.matched.1
  cases t with
  | central i inner date =>
    obtain ⟨_,a,rfl,d,le,site⟩ := hit
    have same := mem_singleton.mp sel.mem
    subst a
    have ok : eligibleSlot l.u.M l.u.good i inner := rate.1
    have m := markerAt ok.1 site
    refine ⟨d,le,r,b j,eq,m,?_,rfl⟩
    intro q
    obtain ⟨rfl,rfl⟩ := (show inner = true ∧ d = 0 by simpa using q)
    exact quietTurn stop eq phy ok m
  | band i inner d wt m =>
    obtain ⟨u,_,x,site,tierEq,_⟩ := hit.2 j sel.mem
    obtain ⟨ok,low,p,le,_⟩ := rate
    have lo := ok.1
    have top : d ≤ 8 := le.trans (lastLe ..)
    obtain ⟨z,hz,g⟩ := gridMem (depthTime inner (B+i)) (show present (Partial.frame (Event.path k r) (B+i-1)) (Event.tapes k b) (B+i) inner (depthAt inner (B+i)) u x j from site) low top tierEq
    refine ⟨z,hz,?_⟩
    dsimp only
    rw [g]
    exact ⟨r,b j,eq,markerAt lo site,by simp,rfl⟩

#print axioms testSnap
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
