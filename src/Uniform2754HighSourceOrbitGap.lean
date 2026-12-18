import Uniform2754HighSourceOrbitLimits
import Uniform2754HighSourceOrbitClasses
import Alias29CoverSplitRole
import Alias29CoverSecondary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
set_option maxHeartbeats 2500000
set_option maxRecDepth 19000

variable {n t : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}

theorem rootLimit (lo : 29 ≤ n) (hi : n ≤ 77) (l : 12 ≤ t) (late : n ≤ 73 ∨ 38 ≤ t) (u : t < 46)
    (r : Many.roots f p t (46-t) g) : g ≤ gapLimit n t := by
  rw [gapLimit,if_neg (ne_of_lt u)]
  by_contra bad
  have v := forecast n lo hi
  have k := v.reach ⟨45-t,by unfold horizon; split <;> omega⟩
  change Wave.window n (cap n) (45-t+1) (Wave.allowance (digits n) (45-t)+1) <
    Wave.allowance (digits n) (45-t)+1 at k
  rw [show 45-t+1=46-(t+0) by omega] at k
  have b : Wave.allowance (digits n) (45-t) < 2048 := Nat.mod_lt _ (by decide)
  exact Wave.noRun (p:=p) (f:=f) (l:=0) (t:=t) (h:=0)
    (Fintype.card_fin n).le v.valid (by omega) (by omega) (by omega) k
    (fun x h e => r x h (by omega))

/-- A second cover of the actual gap, with distinct owners. Every height
    that respects both the remaining horizon and the 1024-site limit works. -/
theorem forest (lo : 29 ≤ n) (hi : n ≤ 77) (l : 12 ≤ t) (late : n ≤ 73 ∨ 38 ≤ t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (h : ℕ) (time : t+h ≤ 46) (sites : g*size h ≤ 1024) :
    Many.Packed f p t h g (min (gapLimit n (t+h):ℤ) (g*size h)) := by
  let d := min (gapLimit n (t+h):ℤ) (g*size h)
  have a : 0 ≤ d := le_min (Int.natCast_nonneg _) (Int.mul_pos hg (size_pos h)).le
  rcases Many.advance r hg sites (by omega) d a (min_le_right ..) with z|⟨z,w,_,⟨y,y0,y1,_⟩,v⟩
  · exact z
  rw [show 46-t-h=46-(t+h) by omega] at v
  have lim := rootLimit lo hi (by omega) (by omega) (by omega) v
  unfold d at lim y1
  omega

theorem gapControl {j : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}
    (lo : 29 ≤ n) (hi : n ≤ 77) (late : n ≤ 73 ∨ 26 ≤ j) (e : gapAt j k n a r) :
    let frame := firstFrame k r j
    let tape := Event.tapes k a
    ∃ y g xs ys, Split frame tape (j+1) y g xs ys ∧
      xs.length + ys.length ≤ n+2 ∧ g ≤ gapLimit n (j+1+11) ∧
      ∃ w : FrameOf, w.reverse = frame.reverse ∧ frame.atSite 11 w.site y ∧
        ∀ h, j+1+11+h ≤ 46 → g*size h ≤ 1024 →
          Many.Packed w tape (j+1+11) h g (min (gapLimit n (j+1+11+h):ℤ) (g*size h)) := by
  obtain ⟨hj,y,g,xs,ys,s⟩ := selectGap k e
  obtain ⟨w,rev,atY,roots⟩ := Many.fromGap _ _ _ _ s
  rw [show 46-(j+1)-11 = 46-(j+1+11) by omega] at roots
  exact ⟨y,g,xs,ys,s,by simpa using s.length,rootLimit lo hi (by omega) (by omega) (by omega) roots,
    w,rev,atY,forest lo hi (by omega) (by omega) roots s.pos⟩
#print axioms gapControl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
