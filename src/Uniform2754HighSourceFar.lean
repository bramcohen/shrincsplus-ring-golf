import Uniform2754HighSourcePrior
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable (k : Fin 3) (x y : Ticket)
theorem earlyFar {i j : ℕ} {z : Cover.Tile} (lo : j ≤ i) (early : i+1+z.1-j ≤ 9)
    (age : z.1≤1) (left : 0≤z.2) (right : z.2≤2)
    (hit : occupied k x i z y) : (Event.path k y).site j ≠ (Event.path k x).site j := by
  intro e
  let X := Event.path k x
  let Y := Event.path k y
  let u := i+1+z.1
  have gy := tapeReach Y.site Y.dir Y.follows j (u-j)
  have gx := tapeReach X.site X.dir X.follows j (u-j)
  rw [show j+(u-j)=u by unfold u;omega] at gy gx
  have d := tapeGap gy gx
  rw [show Y.site j=X.site j from e,sub_self] at d
  obtain ⟨m,w,v,h,_⟩ := gapBound d (m:=0) (by decide) (by decide)
  have b : size (u-j) ≤ 512 := (size_mono early).trans (by decide)
  have t := tapeReach X.site X.dir X.follows (i+1) z.1
  obtain ⟨a,g,c,r⟩ := t
  rw [X.follows i] at r
  change (firstFrame k x i).atSite z.1 (Y.site u) _ at hit
  unfold firstFrame FrameOf.atSite Sibling orient at hit
  simp only [X, Y, u, Geometry.same, step] at hit w r
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp age with q|q <;>
    rw [q] at hit w r c <;>
    cases d : (Event.path k x).dir i <;>
    simp [d,size] at hit r c w
  all_goals omega
#print axioms earlyFar
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
