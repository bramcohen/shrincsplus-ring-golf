import Uniform2754HighSourceOrbitFirstSlots
import Uniform2754HighSourceOrbitFirstBranch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def lengthEvent (j : ℕ) (i : Fin 63) : Occurrence := fun k n a r =>
  let g := (i.val+1:ℤ)
  let f := firstFrame k r j
  let p := Event.tapes k a
  shortBranch j k n a r ∧
  g ≤ gapLimit n (j+12) ∧
  g.toNat ≤ Wave.window n (firstU n) (46-(j+12)) g.toNat ∧
  ∃ y xs ys, Split f p (j+1) y g xs ys ∧ xs.length + ys.length ≤ n+2 ∧
    subQuote n (j+1) g f p y

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
