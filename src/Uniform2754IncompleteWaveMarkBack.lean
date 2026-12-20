import Uniform2754IncompleteWaveAnchor
import Uniform2754IncompleteWaveMarkGap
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
variable {k : Fin 3} {B j d g : ℕ} {r x : Ticket} {bs : List Bool} {y : ℤ} {v a : Role}

def MarkBack (k : Fin 3) (B : ℕ) (bs : List Bool) (j d : ℕ) (y : ℤ) (v a : Role) :=
  ∃ r x, bs = readBits r B (46-B) ∧ Partial.markAt (Event.path k x) (Event.path k r) j d y ∧
    Landing k (B+4) r x v ∧ snapshotRole k B (j+1-B+d) r x = a

theorem MarkBack.anchor (lo : B ≤ j) {l : ℕ} (early : B+l ≤ j+1+d)
    (time : j+1+g = B+4) (le : d ≤ g+v.lag)
    (mark : Partial.markAt (Event.path k x) (Event.path k r) j d y)
    (land : Landing k (B+4) r x v) :
    Anchor k B l r x (snapshotRole k B (j+1-B+d) r x) := by
  have last := land.2.1
  have hit := markLanding lo (by omega) mark
  exact ⟨by simp only [snapshotRole]; omega,rfl,hit.2.1,fun _ => hit.2.2⟩

#print axioms MarkBack.anchor
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
