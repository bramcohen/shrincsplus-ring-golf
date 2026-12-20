import Uniform2754IncompleteWavePhysical
import Uniform2754IncompleteForestBill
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
open _root_.Uniform2754.IncompleteRows (Row)
variable {B : ℕ} {k : Fin 3} {ι : Type}

theorem Book.paysCut (book : Book ι k n B) (A : Row t)
    (branch : B = 28 ∨ B = 32) (mono : ∀ r, Monotone (A.roots.up r))
    (c : Checks A.roots) : PaysCut A k n B := by
  intro route lo hi X h
  exact book.physical (f:=X.f) (g:=X.g) A X.D branch route lo hi mono c
    h.vis h.time h.hj h.ex h.target h.helpers

#print axioms Book.paysCut
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
