import Uniform2754IncompleteWavePick
import Uniform2754IncompleteWaveLegPoint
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
def Test.delay (t : Test) := if t.isEarly then 0 else 4

namespace Leg
variable {l : Leg n} {j : Fin n} {X : Finset (Fin n)} {t : Test} {B : ℕ}

theorem chargePick (used : j ∈ l.z.names) (sel : l.z.Selected j t X) :
    l.point B j = (t.point (j ∈ l.c.Z) : ℚ) := by
  have o : j ∉ l.u.owners := disjoint_right.mp l.separate used
  have d : j ∉ l.c.ordinary := fun m => o (mem_sdiff.mp (l.ordinarySub m)).1
  simp [point,o,d,used,sel.point,Transfer.reused,l.repairs]

theorem timing (ok : l.Valid B) (sel : l.z.Selected j t X) :
    (if j ∈ l.late then 4 else 0) = t.delay := by
  have h := sel.part
  unfold Test.delay
  cases e : t.isEarly <;> rw [e] at h
  · have m : j ∈ l.late := mem_union_left _ h
    simp [m]
  have m : j ∈ l.early := by
    rw [l.earlyEq]
    exact mem_union_right _ h
  simp [disjoint_left.mp (l.disjoint ok) m]

#print axioms chargePick
#print axioms timing
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
