import Alias29PinDistance
import Alias29PinChain
import Alias29PartialPhysical
import Alias29PartialStep
import Alias29ContactsPairCutRoot
import Alias29ContactsPairCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Paths PhysicalRanks Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
def target (f : FrameOf) (j : ℕ) (x : ℤ) : Site :=
 let z := if f.reverse then size j*f.site.val+(size j-1)-(1024+x) else size j*f.site.val+(1024+x)
 ⟨(z%2049).toNat,by omega⟩
theorem limits {a w : Path} {s i r j : ℕ} {x : ℤ} {rev : Bool} (hs : s ≤ i)
  (rel : Released a w s r)
  (m : FrameOf.marker ⟨Sibling w i,rev⟩ (unitTape a) (i+1) j x ()) :
  (r ≤ 4 → 8 ≤ i+1-s+j) ∧ (r ≤ 2 → 9 ≤ i+1-s+j) ∧ (r ≤ 1 → 10 ≤ i+1-s+j) := by
 have e := markerAge hs rel m
 have bound (n : ℕ) (h : i+1-s+j ≤ n) :=
  e.trans_le (Int.mul_le_mul_of_nonneg_left (size_mono h) (by omega))
 refine ⟨?_,?_,?_⟩ <;> intro h <;> by_contra q
 · have : 1024 < ((r:ℤ)+1)*128 := bound 7 (by omega)
   omega
 · have : 1024 < ((r:ℤ)+1)*256 := bound 8 (by omega)
   omega
 · have : 1024 < ((r:ℤ)+1)*512 := bound 9 (by omega)
   omega
#print axioms limits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
