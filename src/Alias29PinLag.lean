import Alias29PinNested
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
variable {a w : Path} {i j h k : ℕ} {x y : ℤ}
theorem laterOuter (m : markAt a w i j x) (l : j ≤ 8) (u : x < size j)
  (v : markAt a w (i+1+h) k y) (b : y < size k) :
  9 ≤ h+1+k ∧ (h+1+k=9 → x=0) := by
 obtain ⟨z,d,e,r⟩ := nestedCone v b
 have c := coexist (a:=a) (i:=i+1) m.2.2 r
 exact (laterMarker l m.1 m.2.1 d e c).resolve_left (fun q => (ne_of_lt u) q.2.1)
#print axioms laterOuter
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
