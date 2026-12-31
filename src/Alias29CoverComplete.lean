import Alias29CoverGeometry
import Alias29CoverSpans
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Finset Contacts Batch Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
set_option maxHeartbeats 2100000
set_option maxRecDepth 17000
variable {H : Type} {f : FrameOf} {p : Tapes H} {t h : ℕ} {xs : List (Mark H)}
def Complete (f : FrameOf) (p : Tapes H) (t h : ℕ) (xs : List (Mark H)) :=
 (profile f p t h).Trail 0 (size h) (-1) 0 xs
theorem levels (e : Complete f p t h xs) (hh : h≤11) (x : Mark H) (hx : x ∈ xs) :
  x.i+2≤xs.length := by
 have m := Band.depth (potential f p t h hh) e x hx
 rw [show bits 0=0 by decide,zero_add] at m
 exact m
theorem distinct (e : Complete f p t h xs) (hh : h≤11) (hl : xs.length≤11) :
  Function.Injective (fun j : Fin xs.length => (xs.get j).key) := by
 have u (j : Fin xs.length) := (Band.Trail.after _ e _ (List.get_mem xs j)).1.2
 have v (j : Fin xs.length) : (xs.get j).i≤9 := by
  have := levels e hh _ (List.get_mem xs j);omega
 intro i j h'
 apply Band.inject e
 have a := u i
 change (xs.get i).key = (xs.get j).key at h'
 rw [h'] at a
 obtain ⟨m,n⟩ := FrameOf.oneMark a (u j) (v i) (v j)
 change R h (xs.get i).i (xs.get i).x = R h (xs.get j).i (xs.get j).x
 rw [m,n]
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
