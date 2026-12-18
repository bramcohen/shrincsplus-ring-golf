import Alias29PinLast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover Paired _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2100000
set_option maxRecDepth 16500
variable {H : Type} {a : H → Path} {w : Path} {i : Fin 8} {xs : List (Mark H)}
def lastHalf (a : H → Path) (w : Path) (i : Fin 8) :=
  half (frame w (36+i.val)) (paths a) (36+i.val+1) (8-i.val)
theorem lastMark (e : lastHalf a w i xs) {m : Mark H} (u : m ∈ xs) :
    outerAt (a m.key) w 36 i.val := by
  obtain ⟨l,p,b⟩ := halfSmall e u
  have := size_pos m.i
  exact ⟨m.i,by omega,by omega,m.x,by omega,p⟩
theorem lastInj (e : lastHalf a w i xs) :
    Function.Injective (fun j : Fin xs.length => (xs.get j).key) := by
  intro j k eq
  obtain ⟨l,p,_⟩ := halfSmall e (List.get_mem xs j)
  obtain ⟨r,q,_⟩ := halfSmall e (List.get_mem xs k)
  change (xs.get j).key=(xs.get k).key at eq
  rw [eq] at p
  obtain ⟨u,v⟩ := FrameOf.oneMark p q (by omega) (by omega)
  apply Band.injectLeft e
  simp only [Band.clip,profile,u,v]
theorem lastSeparate {k : Fin 8} {ys : List (Mark H)} (e : lastHalf a w i xs)
    (g : lastHalf a w k ys) (l : i ≠ k) {b c : Mark H} (u : b ∈ xs) (v : c ∈ ys) :
    b.key ≠ c.key := by
  intro eq
  have p := lastMark e u
  have q := lastMark g v
  rw [eq] at p
  rcases lt_or_gt_of_ne (show i.val ≠ k.val from fun h => l (Fin.ext h)) with t|t
  · exact separate p q t
  exact separate q p t
theorem lastCover {r : Ranks H} (e : Joined (paths a) (45-(36+i.val)) (36+i.val+1) (Sibling w (36+i.val)) ∨
      covered w a r (36+i.val)) (m : ¬covered w a r (36+i.val)) :
    ∃ xs, lastHalf a w i xs := by
  have j := e.resolve_right m
  rw [show 45-(36+i.val)=8-i.val+1 by omega] at j
  exact halfExists (f:=frame w (36+i.val)) j (fun h => m (Or.inl h))
#print axioms lastCover
#print axioms lastInj
#print axioms lastSeparate
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
