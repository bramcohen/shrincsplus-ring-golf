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
theorem three (e : Complete f p t h xs) (hh : h≤11)
    (bad : ¬∀ b, ∃ a, Pair (p.pos a t) (step f.site b)) : 3≤xs.length := by
  by_contra few
  have z (x : Mark H) (hx : x ∈ xs) : x.i=0 := by have := levels e hh x hx;omega
  have pos : 0 < size h := size_pos h
  obtain ⟨x,hx,h1,l,_⟩ := Band.spans e 0 le_rfl pos
  obtain ⟨y,hy,h2,_,r⟩ := Band.spans e (size h-1) (by omega) (by omega)
  obtain ⟨u,a⟩ := h1
  obtain ⟨v,b⟩ := h2
  change L h x.i x.x ≤ 0 at l
  change size h-1 < R h y.i y.x at r
  have x0 : x.x=0 := by
    have := a.1
    have p := size_pos (h-x.i-1)
    unfold L at l
    by_contra ne
    have m := Int.mul_pos (show 0<2*x.x-1 by omega) p
    omega
  have y0 : y.x=size y.i := by
    have := b.2.1
    have p := size_pos (h-y.i-1)
    unfold R at r
    by_contra ne
    have m := Int.mul_le_mul_of_nonneg_right (show 2*y.x+1 ≤ 2*size y.i-1 by omega) (show 0 ≤ size (h-y.i-1) by omega)
    rw [sub_mul,one_mul,←FrameOf.depthProduct v] at m
    omega
  rw [x0,z x hx] at a
  rw [y0,z y hy] at b
  exact bad (FrameOf.bothEdges a b)
theorem selectFull (k : Fin 3) {n i : ℕ} {a : Bucket n} {r : Ticket}
    (e : fullAt i k n a r) :
    ∃ xs, Complete (firstFrame k r i) (Event.tapes k a) (i+1) (min 11 (45-i)) xs ∧
      3≤xs.length ∧ (∀ x ∈ xs, x.i+2≤xs.length) ∧
      (xs.length≤11 → Function.Injective (fun j : Fin xs.length => (xs.get j).key)) := by
  obtain ⟨xs,h⟩ := physical _ _ _ _ e.2
  exact ⟨xs,h,three h (min_le_left ..) e.1.2.2.2.1,
    levels h (min_le_left ..),distinct h (min_le_left ..)⟩
#print axioms selectFull
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
