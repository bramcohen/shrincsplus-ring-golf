import Uniform2754ChainRepairGapRoster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
def sides : Band Tile where
  left z := Cover.L 11 z.1 z.2
  right z := Cover.R 11 z.1 z.2
  allowed z := z.1 < 11 ∧ 0 ≤ z.2 ∧ z.2 ≤ size z.1

theorem strip {A : Type} (D : Band A) (V : Band Tile) (f : A → Tile)
    (copyL : ∀ a,D.left a=V.left (f a)) (copyR : ∀ a,D.right a=V.right (f a))
    (valid : ∀ a,D.allowed a → V.allowed (f a))
    {l r g N : ℤ} {xs : List A} (h : D.Trail g N l r xs) :
    V.Trail g N l r (xs.map f) := by
  induction h with
  | done => exact .done
  | @take l r x xs q u t ih =>
    rw [List.map_cons]
    rw [copyL] at u
    rw [copyR] at ih
    exact .take ⟨valid x q.1,(copyL x) ▸ q.2.1,(copyR x) ▸ q.2.2⟩ u ih

theorem unlabel {H : Type} {f : FrameOf} {p : Tapes H} {t : ℕ} {y g : ℤ}
    {xs ys : List (Mark H)} (q : Split f p t y g xs ys) :
    (sides.side y).Trail (g-1) y (-1) 0 (xs.map forget) ∧
    ((sides.flip 2048).side (2048-y-g)).Trail g (2048-y-g) (-1) 0 (ys.map forget) := by
  constructor
  · exact strip ((profile f p t 11).side y) (sides.side y) forget (fun _ => rfl) (fun _ => rfl)
      (fun a h => ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,h.2⟩) q.before
  exact strip (((profile f p t 11).flip 2048).side (2048-y-g)) ((sides.flip 2048).side (2048-y-g)) forget (fun _ => rfl) (fun _ => rfl)
    (fun a h => ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,h.2⟩) q.after

def Exhaustive (n : ℕ) (i : Fin 63) (T : Finset Layout) :=
  ∀ y∈starts i,∀ xs ys : List Tile,
    (sides.side y).Trail i.val y (-1) 0 xs →
    ((sides.flip 2048).side (2048-y-(i.val+1))).Trail (i.val+1) (2048-y-(i.val+1)) (-1) 0 ys →
    xs.length+ys.length ≤ n+2 → (y,xs++ys)∈T

theorem layouts {i : Fin 63} {T : Finset Layout} (all : Exhaustive n i T) (j : ℕ)
    (y : ℤ) (hy : y∈starts i) (x : Ticket) (xs : Demand n)
    (h : xs∈choices n j i k x y) : (y,xs.map SheetMass.bare)∈T := by
  obtain ⟨b,m,rfl⟩ := mem_image.mp h
  have r := (mem_filter.mp m).2
  have e := r.2.choose_spec.choose_spec
  have u := unlabel e.1
  rw [show ((i.val:ℤ)+1)-1=i.val by omega] at u
  rw [sideLists,dif_pos r,List.map_append]
  exact all y hy _ _ u.1 u.2 (by simp only [List.length_map];exact e.2.1)
#print axioms layouts
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

