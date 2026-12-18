import Uniform2754ChainRepairGapTrailPot
import Uniform2754ChainRepairGapSweep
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
namespace Walk
variable {i : Fin 63} {j : ℕ} {J : Type} (F : Roster n k j i J)
def front (y : ℤ) := sides.side y
def back (y g : ℤ) := (sides.flip 2048).side (2048-y-g)

theorem within {a : Tile} (h : sides.allowed a) : sides.left a ≤ sides.right a := by
  rcases a with ⟨u,v⟩
  simp only [sides] at h ⊢
  obtain ⟨hu,hv,m⟩ := h
  interval_cases u <;> norm_num [Cover.L,Cover.R,size] at * <;> omega

theorem clean {xs ys : List Tile} {y g : ℤ} (hg : 0<g)
    (hl : (front y).Trail (g-1) y (-1) 0 xs)
    (hr : (back y g).Trail g (2048-y-g) (-1) 0 ys) :
    (xs++ys).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(Band.Trail.unique _ hl).of_map _,(Band.Trail.unique _ hr).of_map _,?_⟩
  intro a ma b mb eq;subst b
  have e := (Band.Trail.after _ hl _ ma).1
  have l := (Band.Trail.after _ hr _ mb).1
  have p := within e.1
  have q : sides.right a ≤ y := e.2
  have r : 2048-sides.left a ≤ 2048-y-g := l.2
  omega

def base (D o x : ℚ) (V : ℕ → ℚ) :=
  Extra.base o (Grouped.supplement (geom F (0,[])) D x V) (slotsHere F.w.width F.w.depth)
def fee (D o x : ℚ) (V : ℕ → ℚ) (y : ℤ) (a : Tile) :=
  (GapEdges.aliasFee a + o * GapEdges.edge a) *
    Extra.bonus o (Grouped.supplement (geom F (0,[])) D x V) (SheetMass.slotRate (y+F.w.offset))
      (slotsHere F.w.width F.w.depth) a

theorem chain (D o x : ℚ) (V : ℕ → ℚ) (y : ℤ) (xs : List Tile) (h : xs.Nodup) :
    Grouped.markers (geom F (y,xs)) o * Grouped.upper (geom F (y,xs)) D o x V =
      base F D o x V * charge (fee F D o x V y) xs := by
  unfold Grouped.markers Grouped.upper base charge Grouped.supplement
  induction xs with
  | nil => simp [geom,Extra.bumps]
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    specialize ih h.2
    simp only [geom,List.toFinset_cons,prod_insert (by simpa using h.1 : a∉xs.toFinset),
      Extra.bumps,List.map_cons,List.prod_cons] at ih ⊢
    unfold fee Grouped.supplement at ih ⊢
    simp only [geom] at ih ⊢
    rw [←mul_assoc _ _ (List.prod _),mul_right_comm _ _ (List.prod _),←ih]
    ring
#print axioms chain
end Walk
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

