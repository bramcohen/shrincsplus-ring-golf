import Uniform2754ChainOrderedProofMarker
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

def rest (k : Fin 3) (n j : ℕ) (g : List Tile) (r : Ticket) :=
  if h : g.length ≤ n then
    avg (fun X => probability (continueCost k r j g h X)) / probability (markers k r j g)
  else 0

theorem rawMass {g : List Tile} {n : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)
    (h : g.length ≤ n) :
    avg (fun X => probability (continueCost k r j g h X)) ≤ probability (markers k r j g) := by
  unfold probability
  apply avgMono
  intro X
  rw [←avgConst (A:=Bucket (n-g.length)) (Masks.ind (markers k r j g X))]
  apply avgMono
  intro Y
  unfold Masks.ind
  by_cases a : continueCost k r j g h X Y
  · rw [if_pos a,if_pos a.2.1]
  rw [if_neg a]
  split <;> norm_num

theorem massNN {g : List Tile} {n : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)
    (h : g.length ≤ n) :
    0 ≤ avg (fun X => probability (continueCost k r j g h X)) := by
  unfold avg
  exact div_nonneg (sum_nonneg fun _ _ => probNN _) (Nat.cast_nonneg _)

theorem restNN (k : Fin 3) (n j : ℕ) (g : List Tile) (r : Ticket) :
    0 ≤ rest k n j g r := by
  unfold rest
  split
  · exact div_nonneg (massNN ..) (probNN _)
  exact le_rfl

theorem drawFactor (k : Fin 3) (n j : ℕ) (g : List Tile) (r : Ticket) :
    drawPrice k n j g r =
    (n.descFactorial g.length:ℚ) * probability (markers k r j g) * rest k n j g r := by
  unfold drawPrice rest
  split
  next h =>
    by_cases z : probability (markers k r j g) = 0
    · have e := le_antisymm ((rawMass k r j h).trans_eq z) (massNN ..)
      rw [e,z];ring
    rw [mul_assoc,mul_div_cancel₀ _ z]
  rw [mul_zero]

def charge (n : ℕ) (g : List Tile) :=
  (n.descFactorial g.length:ℚ) * (1/2048:ℚ)^g.length

theorem drawBound {j n : ℕ} {k : Fin 3} {m : Fin 9} {g : List Tile} (lo : 32 ≤ j)
    (a : g ∈ filtered k n j m) (r : Ticket) :
    drawPrice k n j g r ≤ charge n g * rest k n j g r := by
  rw [drawFactor,charge]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (markerMass a lo r) (Nat.cast_nonneg _)) (restNN ..)
#print axioms drawBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
