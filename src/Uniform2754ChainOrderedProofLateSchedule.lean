import Uniform2754ChainOrderedProofCondition
import Uniform2754ChainOrderedProofLateSlice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

/-- A template fixes how many bits of the target are retained.
The two smallest classes use a separate price for each bit string.
Larger classes share one upper bound across the whole class. -/
structure LateSchedule where
  depth : List Tile → ℕ
  price : (g : List Tile) → Bits (depth g) → ℚ
  ceiling : ℚ
  nonneg : ∀ g b, 0 ≤ price g b
  ceiling_nn : 0 ≤ ceiling

namespace LateSchedule
variable (L : LateSchedule)

def fee (m : Fin 9) (g : List Tile) : ℚ :=
  if m.val < 2 then avg (L.price g) else L.ceiling

theorem fee_nn (m : Fin 9) (g : List Tile) : 0 ≤ L.fee m g := by
  unfold fee
  split
  · exact div_nonneg (sum_nonneg fun b _ => L.nonneg g b) (Nat.cast_nonneg _)
  · exact L.ceiling_nn

def fitsRest (k : Fin 3) (n j : ℕ) (m : Fin 9) : Prop :=
  ∀ g ∈ filtered k n j m,
    if m.val < 2 then
      j+1+L.depth g ≤ 46 ∧
      byWindow k (j+1) (L.depth g) (rest k n j g) (L.price g)
    else avg (rest k n j g) ≤ L.ceiling

theorem rest_bound (h : L.fitsRest k n j m) (hg : g ∈ filtered k n j m) :
    avg (rest k n j g) ≤ L.fee m g := by
  have a := h g hg
  unfold fee
  split
  · rename_i small
    rw [if_pos small] at a
    exact window_bound a.1 a.2
  · rename_i large
    rw [if_neg large] at a
    exact a

#print axioms rest_bound
end LateSchedule
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
