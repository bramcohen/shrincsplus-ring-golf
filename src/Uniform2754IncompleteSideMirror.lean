import Uniform2754IncompleteRateMirror
import Uniform2754IncompletePrefixUnitTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

theorem reflectedMem {u : Spot} (mem : u ∈ slotsHere 1 11) :
    reflectSpot u ∈ slotsHere 1 11 := by
  simp only [slotsMem,one_mul,reflectSpot] at mem ⊢
  omega

theorem reflectedLeft (u : Spot) (age : u.1 < 11) :
    intervals.left (reflectSpot u) = 2048 - intervals.right u := by
  have eq : size u.1 * size (11-u.1-1) = 1024 := by
    rw [size,size,←pow_add,show u.1+(11-u.1-1) = 10 by omega]
    norm_num
  have e : (2*(size u.1-u.2)-1)*size (11-u.1-1) =
      2048 - (2*u.2+1)*size (11-u.1-1) := by linear_combination 2*eq
  simp only [intervals,Cover.L,Cover.R,reflectSpot,e,show size 11 = 2048 by rfl]
  omega

theorem reflectedRight (u : Spot) (age : u.1 < 11) :
    intervals.right (reflectSpot u) = 2048 - intervals.left u := by
  have e := reflectedLeft (reflectSpot u) age
  rw [reflect_twice] at e
  omega

theorem reflectedBasic (p : ℚ) (u : Spot) : basic p (reflectSpot u) = basic p u := by
  have fee : GapEdges.aliasFee (reflectSpot u) = GapEdges.aliasFee u := by
    by_cases h : u.1 = 10
    · have e : GapEdges.dist (size u.1-u.2) = GapEdges.dist u.2 := by
        rw [h,show size 10 = 1024 by rfl]
        unfold GapEdges.dist
        omega
      simp only [GapEdges.aliasFee,GapEdges.raw,reflectSpot,e]
    simp [GapEdges.aliasFee,GapEdges.raw,reflectSpot,h]
  have source : GapEdges.sourcePrice (reflectSpot u) = GapEdges.sourcePrice u := by
    have e : (size u.1-u.2 = 0 ∨ size u.1-u.2 = size u.1) ↔
        u.2 = 0 ∨ u.2 = size u.1 := by omega
    simp only [GapEdges.sourcePrice,reflectSpot,e,GapEdges.charge]
  rw [basic,basic,fee,source]

#print axioms reflectedRight
#print axioms reflectedBasic
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
