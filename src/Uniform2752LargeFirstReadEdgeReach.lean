import Uniform2752LargeFirstReadBoardEdges
import Uniform2752LargeSweepIncoming
import Uniform2752InteriorBandPhysicalColumn

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

def destination (w : Path) (j : ℕ) (v : Interval) : ℤ :=
  Geometry.orient (frame w j).reverse (frame w j).site.val v.src (v.start-j-1) % 2049

theorem fiber_reaches {x n y : ℕ} (hit : (Reentry.fiber x n y).Nonempty) :
    Geometry.reaches x n y := by
  obtain ⟨a,ha⟩ := hit
  have eq := (mem_filter.mp ha).2
  change endpoint x n a = y at eq
  subst y
  refine ⟨encode n a,by positivity,?_,?_⟩
  · unfold Geometry.size
    exact_mod_cast small n a
  simp only [Geometry.same,Geometry.size,endpoint,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,Int.natCast_emod,Int.emod_emod,mul_comm]

theorem first_delta (w : Path) (j : ℕ) (v : Interval) (i x : ℕ)
    (nz : firstEdge w j v i x ≠ 0) :
    (leg (markerPoint w j i x) v).delta ≠ 0 ∧
      firstEdge w j v i x ≤ (leg (markerPoint w j i x) v).delta := by
  unfold firstEdge pointEdge at *
  split at nz
  · exact (nz rfl).elim
  rename_i no
  rw [if_neg no]
  exact ⟨fun h => nz (by rw [h,zero_div]),
    div_le_self (Leg.nonneg _) (one_le_pow₀ (by norm_num))⟩

#print axioms fiber_reaches
#print axioms first_delta
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
