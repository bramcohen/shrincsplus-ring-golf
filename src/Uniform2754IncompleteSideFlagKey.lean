import Uniform2754IncompleteSideFlagPair
import Uniform2754IncompleteSideFlagJoin
import Uniform2754IncompleteSideGeometricKey
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
namespace FlagWeights
open _root_.Uniform2754.SideEval.Wide
set_option maxHeartbeats 700000
set_option maxRecDepth 24000

variable {s : Four.Spec} (R : s.Run (s.L-1)) (T : s.Run s.L)

def key (g : s.Valid) (len : 1 ≤ s.L) (len' : s.L ≤ 1024)
    (last : s.last = 2048-s.L) :
    Geometric.Key s.age s.L s.h s.cap ⟨s.price,(Four.Spec.positive g).le⟩
      ((R.total T:ℚ≥0) / 2^152) where
  positive := Four.Spec.positive g
  prices := fun y => (R.chargeAt T y.toNat:ℚ) / 2^152
  mark := pairAt R T g len len' last
  cap := by
    apply le_of_eq
    rw [R.totalEq T g]
    push_cast
    rw [Finset.sum_div]
    symm
    refine sum_bij' (fun i _ => (i:ℤ)) (fun y _ => y.toNat) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range,Four.Spec.n] at hi
      rw [mem_Icc]
      omega
    · intro y hy
      rw [mem_Icc] at hy
      rw [mem_range,Four.Spec.n]
      omega
    · intro i _
      simp
    · intro y hy
      exact Int.toNat_of_nonneg (mem_Icc.mp hy).1
    intro i _
    simp

#print axioms key
end FlagWeights
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
