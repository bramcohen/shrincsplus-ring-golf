import Uniform2754OrdinaryHistoryProbePoolEnumerate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance avgProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {r : Routing J} {d : Targets J}

def scale (n : ℕ) := 1/((32400:ℚ)^2*1020*256^n)

theorem pooledTarget (a : Aligned d v r) (tot : ∑ j,v j=1) (n h : ℕ) (size : n+h≤78) :
    RimArithmetic.transfer n h =
    ∑ y∈Tree.words 4,∑z∈Tree.words 4,∑ c : Col,∑j : UnitRank,∑i : UnitRank,
      scale n * Rim.paired (d.last y z c) (twoMenu (d.last y z c))
        (Rim.meanRate v (r y z c i j) (1/256) (d.last y z c) n h) := by
  rw [d.exact n h size,Family.power,enumerate]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [Rim.atRadius v _ tot,joined,bitsStack ((a.front y hy z hz c).trans (d.early y hy).symm),
    bitsStack ((a.back y hy z hz c).trans (d.late y z hz).symm)]
  simp only [mul_sum]
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro E _
  apply sum_congr rfl
  intro B hb
  have u := actual a hy hz D E c hb i j
  rw [fullWeight,←u.1,←u.2,Rim.numerator,scale,div_pow]
  ring

#print axioms pooledTarget
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
