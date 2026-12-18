import Uniform2754OrdinaryHistoryProbeCenterDiff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N : Type} [Fintype N] [DecidableEq N]
  (r : Ranks J) (S : Finset Probe) (c : N → PhysicalRanks.Column) (j : N → J)
def silentWords (w : Path) (U : Finset Probe) (i : N) :=
  (univ : Finset Word).filter fun b => ∀ q ∈ U,q ∉ bright r S w b (c i) (j i)

theorem wordCount (w : Path) (U : Finset Probe) :
    (univ.filter fun b => ∀ q ∈ U,q ∉
      (univ.biUnion fun i => bright r S w (b i) (c i) (j i))) =
      Fintype.piFinset (silentWords r S c j w U) := by
  ext b
  simp only [mem_filter,mem_univ,true_and,mem_biUnion,Fintype.mem_piFinset,silentWords]
  grind

theorem centerSweep (w : Path) (fee : Finset Probe → ℚ) :
    (∑ b,∑ U ∈ (rest r S c j w b).powerset,fee U) =
      ∑ U ∈ S.powerset,(∏ i,((silentWords r S c j w U i).card:ℚ)) * fee U := by
  simp_rw [rest,Signed.restrictSet,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [←sum_filter,wordCount,sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod]
#print axioms centerSweep
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
