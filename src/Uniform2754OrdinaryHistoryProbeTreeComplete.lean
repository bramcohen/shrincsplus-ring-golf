import Uniform2754OrdinaryHistoryProbeTreeFull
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

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

def contracted (j0 : J) (v : J → ℚ) (ranks : Ranks J) (w : Path)
    (c : N → PhysicalRanks.Column) (j : N → J) (r : ℕ) :=
  ∑ R ∈ guardSet.powerset,(-1:ℚ)^R.card *
    reduce r (charge j0 v ranks full w c j r) slots R 0

theorem complete (tot : ∑ i,v i=1) (w : Path) (r : ℕ) :
    Center.sweep j0 v full w ranks c j r = contracted j0 v ranks w c j r := by
  let K := charge j0 v ranks full w c j r
  have h : Center.sweep j0 v full w ranks c j r =
      ∑ U ∈ full.powerset,(-1:ℚ)^U.card * K U 0 := by
    apply sum_congr rfl
    intro U _
    simp only [K,charge,survive,add_zero]
    ring
  rw [h,show full.powerset=(guardSet ∪ group slots).powerset from rfl,
    parts _ _ noOverlap]
  apply sum_congr rfl
  intro R hR
  have k : ∀ u ∈ slots,∀ ys,Probe.later u ys ∉ R := by
    intro u _ ys hy
    have e := mem_powerset.mp hR hy
    simp [guardSet] at e
  exact congrArg (fun z => (-1:ℚ)^R.card * z)
    (reduceAll v ranks c j R j0 tot w r slots (by decide +kernel) fullSlots k 0).symm
#print axioms complete
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
