import Uniform2754OrdinaryHistoryProbeCenterSweep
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

variable [Fintype J] [DecidableEq J] (j0 : J) (v : J → ℚ) (S : Finset Probe)

def occupancy (w : Path) (r : Ranks J) (U : Finset Probe) (s : ↥(entire w)) :=
  ∑ a : Pattern s.val,∑ j,if ∀ q ∈ U,q ∉ recorded w r S (some ⟨s,a⟩,j) then 0
    else v j / (2^(8-s.val.1.val) * 1020)

theorem marginEq (tot : ∑ j,v j=1) (w : Path) (r : Ranks J) (U : Finset Probe) :
    margin j0 v S w r U = 12 - ∑ s,occupancy v S w r U s := by
  have one : ∑ x,homogeneous j0 v w x=1 :=
    (Signed.tagSum none j0 v tot _).trans (modelMass _ _)
  let p := homogeneous j0 v w
  let ok := fun x => ∀ q ∈ U,q ∉ recorded w r S x
  have eq : margin j0 v S w r U = 12 - ∑ x,if ok x then 0 else 2048*p x := by
    have h : Signed.avoid (recorded w r S) p U + ∑ x,(if ok x then 0 else p x) = 1 := by
      rw [Signed.avoid,←sum_add_distrib,←one]
      exact sum_congr rfl fun x _ => by dsimp only [ok,p];split <;> ring
    have e : (∑ x,if ok x then 0 else 2048*p x) = 2048 * ∑ x,if ok x then 0 else p x := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by split <;> ring
    rw [e]
    change -2036 + 2048 * Signed.avoid (recorded w r S) p U = _
    linarith
  have dark (j : J) : recorded w r S (none,j) = ∅ :=
    subset_empty.mp ((recordsIn w r S none j).trans (scope (recordsFit w S)).dark.le)
  rw [eq,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_sigma]
  have zero : (∑ j,if ok (none,j) then 0 else 2048*p (none,j)) = 0 := by
    simp [ok,dark]
  rw [zero,zero_add]
  congr 1
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  dsimp only [ok]
  split
  · rfl
  simp [p,homogeneous,Signed.tag,Signed.conditional,model]
  ring
#print axioms marginEq
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
