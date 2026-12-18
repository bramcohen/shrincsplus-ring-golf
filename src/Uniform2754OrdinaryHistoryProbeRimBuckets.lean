import Uniform2754OrdinaryHistoryProbeRimCut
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

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}



def sumBy {A : Type} [DecidableEq A] (S : Finset Probe) (f : Finset Probe → A) (g : A → ℚ) :=
  ∑ a ∈ S.powerset.image f,
    (∑ d ∈ S.powerset with f d = a,(-1:ℚ)^d.card) * g a

theorem bucket {A : Type} [DecidableEq A] (S : Finset Probe) (f : Finset Probe → A) (g : A → ℚ) :
    (∑ d ∈ S.powerset,(-1:ℚ)^d.card * g (f d)) = sumBy S f g := by
  rw [←sum_fiberwise_of_maps_to (show ∀ x ∈ S.powerset,f x ∈ S.powerset.image f from
      fun x h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro e _
  rw [sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [(mem_filter.mp hd).2]

local instance : DecidableEq Message := Classical.typeDecidableEq Message

def paired (w : Path) (S : Finset Probe) (g : Key → ℚ) :=
  sumBy (before S 40) (half w 36 (fun _ => 0)) fun a =>
    sumBy (after S 40) (fun Z => (half w 40 a.last Z,final Z)) fun e =>
      g (join a e.1,e.2)

theorem pairs (w : Path) (S : Finset Probe) (g : Key → ℚ) :
    (∑ d ∈ S.powerset,(-1:ℚ)^d.card * g (ticket w d)) = paired w S g := by
  have h := parts _ _ (partition S 40).2 (fun d => g (ticket w d))
  rw [(partition S 40).1] at h
  rw [h,paired,←bucket]
  apply sum_congr rfl
  intro Y hY
  rw [←bucket]
  congr 1
  apply sum_congr rfl
  intro Z hZ
  rw [cut w (mem_powerset.mp hY) (mem_powerset.mp hZ)]
  rfl

#print axioms pairs
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
