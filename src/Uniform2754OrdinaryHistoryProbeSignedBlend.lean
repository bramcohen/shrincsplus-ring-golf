import Uniform2754OrdinaryHistoryProbeSignedMerge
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

structure Blend {X : Type} (I : Type) (p : X → Path) (w : Path) where
  choices : Finset I
  pay : I → ℚ
  low : ∀ i ∈ choices,0 ≤ pay i
  row : I → Account p w

namespace Blend
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X I : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)

def source (a : Blend I p w) : Leaf w J → ℚ :=
  Signed.merge a.choices a.pay (fun i => (a.row i).source j0 v)
def M (a : Blend I p w) : ℚ := ∑ i ∈ a.choices,a.pay i * (a.row i).M
def b (a : Blend I p w) : ℚ := ∑ i ∈ a.choices,a.pay i * (a.row i).A true
def price (a : Blend I p w) : Leaf w J → ℚ :=
  Signed.tag none j0 v (table (entire w) 1033 a.M a.b)
def fees (a : Blend I p w) : ℚ × ℚ := (a.M-12*a.b,a.b)

theorem positive (a : Blend I p w) : 0 ≤ a.b :=
  sum_nonneg fun i hi => mul_nonneg (a.low i hi) ((a.row i).law.base.low true)

theorem adjustPrice (a : Blend I p w) :
    a.price j0 v = Signed.adjust (none,j0) (delta j0 v w) (fees a) := by
  funext x
  rcases x with ⟨_|x,j⟩
  · by_cases e : j=j0
    · subst j
      simp only [price,Signed.tag,table,Signed.signed,model,Signed.conditional,
        Signed.adjust,delta,homogeneous,fees,if_true]
      ring
    simp [price,Signed.tag,table,Signed.signed,model,Signed.conditional,
      Signed.adjust,delta,homogeneous,fees,e]
  simp [price,Signed.tag,table,Signed.signed,model,Signed.conditional,
    Signed.adjust,delta,homogeneous,fees]
  ring


theorem priceEq (a : Blend I p w) :
    price j0 v a = Signed.merge a.choices a.pay (fun i => (a.row i).price j0 v) := by
  simp_rw [Seam.adjustPrice j0 v,adjustPrice j0 v]
  rw [Signed.mergeAdjust]
  congr 1
  refine Prod.ext ?_ rfl
  simp only [fees,weights,M,b,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem lift (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j) (a : Blend I p w) :
    Signed.Lift (none,j0) (a.source j0 v) (a.price j0 v) := by
  rw [priceEq]
  exact Signed.mergeLift (none,j0) a.choices a.pay a.low
    (fun i _ => (a.row i).lift j0 v tot low)
#print axioms lift
end Blend
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
