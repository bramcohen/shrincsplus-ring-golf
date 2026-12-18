import Uniform2754HighSourceRollingShortEnd
import Uniform2754HighSourceRollingMenu
import Uniform2754OrdinaryHistoryProbeRimAverage
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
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
local instance eqProbeRollingRim : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ)

include j0 in
theorem rollRim (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t)))
    (special : ∀ t,Blend I p (target t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (size : Fintype.card N + A.length ≤ 78)
    (lim : Uniform2754.HighSource.Rolling.ceiling radius A)
    (cap : ∀ h, h ≤ A.length →
      (∑ t,m t * total (C t) * Rim.paired (target t) (Tree.twoMenu (target t))
        (Rim.rateValue v (ranks t) (c t) (j t) radius (target t) h)) ≤
      Uniform2754.HighSource.Rolling.limit sparseReceipt (Fintype.card N) h) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (special t :: L t)
      (fun y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)) ≤ Uniform2754.HighSource.Rolling.ordered (prices sparseTuned) (Fintype.card N) (A.map unspent) := by
  have need := fun t => Tree.twoNeed (target t)
  apply rollSparse j0 v (fun t => Tree.twoMenu (target t))
    (fun t => Tree.twoShort (target t)) need tot low m pos target ranks c j C L special A commonRates size lim
  intro h b
  have eq := Rim.rateEq v j0 tot radius m target ranks c j
    (fun t => Tree.twoMenu (target t)) need C h
  exact eq.le.trans (cap h b)
#print axioms rollRim
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
