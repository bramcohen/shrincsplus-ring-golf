import Uniform2754HighSourceRollingHomogeneous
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
local instance eqProbeRollingEndpoint : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : Finset Probe)

theorem rollVertex (need : ∀ q ∈ S,required q) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (T0 : Uniform2754.HighSource.Rolling.Table) (r : ℚ) (hr : 0<r)
    (limit : Uniform2754.HighSource.Rolling.ceiling r A)
    (cap : ∀ h, h ≤ A.length →
      Uniform2754.HighSource.Rolling.atRate r (fun i => ∑ t,∑ b,m t * total (C t) *
        moment j0 v (recorded (target t) (ranks t) S)
          (rest (ranks t) S (c t) (j t) (target t) b) i) h ≤
      Uniform2754.HighSource.Rolling.charge r
        (fun i => i.factorial*T0 (Uniform2754.HighSource.Rolling.terminal (Fintype.card N) i)) h) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (special t :: L t)
      (fun y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)) ≤ Uniform2754.HighSource.Rolling.ordered T0 (Fintype.card N) (A.map unspent) := by
  let f := fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) S)
        (rest (ranks t) S (c t) (j t) (target t) b) i
  have e := physical j0 v S need tot low m pos target ranks c j C L bound special A commonRates rates
    (diff f) (fun _ _ => le_rfl)
  exact e.trans (Uniform2754.HighSource.Rolling.mixed A r hr limit f T0 (Fintype.card N) cap)
#print axioms rollVertex
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
