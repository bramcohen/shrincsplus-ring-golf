import Uniform2754OrdinaryHistoryProbeOrderedSets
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
open Uniform2754.HighSource.Rolling

namespace Center
local instance eqProbeOrdNewtonFinal : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : T → Finset Probe)

theorem physicalNewton (need : ∀ t,∀ q ∈ S t,required q) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (m : T → ℚ) (pos : ∀ t,0 ≤ m t)
    (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t))
    (L : ∀ t,List (Blend I p (target t))) (bound : ∀ t,Blend.reserved (L t))
    (special : ∀ t,Blend I p (target t))
    (A : List (ℚ × ℚ)) (commonRates : ∀ t,(special t :: L t).map Blend.fees=A)
    (rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2)
    (e : ℚ) (small : e≤12) (F : ℕ → ℚ)
    (exactValues : ∀ k,k≤A.length → atRate radius (fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) (S t))
        (rest (ranks t) (S t) (c t) (j t) (target t) b) i) k = F k) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (special t :: L t)
      (fun y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)) ≤
      Signed.mix (A.map (Pool.feePad e)) (Pool.positiveParts e F) 0 := by
  let f := fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) (S t))
        (rest (ranks t) (S t) (c t) (j t) (target t) b) i
  have h := physicalSets j0 v S need tot low m pos target ranks c j C L bound special A
    commonRates rates (diff f) (fun _ _ => le_rfl)
  exact h.trans (Pool.positiveBound e A rates small f F exactValues)

#print axioms physicalNewton
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
