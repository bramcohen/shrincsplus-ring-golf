import Uniform2754HighSourceRollingShortPhysical
import Uniform2754HighSourceRollingSparseBook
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
local instance eqProbeRollingShortEnd : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N I T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : T → Finset Probe)

theorem rollSparse (short : ∀ t,(S t).card≤37) (need : ∀ t,∀ q ∈ S t,required q) (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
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
      Uniform2754.HighSource.Rolling.atRate radius (fun i => ∑ t,∑ b,m t * total (C t) *
        moment j0 v (recorded (target t) (ranks t) (S t))
          (rest (ranks t) (S t) (c t) (j t) (target t) b) i) h ≤
      Uniform2754.HighSource.Rolling.limit sparseReceipt (Fintype.card N) h) :
    (∑ t,m t * ∑ x ∈ pool (C t),Blend.spin v (special t :: L t)
      (fun y => if suffix (ranks t) (c t) (j t) p (target t) x y then 1 else 0)) ≤ Uniform2754.HighSource.Rolling.ordered (prices sparseTuned) (Fintype.card N) (A.map unspent) := by
  let f := fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) (S t))
        (rest (ranks t) (S t) (c t) (j t) (target t) b) i
  have rates : ∀ a ∈ A,0 ≤ a.1 ∧ 0 ≤ a.2 := by
    intro a ha
    have u := lim a ha
    simp only [radius,unspent] at u
    exact ⟨by linarith only [u.1,u.2],u.1⟩
  have bound : ∀ t,Blend.light (L t) := by
    intro t a ha
    have u := lim (Blend.fees a) (by
      rw [← commonRates t]
      exact List.mem_map.mpr ⟨a,List.mem_cons_of_mem _ ha,rfl⟩)
    simp only [radius,unspent,Blend.fees] at u
    linarith only [u.2]
  have e := physicalSmall j0 v S short need tot low m pos target ranks c j C L bound special A commonRates rates
    (diff f) (fun _ _ => le_rfl)
  exact e.trans (Uniform2754.HighSource.Rolling.mixed A radius (by norm_num [radius])
    lim f (prices sparseTuned) (Fintype.card N)
    (fun h b => (cap h b).trans (sparsePriceTest _ _ (by omega))))
#print axioms rollSparse
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
