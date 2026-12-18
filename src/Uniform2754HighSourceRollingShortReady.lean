import Uniform2754HighSourceRollingSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Blend
local instance eqProbeRollingShortReady : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X I : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
variable (r : Ranks J) (S : Finset Probe)
def light (L : List (Blend I p w)) := ∀ a ∈ L, 256*a.b ≤ a.M
theorem readySmall {hit : Report (entire w) → Finset Probe} {fire : Leaf w J → Finset Probe}
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (ok : Fits w hit) (sub : ∀ x j,fire (x,j) ⊆ hit x)
    (suff : ∀ a : Blend I p w,256*a.b ≤ a.M → ∀ n,
      Signed.Good hit none n (table (entire w) 1033 a.M a.b))
    (L : List (Blend I p w)) (bound : light L) :
    Signed.Ready fire (none,j0) 1 (L.map (price j0 v)) := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    rw [List.map_cons,Signed.Ready,List.length_map]
    have h := bound a List.mem_cons_self
    have tail : light L := fun x hx => bound x (List.mem_cons_of_mem a hx)
    exact ⟨Signed.Good.tagged hit none j0 v tot low (suff a h _) (scope ok).dark sub,ih tail⟩

#print axioms readySmall
end Blend
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
