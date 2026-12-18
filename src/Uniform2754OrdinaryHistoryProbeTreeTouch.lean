import Uniform2754OrdinaryHistoryProbeTreeBans
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree
def address : Boundary → Bool → List Bool
  | .joint d,b => b :: List.replicate (d+1) (!b)
  | .inside s e,b => s :: address e b

def touched (e : Boundary) (X : SetOfPaths) := ∃ b t,address e b ++ t ∈ X

theorem rootTouched (x y : Leaves) (d : ℕ) :
    touched (.joint d) (paths (.node x y)) ↔ d < overlap (wire x) (wire y) := by
  rw [overlap,lt_max_iff]
  change _ ↔ d < reach x true ∨ d < reach y false
  rw [reaches,reaches]
  simp [touched,address,paths,memExtend,side,Bool.exists_bool]

theorem downTouched (x y : Leaves) (s : Bool) (e : Boundary) :
    touched (.inside s e) (paths (.node x y)) ↔ touched e (paths (if s then y else x)) := by
  cases s <;> simp [touched,address,paths,memExtend]

theorem touches (x : Leaves) (e : Boundary) :
    e ∈ banned x ↔ touched e (paths x) := by
  induction x generalizing e with
  | leaf b =>
    cases e <;> cases b <;> simp [touched,address,paths,banned]
  | node x y ix iy =>
    cases e with
    | joint d => rw [rootTouched];simp [banned,merged]
    | inside b e =>
      rw [downTouched]
      cases b <;> simp [banned,merged,ix,iy]
#print axioms touches
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
