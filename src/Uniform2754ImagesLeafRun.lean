import Uniform2754ImagesLeafCache
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (merkleNodeOf)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5500
set_option exponentiation.threshold 600
theorem inPrefix {n t : ℕ} (k : Fin n) (b : k ∈ (List.finRange n).take t) : k.val < t :=
  beforeIndex b
variable (h : Table) (w : Width) (p : Position) (o : Fin 64) (x : Base × Base)

def leafRun (t : ℕ) :=
  let a := extensions (HSize w) t
  let l := halfCache h w p (sub o 0) x.1 ((a+1)/2)
  let r := halfCache h w p (sub o 1) x.2 (a/2)
  ((List.finRange (rootCount w)).take t).map fun k =>
    merkleNodeOf (finish h p o (fetch l (rootTickets w k).1) (fetch r (rootTickets w k).2))

theorem leafExact (t : ℕ) :
    leafRun h w p o x t = (labels (actualRoot h w p o x)).take t := by
  dsimp only [leafRun,labels]
  rw [←List.map_take]
  apply List.map_congr_left
  intro k b
  obtain ⟨l,r⟩ := sideBefore w t k (inPrefix k b)
  rw [halfHit _ _ _ _ _ _ _ l,halfHit _ _ _ _ _ _ _ r]
  rfl
#print axioms leafExact
end
end Uniform2754.Calls.Wire.Opening
