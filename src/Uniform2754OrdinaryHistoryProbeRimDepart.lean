import Uniform2754OrdinaryHistoryProbeRimExit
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

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

theorem departFee (tot : ∑ j,v j=1) (lo : 36 ≤ t) (hi : t<44)
    (h : reached R w t U) (old : past S R t)
    (hx : X ∈ Seam.Tree.all (45-t)) (ok : Seam.Tree.family t (Seam.Tree.paths X) ⊆ S)
    (later : ∀ q ∈ Q,future (t+1) q)
    (hu : u ∈ exitAt w t) :
    Center.occupancy v S w ranks ((R ∪ Seam.Tree.family t (Seam.Tree.paths X)) ∪ Q) u =
      if stamp u-(t+1)<lost U (w.dir t) X then 1 else 0 := by
  obtain ⟨m,e⟩ := leavesMark.mp hu
  have k := stampLimit u
  have notin : ¬insideFrame w (t+1) (stamp u) (pt u) := fun g =>
    (disjoint_left.mp (disjointNext lo)) (liveMark.mpr ⟨m,g⟩) (mem_union_right _ hu)
  rw [priced v ranks tot (pastAdd old lo hi hx ok) m,
    outsideFee v ranks (by omega : t+1 ≤ 44) m later notin]
  have z : stopped (R ∪ Seam.Tree.family t (Seam.Tree.paths X)) w (stamp u) (pt u) ↔
      stamp u-(t+1)<lost U (w.dir t) X := by
    let d := stamp u-(t+1)
    have l : t+1+d=stamp u := by dsimp [d];omega
    have a := h (d+1) (by omega) (offset d (!(w.dir t))+offset d (!(w.dir t)))
      (by have := smallOffset d (!(w.dir t));rw [pow_succ];omega)
    rw [show t+(d+1)=t+1+d by omega,←above] at a
    rw [e]
    change stopped _ _ _ (departure w t d) ↔ d<_
    conv => lhs;arg 3;rw [←l]
    rw [addTree]
    unfold departure Sibling
    rw [a]
    exact loseStep U X _ _ (by omega) (fun ys hy => by
      rw [(memWords _ _).mp (Seam.Tree.selected hx hy)];omega)
  change (if stopped _ _ (stamp u) (pt u) then (1:ℚ) else 0)=_
  rw [z]
  split_ifs <;> rfl
#print axioms departFee
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
