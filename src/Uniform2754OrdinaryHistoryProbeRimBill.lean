import Uniform2754OrdinaryHistoryProbeRimDepart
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

def billed (v : J → ℚ) (ranks : Ranks J) (S : Finset Probe)
    (w : Path) (t : ℕ) (U : Span) (Q : Finset Probe) (u : StampKey w) :=
  if flagged U (w.site t) (stamp u-t) (pt u) then 1 else Center.occupancy v S w ranks Q u

theorem billEq (tot : ∑ j,v j=1) (h : reached R w t U) (old : past S R t)
    (Q : Finset Probe) (hu : u ∈ activeAt w t) :
    billed v ranks S w t U Q u = Center.occupancy v S w ranks (R ∪ Q) u := by
  obtain ⟨g,i,k,e⟩ := liveMark.mp hu
  have z := stampLimit u
  have a := h (stamp u-t) (by omega) i k
  rw [Nat.add_sub_of_le g,←e] at a
  rw [billed,priced v ranks tot old g]
  change _ = if stopped _ _ (stamp u) (pt u) then (1:ℚ) else _
  rw [a]

theorem middle (tot : ∑ j,v j=1) (w : Path) (lo : 36 ≤ t) (hi : t<44)
    (old : past S R t) (hx : X ∈ Seam.Tree.all (45-t))
    (ok : Seam.Tree.family t (Seam.Tree.paths X) ⊆ S)
    (later : ∀ q ∈ Q,future (t+1) q) :
    (∑ u ∈ Seam.Tree.sitesOf w lo,Center.occupancy v S w ranks
      (R ∪ Seam.Tree.family t (Seam.Tree.paths X) ∪ Q) u) = (blocked X:ℚ) := by
  refine Eq.trans ?_ (used v ranks tot w lo hi hx (fun _ h => ok (mem_image_of_mem _ h)))
  apply sum_congr rfl
  intro u hu
  refine isolate v ranks w lo hi _ _ ?_ u hu
  intro ys
  have a : Probe.later t ys ∉ R := by
    intro k
    obtain ⟨_,_,d,_,g,e⟩ := old _ k
    exact g.ne (Probe.later.inj e).1.symm
  have b : Probe.later t ys ∉ Q := fun h => Nat.not_succ_le_self t (later _ h)
  simp only [mem_union,a,b,false_or,or_false]
#print axioms middle
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
