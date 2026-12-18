import Uniform2754OrdinaryHistoryProbeRimBill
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

def panel (v : J → ℚ) (ranks : Ranks J) (S : Finset Probe)
    (w : Path) (t : ℕ) (U : Span) (Q : Finset Probe) :=
  ∑ u ∈ activeAt w t,billed v ranks S w t U Q u

def pairBill (v : J → ℚ) (ranks : Ranks J) (S : Finset Probe)
    (w : Path) (t : ℕ) (U : Span) (Q : Finset Probe) :=
  ∑ u ∈ primaryAt w t,billed v ranks S w t U Q u

theorem panelEq (tot : ∑ j,v j=1) (h : reached R w t U) (old : past S R t)
    (Q : Finset Probe) :
    panel v ranks S w t U Q =
    ∑ u ∈ activeAt w t,Center.occupancy v S w ranks (R ∪ Q) u :=
  sum_congr rfl fun _ hu => billEq v ranks tot h old Q hu

theorem update (tot : ∑ j,v j=1) (lo : 36 ≤ t) (hi : t<44)
    (h : reached R w t U) (old : past S R t)
    (bound : ∀ b,U b ≤ 46-t)
    (hx : X ∈ Seam.Tree.all (45-t)) (ok : Seam.Tree.family t (Seam.Tree.paths X) ⊆ S)
    (later : ∀ q ∈ Q,future (t+1) q) :
    panel v ranks S w t U (Seam.Tree.family t (Seam.Tree.paths X) ∪ Q) =
      pairBill v ranks S w t U (Seam.Tree.family t (Seam.Tree.paths X) ∪ Q) +
      (panel v ranks S w (t+1) (updateSpan U (w.dir t) X) Q +
        ((blocked X:ℚ)+lost U (w.dir t) X)) := by
  rw [panelEq v ranks tot h old,panelEq v ranks tot (carry lo h hx) (pastAdd old lo hi hx ok),
    ←union_assoc,splitSum lo,middle v ranks tot w lo hi old hx ok later]
  have k : lost U (w.dir t) X ≤ 45-t :=
    lostBound U X _ ((bound _).trans (by omega))
      (fun ys hy => (memWords _ _).mp (Seam.Tree.selected hx hy))
  rw [sumExit lo _ _ k (fun u hu => departFee v ranks tot lo hi h old hx ok later hu)]
  apply congrArg (fun z : ℚ => z + _)
  rw [union_assoc]
  exact sum_congr rfl fun _ hu => (billEq v ranks tot h old _ (mem_filter.mp hu).1).symm
#print axioms update
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
