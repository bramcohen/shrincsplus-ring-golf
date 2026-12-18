import Uniform2754OrdinaryHistoryProbeTreeSwitch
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

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

def remaining (v : J → ℚ) (ranks : Ranks J) (S : Finset Probe) (w : Path)
    (lo : 36 ≤ t) (R : Finset Probe) :=
  12 - ∑ u ∈ univ \ sitesOf w lo,Center.occupancy v S w ranks R u

def survive (ranks : Ranks J) (S : Finset Probe) (w : Path) (c : N → PhysicalRanks.Column)
    (j : N → J) (R : Finset Probe) :=
  ∏ i,((Center.silentWords ranks S c j w R i).card:ℚ)

def chooseTree (n : ℕ) (p : Wire) :=
  if h : ∃ y ∈ all n,wire y=p then h.choose else Leaves.leaf false

theorem chosen {x : Leaves} {n : ℕ} (h : x ∈ all n) :
    chooseTree n (wire x) ∈ all n ∧ wire (chooseTree n (wire x)) = wire x := by
  have g : ∃ y ∈ all n,wire y=wire x := ⟨_,h,rfl⟩
  rw [chooseTree,dif_pos g]
  exact g.choose_spec

include lo hi keep in
theorem hold {x : Leaves} (h : x ∈ all (45-t)) :
    let y := chooseTree (45-t) (wire x)
    remaining v ranks S w lo (R ∪ family t (paths y)) =
      remaining v ranks S w lo (R ∪ family t (paths x)) ∧
    survive ranks S w c j (R ∪ family t (paths y)) =
      survive ranks S w c j (R ∪ family t (paths x)) := by
  obtain ⟨hy,e⟩ := chosen h
  constructor
  · unfold remaining
    refine congrArg (fun z : ℚ => 12-z) ?_
    exact sum_congr rfl fun u hu =>
      switchOuter (w:=w) (u:=u) v ranks lo hi keep hy h e R (mem_sdiff.mp hu).2
  unfold survive
  exact prod_congr rfl fun i _ => congrArg (fun z : Finset Center.Word => (z.card : ℚ))
    (switchCenter (w:=w) ranks lo hi keep hy h e R c j i)
#print axioms hold
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
