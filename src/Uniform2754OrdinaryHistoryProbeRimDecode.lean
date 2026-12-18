import Uniform2754OrdinaryHistoryProbeRimPass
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

def seen (D : Finset Probe) (t : ℕ) :=
  (Seam.Tree.words (45-t)).filter fun ys => Probe.later t ys ∈ D
def decode (D : Finset Probe) (t : ℕ) :=
  (existsTree (show seen D t ⊆ Seam.Tree.words (45-t) from filter_subset _ _)).choose
def final (D : Finset Probe) := D ∩ guardSet

theorem decoded (D : Finset Probe) (t : ℕ) :
    decode D t ∈ Seam.Tree.all (45-t) ∧ Seam.Tree.paths (decode D t)=seen D t :=
  (existsTree (show seen D t ⊆ Seam.Tree.words (45-t) from filter_subset _ _)).choose_spec

theorem admissible (h : R ⊆ S) : Ready S (decode R) := by
  intro t _ _
  obtain ⟨e,f⟩ := decoded R t
  refine ⟨e,?_⟩
  rw [f]
  intro q hq
  obtain ⟨_,g,rfl⟩ := mem_image.mp hq
  exact h (mem_filter.mp g).2

theorem endOnly (D : Finset Probe) : ∀ q ∈ final D,∀ k,future k q := by
  intro q h k
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp h).2
  trivial

theorem onlyMembers (D : Finset Probe) (t n : ℕ) :
    pickups (decode D) (final D) t n ⊆ D := by
  induction n generalizing t with
  | zero => exact inter_subset_left
  | succ n ih =>
    rw [pickups]
    refine union_subset ?_ (ih _)
    rw [(decoded D t).2]
    intro q hq
    obtain ⟨_,g,rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp g).2
#print axioms admissible
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
