import Uniform2754OrdinaryHistoryProbeRimSweep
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

def tag : Probe → Probe
  | .later t _ => Probe.later t (List.replicate (45-t) false)
  | q => q

def canon (D : Finset Probe) := D.image tag

theorem tagNeed {q : Probe} (h : required q) : tag q ∈ Seam.Tree.full := by
  rw [fullNeed]
  cases q with
  | early | cover => exact False.elim h
  | later t ys =>
    exact ⟨h.1,h.2.1,List.length_replicate ..⟩
  | last => trivial

variable {J : Type} (ranks : Ranks J)
theorem tagPrimary {u : StampKey w} (z : Pattern u.val) (j : J)
    {q : Probe} (h : required q) (p : q ∈ S) (f : future (stamp u) q) :
    q ∈ recorded w ranks S (some ⟨u,z⟩,j) ↔
      tag q ∈ recorded w ranks Seam.Tree.full (some ⟨u,z⟩,j) := by
  obtain ⟨a,k,g⟩ := reportExist u z
  rw [←g,exactRecord k p,exactRecord k (tagNeed h)]
  cases q with
  | early | cover => exact False.elim h
  | last => rfl
  | later t ys =>
    change 36+u.val.1.val ≤ t at f
    rw [tag,beforeOrAfter g h.1 h.2.1 h.2.2,
      beforeOrAfter g h.1 h.2.1 (List.length_replicate ..)]
    simp [not_lt.mpr f]

theorem tagCenter (w : Path) (b : Center.Word) (c : PhysicalRanks.Column) (j : J)
    {q : Probe} (h : required q) (p : q ∈ S) :
    q ∈ Center.bright ranks S w b c j ↔ tag q ∈ Center.bright ranks Seam.Tree.full w b c j := by
  simp only [Center.bright,mem_filter,p,tagNeed h,true_and]
  apply exists_congr
  intro a
  refine and_congr_right fun e => and_congr_right fun _ => ?_
  have k : (completePath a c).site 36=w.site 36 := by
    rw [unchangedSite _ _ (by decide : 36 ≤ 44),e]
  cases q with
  | early | cover => exact False.elim h
  | last => rfl
  | later t ys =>
    exact ⟨fun m => ⟨h.1,h.2.1,List.length_replicate ..,Or.inl (centerDirect ranks k m)⟩,
      fun m => ⟨h.1,h.2.1,h.2.2,Or.inl (centerDirect ranks k m)⟩⟩
#print axioms tagPrimary
#print axioms tagCenter
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
