import Uniform2754OrdinaryHistoryProbeRimReaction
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

local instance rcHushProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

omit [Fintype J] in
theorem responds (w : Path) (b : Center.Word) (d : Draw J) (q : Probe) :
    q ∈ Center.bright ranks Seam.Tree.full w b d.1 d.2 ↔ required q ∧ reacts ranks w b d q := by
  rw [Center.bright,mem_filter,fullNeed]
  refine and_congr_right fun h => ?_
  constructor
  · rintro ⟨a,start,bits,k⟩
    exact (acts ranks d start bits h).mp k
  intro k
  obtain ⟨a,start,bits⟩ := wordExists b w
  exact ⟨a,start,bits,(acts ranks d start bits h).mpr k⟩

def quiet (w : Path) (e : Key) (d : Draw J) :=
  (univ : Finset Center.Word).filter fun b =>
    ∀ q ∈ tags e.2 36 e.1.program, ¬ (required q ∧ reacts ranks w b d q)

omit [Fintype J] in
theorem hushEq (w : Path) (e : Key) (d : Draw J) :
    hush ranks w e d = ((quiet ranks w e d).card : ℚ) := by
  simp only [hush,Center.silentWords,quiet,responds ranks w _ d]

theorem meanEq (w : Path) (e : Key) :
    mean v ranks w e = ∑ d : Draw J,(v d.2/1020)*(quiet ranks w e d).card := by
  simp only [mean,hushEq]
#print axioms meanEq
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
