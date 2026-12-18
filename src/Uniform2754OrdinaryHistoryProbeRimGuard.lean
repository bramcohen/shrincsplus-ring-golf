import Uniform2754OrdinaryHistoryProbeRimDirect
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

local instance rcGuardProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

omit [Fintype J] in
theorem guardAt {j : J} {c : PhysicalRanks.Column} {i : Fin 4}
    (start : a.site 36=w.site 36) (h : serves w ranks a c j (.last i)) :
    a.site 44=w.site 44 := by
  have cross {b d : Bool} (p : Pair (step (a.site 44) (a.dir 44)) (step (step (w.site 44) b) d)) :
      a.site 44=w.site 44 := by
    have u := tapeReach w.site w.dir w.follows 36 (44-36)
    have v := branchStep (w:=w) (t:=44) (b:=b) (by decide) u
    rw [←a.follows] at p
    have q := together start (t:=45) (by decide) (by decide) v p
    rw [a.follows] at q
    exact (childTogether start (by decide) (by decide) q).1
  have last {b d e : Bool} (p : step (step (a.site 44) (a.dir 44)) e =
      step (step (w.site 44) b) d) := cross (b:=b) (d:=d) (p ▸ pairStep _ _)
  have side {b d : Bool} (p : step (a.site 44) b = step (w.site 44) d) :=
    (childTogether start (by decide) (by decide) p).1
  rw [serves] at h
  unfold Masks.supplies at h
  split at h
  · rcases h with h|⟨h,_⟩ <;> exact last h
  split at h
  · rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact last h
  rcases h with (h|⟨h,_⟩)|h
  · exact side h
  · exact side h
  exact cross h
#print axioms guardAt
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
