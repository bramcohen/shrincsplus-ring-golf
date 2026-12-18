import Uniform2754OrdinaryHistoryProbeRimHush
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

local instance rcFirstProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

theorem eventual (b : Center.Word) (w : Path) :
    ∃ t : ℕ,36 ≤ t ∧ (t=44 ∨ turn b t≠w.dir t) :=
  ⟨44,by decide,Or.inl rfl⟩

def firstOff (b : Center.Word) (w : Path) := Nat.find (eventual b w)

variable {b : Center.Word}

theorem firstSpec (b : Center.Word) (w : Path) :
    36 ≤ firstOff b w ∧ firstOff b w ≤ 44 ∧
      (firstOff b w=44 ∨ turn b (firstOff b w) ≠ w.dir (firstOff b w)) := by
  have h := Nat.find_spec (eventual b w)
  exact ⟨h.1,Nat.find_min' (eventual b w) ⟨by decide,Or.inl rfl⟩,h.2⟩

theorem alongIff (hi : t ≤ 44) : along b w t ↔ t ≤ firstOff b w := by
  constructor
  · intro e
    have h := firstSpec b w
    by_contra! g
    exact (h.2.2.resolve_left (by omega)) (e _ h.1 g)
  intro e i u k
  by_contra n
  have m : firstOff b w ≤ i := Nat.find_min' (eventual b w) ⟨u,Or.inr n⟩
  omega

theorem firstIff (lo : 36 ≤ t) (hi : t ≤ 44) :
    firstOff b w=t ↔ along b w t ∧ (t=44 ∨ turn b t≠w.dir t) := by
  rw [alongIff hi]
  constructor
  · rintro rfl
    exact ⟨le_rfl,(firstSpec b w).2.2⟩
  exact fun h => Nat.le_antisymm (Nat.find_min' (eventual b w) ⟨lo,h.2⟩) h.1
#print axioms firstIff
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
