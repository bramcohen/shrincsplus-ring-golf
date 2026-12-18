import Uniform2754OrdinaryHistoryProbeRimConcat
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



def before (S : Finset Probe) (m : ℕ) := S.filter fun q => ¬future m q
def after (S : Finset Probe) (m : ℕ) := S.filter fun q => future m q

theorem partition (S : Finset Probe) (m : ℕ) :
    before S m ∪ after S m = S ∧ Disjoint (before S m) (after S m) := by
  constructor
  · ext q
    simp only [before,after,mem_union,mem_filter]
    tauto
  rw [disjoint_left]
  exact fun q h k => (mem_filter.mp h).2 (mem_filter.mp k).2

def half (w : Path) (t : ℕ) (U : Span) (D : Finset Probe) :=
  compile w (decode D) t 4 U

def finish (w : Path) (a : Message) (Z : Finset Probe) : Key :=
  (join a (half w 40 a.last Z), final Z)

theorem cut (w : Path) {Y Z : Finset Probe} (p : Y ⊆ before S 40) (q : Z ⊆ after S 40) :
    ticket w (Y ∪ Z) = finish w (half w 36 (fun _ => 0) Y) Z := by
  have r : final (Y ∪ Z) = final Z := by
    ext x
    rw [final,final,mem_inter,mem_inter,mem_union]
    constructor
    · rintro ⟨h|h,g⟩
      · obtain ⟨i,_,rfl⟩ := mem_image.mp g
        exact False.elim ((mem_filter.mp (p h)).2 trivial)
      exact ⟨h,g⟩
    exact fun h => ⟨Or.inr h.1,h.2⟩
  have a : compile w (decode (Y ∪ Z)) 36 4 (fun _ => 0) = half w 36 (fun _ => 0) Y := by
    apply same
    intro i _ u ys
    rw [mem_union]
    exact ⟨fun h => h.resolve_right fun g => (Nat.not_le_of_lt u) (mem_filter.mp (q g)).2,Or.inl⟩
  unfold ticket
  rw [show 8=4+4 by rfl,concat,r,a]
  have b (V : Span) : compile w (decode (Y ∪ Z)) (36+4) 4 V = half w 40 V Z := by
    apply same
    intro i u _ ys
    rw [mem_union]
    exact ⟨fun h => h.resolve_left fun g => (mem_filter.mp (p g)).2 u,Or.inr⟩
  rw [b]
  rfl
#print axioms cut
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
