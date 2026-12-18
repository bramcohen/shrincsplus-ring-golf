import Uniform2754OrdinaryHistoryProbeRimGuard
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

local instance rcRouteProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def turn (b : Center.Word) (t : ℕ) : Bool :=
  if h : t-36 < 8 then b ⟨t-36,h⟩ else false

theorem wordExists (b : Center.Word) (w : Path) :
    ∃ a : Path,a.site 36=w.site 36 ∧ tailBits a 0=b := by
  obtain ⟨a,g,k⟩ := routeExist (turn b) 36 (w.site 36)
  refine ⟨a,k,?_⟩
  funext i
  simp [tailBits,g,turn,i.isLt]

theorem turnEq {b : Center.Word} (c : PhysicalRanks.Column) (h : tailBits a 0=b)
    (lo : 36 ≤ t) (hi : t < 44) : (completePath a c).dir t = turn b t := by
  have e := congrFun h (⟨t-36,by omega⟩ : Fin (8-0))
  simp only [tailBits,Nat.add_zero,Nat.add_sub_of_le lo] at e
  simp only [completePath,if_pos hi,turn,dif_pos (show t-36 < 8 by omega),e]

def along (b : Center.Word) (w : Path) (t : ℕ) : Prop :=
  ∀ i,36 ≤ i → i < t → turn b i=w.dir i

theorem alongEq {b : Center.Word} (c : PhysicalRanks.Column) (h : tailBits a 0=b)
    (hi : t ≤ 44) :
    (∀ i,36 ≤ i → i < t → (completePath a c).dir i=w.dir i) ↔ along b w t := by
  apply forall_congr'
  intro i
  refine forall_congr' fun z => forall_congr' fun u => ?_
  rw [turnEq c h z (by omega)]
#print axioms alongEq
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
