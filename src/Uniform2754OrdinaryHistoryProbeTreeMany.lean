import Uniform2754OrdinaryHistoryProbeTreeParts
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

variable [DecidableEq J] (j0 : J)

def slot (t : ℕ) := family t (words (45-t))
def group : List ℕ → Finset Probe
  | [] => ∅
  | t::L => group L ∪ slot t

theorem groupMember (L : List ℕ) (ys : List Bool) :
    Probe.later t ys ∈ group L ↔ t ∈ L ∧ ys.length=45-t := by
  induction L with
  | nil => simp [group]
  | cons s L ih =>
    rw [group,mem_union,ih]
    simp [slot,family,memWords]
    grind

theorem outer (L : List ℕ) (h : t ∉ L) :
    Disjoint (group L) (slot t) := by
  rw [disjoint_left]
  intro q a b
  obtain ⟨ys,_,rfl⟩ := mem_image.mp b
  exact h ((groupMember L ys).mp a).1

theorem rollCongr (t r : ℕ) (K G : Finset Probe → ℚ → ℚ)
    (h : ∀ U ⊆ slot t,∀ d,K U d=G U d) :
    roll t r K=roll t r G := by
  unfold roll
  rw [runEq]
  simp only [aggregate,unit,single]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro x hx
  have z := selected (chosen hx).1
  have sub : family t (paths (chooseTree (45-t) (wire x))) ⊆ slot t := image_mono (Probe.later t) z
  simp_rw [h _ sub]

def reduce (r : ℕ) (K : Finset Probe → ℚ → ℚ) : List ℕ → Finset Probe → ℚ → ℚ
  | [],U,b => K U b
  | t::L,U,b => roll t r fun V d => reduce r K L (U ∪ V) (b+d)
#print axioms rollCongr
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
