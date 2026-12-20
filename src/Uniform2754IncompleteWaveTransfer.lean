import Uniform2754IncompleteWaveReturnSets
import Uniform2754IncompleteWaveBlockNames
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (Vec)

namespace Transfer
variable (c : Transfer n) (D : WordBlock) (G : Group)

theorem nextCapacity (small : n ≤ 28) : c.I.card+c.X.card+c.Z.card ≤ 28 := by
  have dis : Disjoint c.I (c.X ∪ c.Z) :=
    disjoint_union_right.mpr ⟨c.fresh.mono_left (c.live.trans subset_union_left),c.unpaid⟩
  have u := card_le_univ (c.I ∪ (c.X ∪ c.Z))
  rw [card_union_of_disjoint dis,card_union_of_disjoint c.later,Fintype.card_fin] at u
  omega

theorem eligibleAt (small : n ≤ 28) (cap : 28 ≤ D.cap) (hi : c.Z.card ≤ G.hi)
    (k : ℕ) (hk : k ≤ c.O.card) (v : Mon) (j : v.j = c.W.card) (l : v.l = c.reused.card) :
    eligible D G (_root_.Uniform2754.IncompleteBlockFold.target D k c.O.card v c.X.card c.kept.card 0)
      c.O.card v c.X.card c.kept.card := by
  have u := c.capacity small
  have s := c.lateSize
  have r : c.reused.card ≤ c.W.card := card_le_card inter_subset_right
  exact ⟨by omega,by omega,hk,by omega,rfl⟩

theorem nextPrice (small : n ≤ 28) (cap : 28 ≤ D.cap)
    (lo : G.lo ≤ c.Z.card) (hi : c.Z.card ≤ G.hi) (T : Vec Cut ℚ≥0) :
    nextMass D G T c.I.card (c.reused.card+c.ordinary.card) c.X.card c.kept.card =
      T ⟨c.I.card,c.X.card,c.Z.card,0,0⟩ * c.Z.card.factorial := by
  have u := c.nextCapacity small
  have s := c.lateSize
  rw [nextMass,if_pos (by omega),←s]

#print axioms eligibleAt
#print axioms nextPrice
end Transfer
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
