import Uniform2754IncompleteWaveClassify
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
def footprint (inner : Bool) (h i : ℕ) (x : ℤ) :=
  (segment inner h).filter (FrameOf.covers i x h)

def widthAt (h j : ℕ) := 1024 * stretch h / 2^j

theorem footprintLe {inner : Bool} {i : ℕ} (time : horizon inner h) (hi : i < h) (x : ℤ) :
    (footprint inner h i x).card ≤ widthAt h (tier inner i x) := by
  let l := max (leftEdge inner * (stretch h : ℤ)) ((2*x-1)*size (h-i-1))
  let r := min (leftEdge inner * (stretch h : ℤ) + ↑(spanUnits inner * stretch h))
    ((2*x+1)*size (h-i-1))
  have sub : footprint inner h i x ⊆ Ico l r := by
    intro z hz
    obtain ⟨m,c⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_Ico.mp m
    exact mem_Ico.mpr ⟨max_le a c.1,lt_min b c.2⟩
  refine le_trans (card_le_card sub) ?_
  rw [Int.card_Ico]
  unfold l r
  have modes : (inner = false ∧ h = 10) ∨ (inner = true ∧ h = 10) ∨
      (inner = false ∧ h = 11) := by
    rcases time with e|e
    · cases inner <;> simp [e]
    exact Or.inr (Or.inr e)
  rcases modes with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    interval_cases i <;>
    norm_num [leftEdge,spanUnits,stretch,tier,edge,size,widthAt] <;>
    first | omega | (split_ifs <;> norm_num <;> omega)

#print axioms footprintLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
