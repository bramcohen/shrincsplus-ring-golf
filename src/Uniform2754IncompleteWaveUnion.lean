import Uniform2754IncompleteWaveWidth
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
def levelOf (f : FrameOf) (p : Tapes (Fin n)) (t : ℕ) (inner : Bool) (h : ℕ) (a : Fin n) :=
  if u : ∃ r : ℕ × ℤ, present f p t inner h r.1 r.2 a then
    tier inner u.choose.1 u.choose.2
  else h+1

variable {inner : Bool} {i : ℕ} {x : ℤ} {a : Fin n}

theorem levelEq (time : horizon inner h) (u : present f p t inner h i x a) :
    levelOf f p t inner h a = tier inner i x := by
  unfold levelOf
  have v : ∃ r : ℕ × ℤ, present f p t inner h r.1 r.2 a := ⟨(i,x),u⟩
  rw [dif_pos v]
  obtain ⟨e,d⟩ := presentUnique time v.choose_spec u
  rw [e,d]

def patch (f : FrameOf) (p : Tapes (Fin n)) (t : ℕ) (inner : Bool) (h : ℕ) (a : Fin n) :=
  (segment inner h).filter fun z =>
    ∃ i x, present f p t inner h i x a ∧ FrameOf.covers i x h z

theorem patchLe (time : horizon inner h) :
    (patch f p t inner h a).card ≤ widthAt h (levelOf f p t inner h a) := by
  rcases (patch f p t inner h a).eq_empty_or_nonempty with e | ⟨z,hz⟩
  · simp [e]
  obtain ⟨_,i,x,u,_⟩ := mem_filter.mp hz
  rw [levelEq time u]
  refine le_trans (card_le_card ?_) (footprintLe time u.1 x)
  intro w hw
  obtain ⟨m,j,y,v,c⟩ := mem_filter.mp hw
  obtain ⟨rfl,rfl⟩ := presentUnique time v u
  exact mem_filter.mpr ⟨m,c⟩

theorem occupiedLe (time : horizon inner h) :
    (occupied f p t h (leftEdge inner * stretch h) (spanUnits inner * stretch h)).card ≤
      ∑ a, widthAt h (levelOf f p t inner h a) := by
  have sub : occupied f p t h (leftEdge inner * stretch h) (spanUnits inner * stretch h) ⊆
      univ.biUnion (patch f p t inner h) := by
    intro z hz
    obtain ⟨m,i,hi,x,a,u,c⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr
      ⟨m,i,x,⟨hi,u,z,m,c⟩,c⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => patchLe time))

#print axioms occupiedLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
